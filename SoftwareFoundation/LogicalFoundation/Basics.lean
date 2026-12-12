/-!
# Basics: Functional Programming in Lean

Software Foundations Vol. 1 *Logical Foundations* 1장 `Basics.v`를 Lean 4로 옮긴 파일.
원문: https://softwarefoundations.cis.upenn.edu/lf-current/Basics.html

Rocq → Lean 대응

| Rocq                                   | Lean                                  |
|----------------------------------------|---------------------------------------|
| `Inductive`                            | `inductive`                           |
| `Definition`, `Fixpoint`               | `def` (재귀 여부와 상관없음)          |
| `Compute e.`                           | `#eval e`                             |
| `Check e : T.`                         | `#check (e : T)`                      |
| `Example` / `Theorem`                  | `example` / `theorem`                 |
| `Proof. ... Qed.`                      | `:= by ...`                           |
| `simpl. reflexivity.`                  | `rfl` (정의를 펼쳐 계산까지 해 준다)  |
| `intros`, `rewrite ->`, `destruct`     | `intro`, `rw [...]`, `cases`          |
| 불릿 `-`, `+`, `{ }`                   | `·`, `{ }`                            |
| `Module M. ... End M.`                 | `namespace M ... end M`               |
| `(* FILL IN HERE *) Admitted.`         | `sorry`                               |

- 이름은 책과 대조하기 쉽도록 책의 이름(`next_working_day` 등)을 그대로 쓴다.
- 이름 있는 `Example test_xxx`는 Lean의 이름 없는 `example`로 옮기고 이름은 주석으로 남긴다.
- 연습문제는 `sorry`로 남겨 두었다. `sorry`를 지우고 채우면 된다.
-/

namespace LF

/-! ## Data and Functions -/

/-! ### Days of the Week -/

inductive day where
  | monday
  | tuesday
  | wednesday
  | thursday
  | friday
  | saturday
  | sunday
  deriving Repr  -- `#eval`로 값을 출력하려면 필요하다.

-- `.tuesday`는 `day.tuesday`의 줄임. 기대 타입이 `day`라서 앞부분을 생략할 수 있다.
def next_working_day (d : day) : day :=
  match d with
  | .monday    => .tuesday
  | .tuesday   => .wednesday
  | .wednesday => .thursday
  | .thursday  => .friday
  | .friday    => .monday
  | .saturday  => .monday
  | .sunday    => .monday

#eval next_working_day .friday
#eval next_working_day (next_working_day .saturday)

-- test_next_working_day
example : next_working_day (next_working_day .saturday) = .tuesday := by rfl

-- `From Stdlib Require Export String.`: Lean은 `String`이 기본 제공이라 필요 없다.

/-! ### Booleans

책은 `bool`을 직접 정의한다. Lean에는 같은 모양의 `Bool`(`| false | true`)이 이미 있고
`true`, `false`, `if`, `&&`, `||`가 모두 그 타입에 묶여 있다. 직접 만든 `bool`과 섞이면
이름이 충돌하므로, 정의만 `#print`로 확인하고 아래부터는 Lean의 `Bool`을 쓴다. -/

#print Bool

def negb (b : Bool) : Bool :=
  match b with
  | true => false
  | false => true

def andb (b1 : Bool) (b2 : Bool) : Bool :=
  match b1 with
  | true => b2
  | false => false

def orb (b1 : Bool) (b2 : Bool) : Bool :=
  match b1 with
  | true => true
  | false => b2

example : orb true  false = true  := by rfl  -- test_orb1
example : orb false false = false := by rfl  -- test_orb2
example : orb false true  = true  := by rfl  -- test_orb3
example : orb true  true  = true  := by rfl  -- test_orb4

-- `Notation "x && y" := (andb x y).`: Lean에는 `&&`(`Bool.and`), `||`(`Bool.or`)가 이미 있다.
example : (false || false || true) = true := by rfl  -- test_orb5

def negb' (b : Bool) : Bool :=
  if b then false
  else true

def andb' (b1 : Bool) (b2 : Bool) : Bool :=
  if b1 then b2
  else false

def orb' (b1 : Bool) (b2 : Bool) : Bool :=
  if b1 then true
  else b2

inductive bw where
  | bw_black
  | bw_white
  deriving Repr

-- Rocq의 `if`는 생성자가 두 개인 아무 타입에나 쓸 수 있다(첫 생성자면 then).
-- Lean의 `if`는 `Bool`이나 결정 가능한 명제에만 쓸 수 있으므로 `match`로 옮긴다.
def invert (x : bw) : bw :=
  match x with
  | .bw_black => .bw_white
  | .bw_white => .bw_black

#eval invert .bw_black
#eval invert .bw_white

/-! #### Exercise: 1 star, standard (nandb) -/

def nandb (b1 : Bool) (b2 : Bool) : Bool :=
  match b1 with
  | true => !b2
  | false => true

example : nandb true false = true := by rfl   -- test_nandb1
example : nandb false false = true := by rfl  -- test_nandb2
example : nandb false true = true := by rfl   -- test_nandb3
example : nandb true true = false := by rfl   -- test_nandb4

/-! #### Exercise: 1 star, standard (andb3) -/

def andb3 (b1 : Bool) (b2 : Bool) (b3 : Bool) : Bool :=
  andb b1 (andb b2 b3)

example : andb3 true true true = true := by rfl    -- test_andb31
example : andb3 false true true = false := by rfl  -- test_andb32
example : andb3 true false true = false := by rfl  -- test_andb33
example : andb3 true true false = false := by rfl  -- test_andb34

/-! ### Types -/

#check true
#check (true : Bool)
#check (negb true : Bool)
#check (negb : Bool → Bool)

/-! ### New Types from Old -/

inductive rgb where
  | red
  | green
  | blue
  deriving Repr

inductive color where
  | black
  | white
  | primary (p : rgb)
  deriving Repr

def monochrome (c : color) : Bool :=
  match c with
  | .black => true
  | .white => true
  | .primary _ => false  -- 책은 `primary p`. 쓰지 않는 변수는 `_`로 써야 Lean 경고가 없다.

def isred (c : color) : Bool :=
  match c with
  | .black => false
  | .white => false
  | .primary .red => true
  | .primary _ => false

/-! ### Modules -/

namespace Playground
  def foo : rgb := .blue
end Playground

def foo : Bool := true

#check (Playground.foo : rgb)
#check (foo : Bool)

/-! ### Tuples -/

namespace TuplePlayground

inductive bit where
  | B1
  | B0
  deriving Repr

inductive nybble where
  | bits (b0 b1 b2 b3 : bit)
  deriving Repr

#check (.bits .B1 .B0 .B1 .B0 : nybble)

def all_zero (nb : nybble) : Bool :=
  match nb with
  | .bits .B0 .B0 .B0 .B0 => true
  | .bits _ _ _ _ => false

#eval all_zero (.bits .B1 .B0 .B1 .B0)
#eval all_zero (.bits .B0 .B0 .B0 .B0)

end TuplePlayground

/-! ### Numbers -/

namespace NatPlayground

inductive nat where
  | O
  | S (n : nat)

inductive otherNat where
  | stop
  | tick (foo : otherNat)

def pred (n : nat) : nat :=
  match n with
  | .O => .O
  | .S n' => n'

end NatPlayground

/-! 여기부터는 Lean 내장 `Nat`을 쓴다. 정의는 책의 `nat`과 같고 생성자 이름만
`O` → `Nat.zero`, `S` → `Nat.succ`로 다르다. 숫자 리터럴 `4`는 `succ`를 네 번 쌓은 값이다.
패턴에서는 `.succ (.succ n')` 대신 `n' + 2`처럼 쓰는 것이 Lean 관용구다. -/

#check Nat.succ (Nat.succ (Nat.succ (Nat.succ Nat.zero)))
#eval Nat.succ (Nat.succ (Nat.succ (Nat.succ Nat.zero)))

def minustwo (n : Nat) : Nat :=
  match n with
  | .zero => .zero
  | .succ .zero => .zero
  | .succ (.succ n') => n'

#eval minustwo 4

#check (Nat.succ : Nat → Nat)
#check (Nat.pred : Nat → Nat)
#check (minustwo : Nat → Nat)

-- `Fixpoint`도 Lean에서는 그냥 `def`. 재귀가 끝나는지는 Lean이 자동으로 확인한다.
def even (n : Nat) : Bool :=
  match n with
  | .zero => true
  | .succ .zero => false
  | .succ (.succ n') => even n'

def odd (n : Nat) : Bool :=
  negb (even n)

example : odd 1 = true := by rfl   -- test_odd1
example : odd 4 = false := by rfl  -- test_odd2

namespace NatPlayground2

def plus (n : Nat) (m : Nat) : Nat :=
  match n with
  | .zero => m
  | .succ n' => .succ (plus n' m)

#eval plus 3 2

def mult (n m : Nat) : Nat :=
  match n with
  | .zero => .zero
  | .succ n' => plus m (mult n' m)

example : mult 3 3 = 9 := by rfl  -- test_mult1

def minus (n m : Nat) : Nat :=
  match n, m with
  | .zero, _ => .zero
  | .succ _, .zero => n
  | .succ n', .succ m' => minus n' m'

end NatPlayground2

-- 책의 `mult`는 표준 라이브러리 곱셈이다. Lean에서는 `*`(`Nat.mul`)에 해당한다.
def exp (base power : Nat) : Nat :=
  match power with
  | .zero => .succ .zero
  | .succ p => base * exp base p

/-! #### Exercise: 1 star, standard (factorial) -/

def factorial (n : Nat) : Nat :=
  match n with
  | .zero => .succ .zero
  | n' + 1 => n * factorial n'

example : factorial 3 = 6 := by rfl        -- test_factorial1
example : factorial 5 = 10 * 12 := by rfl  -- test_factorial2

/-! `Notation "x + y" := (plus x y)` 등: Lean의 `+`, `-`, `*`는 이미 `Nat.add`, `Nat.sub`,
`Nat.mul`에 연결되어 있다.

주의: Rocq의 덧셈은 왼쪽 인자로 재귀하지만(`S n + m = S (n + m)`), Lean의 `Nat.add`는
오른쪽 인자로 재귀한다(`n + succ m = succ (n + m)`). 그래서 책과 반대로 Lean에서는
`n + 0 = n`이 `rfl`로 바로 풀리고 `0 + n = n`은 증명이 필요하다. -/

#check ((0 + 1) + 1 : Nat)

def eqb (n m : Nat) : Bool :=
  match n with
  | .zero => match m with
    | .zero => true
    | .succ _ => false
  | .succ n' => match m with
    | .zero => false
    | .succ m' => eqb n' m'

def leb (n m : Nat) : Bool :=
  match n with
  | .zero => true
  | .succ n' =>
    match m with
    | .zero => false
    | .succ m' => leb n' m'

example : leb 2 2 = true := by rfl   -- test_leb1
example : leb 2 4 = true := by rfl   -- test_leb2
example : leb 4 2 = false := by rfl  -- test_leb3

-- 우선순위 55: `+`(65)보다 느슨하고 `=`(50)보다 단단하다.
-- 그래서 `n + 1 =? 0 = false`가 `((n + 1) =? 0) = false`로 읽힌다.
infix:55 " =? " => eqb
infix:55 " <=? " => leb

example : (4 <=? 2) = false := by rfl  -- test_leb3'

/-! #### Exercise: 1 star, standard (ltb) -/

def ltb (n m : Nat) : Bool :=
  if eqb n m  then false
  else leb n m

infix:55 " <? " => ltb

example : ltb 2 2 = false := by rfl  -- test_ltb1
example : ltb 2 4 = true := by rfl   -- test_ltb2
example : ltb 4 2 = false := by rfl  -- test_ltb3

/-! ## Proof by Simplification -/

example : 1 + 1 = 2 := by rfl  -- plus_1_1

-- 책에서는 `intros n. simpl. reflexivity.`로 끝나지만 Lean에서는 `rfl`이 실패한다
-- (위의 덧셈 재귀 방향 주의 참고). `simp`가 라이브러리 정리 `Nat.zero_add`를 써서 푼다.
theorem plus_O_n : ∀ n : Nat, 0 + n = n := by
  intro n
  simp

-- 이미 증명된 정리를 직접 가져다 쓸 수도 있다.
theorem plus_O_n' : ∀ n : Nat, 0 + n = n := by
  intro n
  exact Nat.zero_add n

-- 도입하는 변수 이름은 마음대로 정할 수 있다.
theorem plus_O_n'' : ∀ n : Nat, 0 + n = n := by
  intro m
  simp

-- `omega`: 자연수/정수의 선형 산술을 자동으로 푸는 tactic.
theorem plus_1_l : ∀ n : Nat, 1 + n = Nat.succ n := by
  intro n
  omega

theorem mult_0_l : ∀ n : Nat, 0 * n = 0 := by
  intro n
  simp

/-! ## Proof by Rewriting -/

-- Lean의 `rw`는 다시 쓴 뒤 `rfl`을 자동으로 시도하므로 마지막 `reflexivity`가 필요 없다.
theorem plus_id_example : ∀ n m : Nat,
    n = m →
    n + n = m + m := by
  intro n m
  intro H
  rw [H]

/-! #### Exercise: 1 star, standard (plus_id_exercise) -/

theorem plus_id_exercise : ∀ n m o : Nat,
    n = m → m = o → n + m = m + o := by
  intro n m o
  intro H1
  intro H2
  rw [H1, H2]

-- 책의 `mult_n_O : 0 = n * 0`, `mult_n_Sm : n * m + n = n * S m`에 해당한다.
-- Lean 쪽은 등식 방향이 반대라서 `rewrite <-` 대신 `rw [...]`(정방향)로 쓴다.
#check Nat.mul_zero
#check Nat.mul_succ

theorem mult_n_0_m_0 : ∀ p q : Nat,
    (p * 0) + (q * 0) = 0 := by
  intro p q
  rw [Nat.mul_zero]
  rw [Nat.mul_zero]

/-! #### Exercise: 1 star, standard (mult_n_1) -/

theorem mult_n_1 : ∀ p : Nat,
    p * 1 = p := by
  intros p
  rw [Nat.mul_succ]
  rw [Nat.mul_zero]
  rw [Nat.zero_add]

/-! ## Proof by Case Analysis -/

-- 책에서는 `n + 1`이 `n`에서 막혀 `simpl`이 진행하지 못한다(`Abort`).
-- Lean은 덧셈이 오른쪽 인자로 재귀하므로 `n + 1`이 곧 `Nat.succ n`으로 계산되어 바로 풀린다.
theorem plus_1_neq_0_firsttry : ∀ n : Nat,
    (n + 1) =? 0 = false := by
  intro n
  rfl

-- `destruct n as [| n'] eqn:E` ≈ `cases n with | zero => .. | succ n' => ..`
-- (`eqn:E`처럼 등식 가설을 남기려면 `cases E : n`)
theorem plus_1_neq_0 : ∀ n : Nat,
    (n + 1) =? 0 = false := by
  intro n
  cases n with
  | zero => rfl
  | succ n' => rfl

theorem negb_involutive : ∀ b : Bool,
    negb (negb b) = b := by
  intro b
  cases b
  · rfl
  · rfl

theorem andb_commutative : ∀ b c, andb b c = andb c b := by
  intro b c
  cases b
  · cases c
    · rfl
    · rfl
  · cases c
    · rfl
    · rfl

theorem andb_commutative' : ∀ b c, andb b c = andb c b := by
  intro b c
  cases b
  { cases c
    { rfl }
    { rfl } }
  { cases c
    { rfl }
    { rfl } }

theorem andb3_exchange :
    ∀ b c d, andb (andb b c) d = andb (andb b d) c := by
  intro b c d
  cases b
  · cases c
    { cases d
      · rfl
      · rfl }
    { cases d
      · rfl
      · rfl }
  · cases c
    { cases d
      · rfl
      · rfl }
    { cases d
      · rfl
      · rfl }

/-! #### Exercise: 2 stars, standard (andb_true_elim2) -/

theorem andb_true_elim2 : ∀ b c : Bool,
    andb b c = true → c = true := by -- 가정에 무엇이 있는지 보자.
  intro b c H
  cases c -- false | true 라 false 부터 나온다.
  rw [←H] -- false = true는 증명할 수 없기에, 가설 H : andb b false = true를 역방향으로 써서. andb b false 가 false인가 라는 문제로 바꾼다.
  cases b -- 이제 b의 경우를 따진다.
  · rfl
  · rfl
  rfl -- true = true → rfl로 보이면 됨.


-- `intros [|n]` ≈ `rintro (_ | n)`: 도입하면서 바로 경우를 나눈다.
theorem plus_1_neq_0' : ∀ n : Nat,
    (n + 1) =? 0 = false := by
  rintro (_ | n)
  · rfl
  · rfl

-- `intros [] []` ≈ `rintro (_ | _) (_ | _)`
theorem andb_commutative'' :
    ∀ b c, andb b c = andb c b := by
  rintro (_ | _) (_ | _)
  · rfl
  · rfl
  · rfl
  · rfl

/-! #### Exercise: 1 star, standard (zero_nbeq_plus_1) -/

theorem zero_nbeq_plus_1 : ∀ n : Nat,
    0 =? (n + 1) = false := by
  rintro (_ | n)
  · rfl
  · rfl

/-! ### More on Notation (Optional)

Rocq의 `at level 50, left associativity`는 Lean의 `infixl:65 " + " => ...`에 해당한다.
Lean은 숫자가 클수록 단단하게 묶는다(Rocq는 반대로 작을수록). -/

/-! ### Fixpoints and Structural Recursion (Optional) -/

def plus' (n : Nat) (m : Nat) : Nat :=
  match n with
  | .zero => m
  | .succ n' => .succ (plus' n' m)

/-! #### Exercise: 2 stars, standard, optional (decreasing)

모든 입력에서 끝나지만 Lean이 종료를 자동으로 확인하지 못하는 재귀 함수를 써 보자.
(Lean은 구조적 재귀 외에 `termination_by`로 감소하는 값을 직접 지정할 수도 있다.) -/

-- FILL IN HERE

/-! ## More Exercises -/

/-! ### Warmups -/

/-! #### Exercise: 1 star, standard (identity_fn_applied_twice) -/

theorem identity_fn_applied_twice :
    ∀ (f : Bool → Bool),
    (∀ (x : Bool), f x = x) →
    ∀ (b : Bool), f (f b) = b := by
  intros f H b
  rw [H]
  rw [H]

/-! #### Exercise: 1 star, standard (negation_fn_applied_twice)

`identity_fn_applied_twice`와 비슷하지만 가정을 `f x = negb x`로 바꾼
정리 `negation_fn_applied_twice`를 직접 서술하고 증명하자. -/

theorem negation_fn_applied_twice :
    ∀ (f : Bool → Bool),
    (∀ (x : Bool), f x = negb x) →
    ∀ (b : Bool), f (f b) = b := by
  intros f H b
  rw [H]
  rw [H]
  cases b
  · rfl
  · rfl


/-! #### Exercise: 3 stars, standard, optional (andb_eq_orb) -/

theorem andb_eq_orb :
    ∀ (b c : Bool),
    (andb b c = orb b c) →
    b = c := by
  sorry

/-! ### Course Late Policies, Formalized -/

namespace LateDays

inductive letter where
  | A | B | C | D | F
  deriving Repr

inductive modifier where
  | Plus | Natural | Minus
  deriving Repr

inductive grade where
  | Grade (l : letter) (m : modifier)
  deriving Repr

-- Lean에는 같은 역할의 `Ordering`(`lt | eq | gt`)이 있지만 책을 따라 직접 정의한다.
-- `Eq`는 Lean의 등식 타입 이름과 같으므로 항상 `.Eq`나 `comparison.Eq`로 쓴다.
inductive comparison where
  | Eq  -- "equal"
  | Lt  -- "less than"
  | Gt  -- "greater than"
  deriving Repr

-- 책의 `C, (A | B) => Lt`는 Lean에서 `| .C, .A | .C, .B => .Lt`로 쓴다.
def letter_comparison (l1 l2 : letter) : comparison :=
  match l1, l2 with
  | .A, .A => .Eq
  | .A, _ => .Gt
  | .B, .A => .Lt
  | .B, .B => .Eq
  | .B, _ => .Gt
  | .C, .A | .C, .B => .Lt
  | .C, .C => .Eq
  | .C, _ => .Gt
  | .D, .A | .D, .B | .D, .C => .Lt
  | .D, .D => .Eq
  | .D, _ => .Gt
  | .F, .A | .F, .B | .F, .C | .F, .D => .Lt
  | .F, .F => .Eq

#eval letter_comparison .B .A
#eval letter_comparison .D .D
#eval letter_comparison .B .F

/-! #### Exercise: 1 star, standard (letter_comparison) -/

theorem letter_comparison_Eq :
    ∀ l, letter_comparison l l = .Eq := by
  sorry

def modifier_comparison (m1 m2 : modifier) : comparison :=
  match m1, m2 with
  | .Plus, .Plus => .Eq
  | .Plus, _ => .Gt
  | .Natural, .Plus => .Lt
  | .Natural, .Natural => .Eq
  | .Natural, _ => .Gt
  | .Minus, .Plus | .Minus, .Natural => .Lt
  | .Minus, .Minus => .Eq

/-! #### Exercise: 2 stars, standard (grade_comparison) -/

def grade_comparison (g1 g2 : grade) : comparison :=
  sorry

example : grade_comparison (.Grade .A .Minus) (.Grade .B .Plus) = .Gt := by sorry  -- test_grade_comparison1
example : grade_comparison (.Grade .A .Minus) (.Grade .A .Plus) = .Lt := by sorry  -- test_grade_comparison2
example : grade_comparison (.Grade .F .Plus) (.Grade .F .Plus) = .Eq := by sorry   -- test_grade_comparison3
example : grade_comparison (.Grade .B .Minus) (.Grade .C .Plus) = .Gt := by sorry  -- test_grade_comparison4

def lower_letter (l : letter) : letter :=
  match l with
  | .A => .B
  | .B => .C
  | .C => .D
  | .D => .F
  | .F => .F  -- 더 낮출 수 없다

/- 첫 시도 (책에서는 `Abort`). 마지막 F 경우에 `lower_letter F = F`이므로 목표가
   `letter_comparison F F = Lt`, 즉 `Eq = Lt`가 되어 증명할 수 없다.

theorem lower_letter_lowers : ∀ (l : letter),
    letter_comparison (lower_letter l) l = .Lt := by
  intro l
  cases l
  · rfl
  · rfl
  · rfl
  · rfl
  · -- 여기서 막힌다
-/

theorem lower_letter_F_is_F :
    lower_letter .F = .F := by
  rfl

/-! #### Exercise: 2 stars, standard (lower_letter_lowers) -/

theorem lower_letter_lowers :
    ∀ (l : letter),
      letter_comparison .F l = .Lt →
      letter_comparison (lower_letter l) l = .Lt := by
  sorry

/-! #### Exercise: 2 stars, standard (lower_grade) -/

def lower_grade (g : grade) : grade :=
  sorry

example : lower_grade (.Grade .A .Plus) = .Grade .A .Natural := by sorry  -- lower_grade_A_Plus
example : lower_grade (.Grade .A .Natural) = .Grade .A .Minus := by sorry  -- lower_grade_A_Natural
example : lower_grade (.Grade .A .Minus) = .Grade .B .Plus := by sorry  -- lower_grade_A_Minus
example : lower_grade (.Grade .B .Plus) = .Grade .B .Natural := by sorry  -- lower_grade_B_Plus
example : lower_grade (.Grade .F .Natural) = .Grade .F .Minus := by sorry  -- lower_grade_F_Natural
example : lower_grade (lower_grade (.Grade .B .Minus)) = .Grade .C .Natural := by sorry  -- lower_grade_twice
example : lower_grade (lower_grade (lower_grade (.Grade .B .Minus))) = .Grade .C .Minus := by
  sorry  -- lower_grade_thrice

theorem lower_grade_F_Minus : lower_grade (.Grade .F .Minus) = .Grade .F .Minus := by
  sorry

/-! #### Exercise: 3 stars, standard (lower_grade_lowers) -/

theorem lower_grade_lowers :
    ∀ (g : grade),
      grade_comparison (.Grade .F .Minus) g = .Lt →
      grade_comparison (lower_grade g) g = .Lt := by
  sorry

def apply_late_policy (late_days : Nat) (g : grade) : grade :=
  if late_days <? 9 then g
  else if late_days <? 17 then lower_grade g
  else if late_days <? 21 then lower_grade (lower_grade g)
  else lower_grade (lower_grade (lower_grade g))

theorem apply_late_policy_unfold :
    ∀ (late_days : Nat) (g : grade),
      (apply_late_policy late_days g)
      =
      (if late_days <? 9 then g else
        if late_days <? 17 then lower_grade g
        else if late_days <? 21 then lower_grade (lower_grade g)
        else lower_grade (lower_grade (lower_grade g))) := by
  intros
  rfl

/-! #### Exercise: 2 stars, standard (no_penalty_for_mostly_on_time) -/

theorem no_penalty_for_mostly_on_time :
    ∀ (late_days : Nat) (g : grade),
      (late_days <? 9 = true) →
      apply_late_policy late_days g = g := by
  sorry

/-! #### Exercise: 2 stars, standard (graded_lowered_once) -/

theorem grade_lowered_once :
    ∀ (late_days : Nat) (g : grade),
      (late_days <? 9 = false) →
      (late_days <? 17 = true) →
      (apply_late_policy late_days g) = (lower_grade g) := by
  sorry

end LateDays

/-! ### Binary Numerals

#### Exercise: 3 stars, standard (binary) -/

inductive bin where
  | Z
  | B0 (n : bin)
  | B1 (n : bin)
  deriving Repr

def incr (m : bin) : bin :=
  sorry

def bin_to_nat (m : bin) : Nat :=
  sorry

example : incr (.B1 .Z) = .B0 (.B1 .Z) := by sorry               -- test_bin_incr1
example : incr (.B0 (.B1 .Z)) = .B1 (.B1 .Z) := by sorry          -- test_bin_incr2
example : incr (.B1 (.B1 .Z)) = .B0 (.B0 (.B1 .Z)) := by sorry    -- test_bin_incr3
example : bin_to_nat (.B0 (.B1 .Z)) = 2 := by sorry                -- test_bin_incr4
example : bin_to_nat (incr (.B1 .Z)) = 1 + bin_to_nat (.B1 .Z) := by sorry  -- test_bin_incr5
example : bin_to_nat (incr (incr (.B1 .Z))) = 2 + bin_to_nat (.B1 .Z) := by sorry  -- test_bin_incr6
example : bin_to_nat (.B0 (.B0 (.B0 (.B1 .Z)))) = 8 := by sorry   -- test_bin_incr7

end LF

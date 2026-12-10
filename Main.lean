import SoftwareFoundation

theorem sum_push (a : Array Nat) (x: Nat) :
    sum (a.push x) = sum a + x := by
  simp [sum]

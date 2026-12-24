import Graupel.PairedLock.Statement
/-! The premises of the paired lock can be met, and opposite signs are needed. -/
namespace Graupel.PairedLock

/-- A pair whose rows are both empty is borne. -/
example : Bears 769 (fun s => ⟨if s then -1 else 1, if s then 5 else 2, 0, 1, 0, True⟩) := by
  right; simp

/-- A pair whose offsets are both off by one is borne. -/
example : Bears 769 (fun s => ⟨if s then -1 else 1, if s then 5 else 2, 1, 1, 1, True⟩) := by
  right; simp

/-- A sound lane beside a leaked one is borne. -/
example : Bears 769 (fun s => ⟨if s then -1 else 1, if s then 5 else 2, 1, 1, 0, s = true⟩) :=
  Or.inl ⟨true, rfl, Or.inr rfl, rfl, rfl, rfl⟩

/-- With equal signs and offsets off by one, both lanes vanish at a false value. -/
example (κ : ℤ) : Vanishes (digitMult 769 0 ⟨1, κ, 1, 1, 1, True⟩ (-1)) :=
  ⟨0, by simp [digitMult]; norm_num⟩

/-- Two different faults in one pair lie outside: if the first lane has leaked and the second has
lost its share, the second vanishes at a false value. -/
example : Vanishes (digitMult 769 0 ⟨-1, 5, 1, 0, 0, True⟩ 5) :=
  ⟨0, by simp [digitMult]; norm_num⟩

end Graupel.PairedLock

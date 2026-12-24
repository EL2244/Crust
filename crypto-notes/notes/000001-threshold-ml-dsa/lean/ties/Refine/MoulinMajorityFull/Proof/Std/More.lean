import Aeneas
/-! # A short string as a slice of bytes, one for each character -/
open Aeneas Aeneas.Std Result

/-- A string of at most 200 characters as one byte for each. It serves a witness alone. -/
def Refine.MoulinMajorityFull.shortStr (s : String) (h : s.toList.length ≤ 200 := by decide +kernel) : Str :=
  Slice.from (s.toList.map fun c => (⟨BitVec.ofNat 8 c.toNat⟩ : U8)) (by rw [List.length_map]; scalar_tac)

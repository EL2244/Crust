import MoulinProg.KDef
/-! Small facts on values modulo P. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin
theorem mdP : Md 16291530649 := .inl rfl
theorem fpP : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
theorem val_of {r : Nat} {v : FP} (h : r < 16291530649) (e : (nat r : FP) = v) : r = v.val := by rw [← e, val_nat h]
theorem IsV.nat {p : Nat} [FermatPrime p] {a : Vec} {n i : Nat} {f : Nat → Zp p} (h : IsV a n f) (hi : i < n) : (nat (rd a i) : Zp p) = f i := by
  rw [h.get hi, nat_val]
theorem sc_cancel {r x c : FP} (h : r * sc Fields.P = x * (sc Fields.P * c)) : r = x * c := by
  have e := Lean.Grind.Field.mul_inv_cancel (sc_ne (p := Fields.P) Md.P)
  generalize sc Fields.P = s at h e
  calc r = r * s * s⁻¹ := by grind
    _ = x * c * (s * s⁻¹) := by rw [h]; grind
    _ = x * c := by grind
theorem sc_inv (x : FP) : x = sc Fields.P * ((sc Fields.P)⁻¹ * x) := by
  have e := Lean.Grind.Field.mul_inv_cancel (sc_ne (p := Fields.P) Md.P)
  generalize sc Fields.P = s at e
  calc x = s * s⁻¹ * x := by grind
    _ = _ := by grind
end Threshold.JPf

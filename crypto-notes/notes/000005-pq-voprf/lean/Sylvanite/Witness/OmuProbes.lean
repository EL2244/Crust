import Sylvanite.Witness.Par
import Meta.Num
import Sylvanite.Witness.OmuAttack
import Sylvanite.Proof.Math.Protocol.Suites
import Sylvanite.Proof.Math.PkCert.Linked
/-! The constants of the attack of OmuAttack for P192T: under 2^22 fixed ciphertexts. -/
namespace Sylvanite.Witness
open _root_.Sylvanite.Neg Suites PrimeCert

theorem coeff_incl_one (h : 256 = 1 * 256) (a : Neg ℤ 256) (k : Fin 256) :
    coeff (incl h a) k = coeff a k := by
  have e : k = pos h 0 k := Fin.ext (by simp [pos])
  conv_lhs => rw [e, ← coeff_slot, slot_incl, if_pos (Fin.val_zero _)]

theorem coeff_t256 (k : Fin 256) :
    coeff (incl (show 256 = 1 * 256 from rfl) (ofList 256 Cat3.t256)) k = Cat3.t256.getD k 0 :=
  (coeff_incl_one ..).trans (Math.PkCert.Suites.coeff_ofList ..)

theorem t256_small : ∀ k : Fin 256, k ≠ 0 → |Cat3.t256.getD k 0| ≤ 1 := by decide +kernel

/-- The value of `v` that puts the threshold between `i - M` and `i - M + 1`. -/
noncomputable def level (D M i : ℕ) : Fin (2 ^ D) :=
  let q := P192T.q; let C := dec q P192T.du num(probeY_P192T)
  ⟨((q + 2 * C * i - 2 * C * M) * 2 ^ D / (num(2 * tHead_P192T) * q) + 1) % 2 ^ D, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

set_option maxRecDepth 4000 in
noncomputable def probe_P192T : Probe P192T where
  M := num(probeM_P192T)
  t₀ := num(tHead_P192T)
  τ := 1
  yc := ⟨num(probeY_P192T), by decide +kernel⟩
  yv i := level P192T.dv num(probeM_P192T) i
  ht₀ := (coeff_t256 0).trans (by decide +kernel)
  hτ k hk := (coeff_t256 k).symm ▸ t256_small k hk
  hM := by decide
  hCL := by decide
  ok := by decide +kernel

end Sylvanite.Witness

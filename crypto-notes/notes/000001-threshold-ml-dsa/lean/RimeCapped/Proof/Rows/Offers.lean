import RimeCapped.Proof.Rows.OffersCheck
import RimeCapped.Proof.Rows.OffersCount
/-! # J p_ok ≤ 4 at each row -/
namespace RimeCapped.Rows
open Finset Common

theorem share_le {L N : ℕ} [NeZero L] (E : (Fin N → ZMod L) → Prop) [DecidablePred E] (h : (#{b | E b} : ℝ) * 2 ^ 14 ≤ (L : ℝ) ^ N) :
    (2 ^ 16 : ℕ) * ((unif (Fin N → ZMod L)).toOuterMeasure {b | E b}).toReal ≤ 4 := by
  have p : (0 : ℝ) < (L : ℝ) ^ N := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Fintype.card_subtype, Nat.cast_pow (L : ℕ), ← mul_div_assoc, div_le_iff₀ p]
  simp only [Set.mem_setOf_eq]
  push_cast
  linarith
theorem offers_le : Offers := fun r hr t => by
  have h := Packed.rows_ok r hr
  simp only [Packed.rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have e : (r.L.toPNat' : ℕ) = r.L := PNat.toPNat'_coe h.1
  refine share_le (L := r.L.toPNat') (fun b => ∑ p, min ((r.edge (b p).val - r.d0) ^ 3) r.cap ≤ r.S0)
    (Packed.check_sound (sc := fun b => min ((r.edge b - r.d0) ^ 3) r.cap) (e ▸ h.2))
end RimeCapped.Rows

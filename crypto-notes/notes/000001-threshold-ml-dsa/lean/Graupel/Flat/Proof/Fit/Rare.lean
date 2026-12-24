import Graupel.Flat.Proof.Plan.Smudge
/-! # Flat Graupel: keys that are not sound are rare -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common Real
open Graupel.Proof Graupel.Proof.Actual Graupel.Proof.Two.Actual Graupel.Reshare
open Graupel.Proof.Two.Up.Held (error)
open Graupel.Proof.Keep (centre norm_centre)
set_option maxRecDepth 100000

/-- The facts on the dealer's draws that the bounds on phases use. -/
def Shift.Short (κ : Up.Keys engine) : Prop := Two.Actual.Drawn κ ∧ (∀ k, ∑ i, κ.k.D k i ^ 2 ≤ 729) ∧
  ¬ 700 < Bind.norm (centre (error κ κ.table).2.1) ∧ ∀ r, ¬ 700 < Bind.norm (LockRing.centred ((error κ κ.table).2.2.2 r))
theorem Shift.short_often : Range.chance (keys engine) (¬ Shift.Short ·) ≤ .ofReal (2 ^ (-193 : ℝ)) := by
  refine (keys_le (B' := fun _ => False) (F := fun D => ¬ ∀ k, ∑ i, D k i ^ 2 ≤ 729) (G := fun e : rowsOk.R =>
    700 < Bind.norm (centre e.2.1) ∨ ∃ r, 700 < Bind.norm (LockRing.centred (e.2.2.2 r))) fun κ h b => .inr ?_).trans ?_
  · by_contra no
    exact b ⟨h, not_not.1 fun a => no (.inl a), fun a => no (.inr (.inl a)), fun r a => no (.inr (.inr ⟨r, a⟩))⟩
  · have none {α : Type} (p : PMF α) : Range.chance p (fun _ => False) = 0 := by simp [Range.chance]
    have a := (one_row noise_key centre norm_centre).trans (two_le (b := -195) (by norm_num))
    have b := Range.chance_exists_le _ _ _ fun r => one_row (noise_lock r) LockRing.centred norm_centred
    have c : (Fintype.card (Fin 20) : ENNReal) * .ofReal (2 ^ (-1254 : ℝ)) ≤ .ofReal (2 ^ (-195 : ℝ)) := by
      refine le_trans ?_ (two_le (a := -1249) (by norm_num))
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        show (-1249 : ℝ) = (5 : ℕ) + -1254 by norm_num, rpow_add two_pos, rpow_natCast]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    have d := add_le_add a (b.trans c)
    rw [twice, show (-195 : ℝ) + 1 = -194 by norm_num] at d
    have e := add_le_add (lanes_long.trans (two_le (b := -194) (by norm_num))) ((Range.chance_or ..).trans d)
    rw [twice, show (-194 : ℝ) + 1 = -193 by norm_num] at e
    rw [none, zero_add]
    exact e
theorem Shift.sound {E : Evaluator} {κ : Keys} (right : E.Right κ) (h : Shift.Short κ.below) : Sound E κ := by
  refine ⟨right, fun i β => ?_⟩
  have same : Up.Held.added κ.below.table 0 = κ.below.table := by simp [Up.Held.added]
  have := exact_of (H := (E.build i β).host) (t := 0) (n := 0) (bad := ∅) h.1 h.2.1 h.2.2.1 (d := 0) rfl
  rw [same] at this
  refine this (fun r => ?_) (right.base i β).promises (right.base i β).products
  have := (Bind.norm_sq _).ge.trans (pow_le_pow_left₀ (Bind.norm_nonneg' _) (not_lt.1 (h.2.2.2 r)) 2)
  exact_mod_cast this.trans (show _ ≤ (42200 : ℝ) ^ 2 by norm_num)
theorem rare : Rare := fun E ε pos h => by
  have a := Shift.short_often
  rw [← keyGenLaw_below, Weights.chance_map] at a
  rw [ENNReal.ofReal_add pos (by positivity)]
  refine le_trans ?_ (add_le_add h a)
  refine le_trans ?_ (Range.chance_or keyGenDist (¬ E.Right ·) fun κ => ¬ Shift.Short κ.below)
  refine Range.chance_mono keyGenDist fun κ _ bad => ?_
  by_contra no
  exact bad (Shift.sound (not_not.1 fun a => no (.inl a)) (not_not.1 fun a => no (.inr a)))
end Graupel.Flat

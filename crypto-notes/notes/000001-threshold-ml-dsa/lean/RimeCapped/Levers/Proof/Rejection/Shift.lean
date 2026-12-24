import RimeCapped.Levers.Proof.Rejection.Engine
import RimeCapped.Proof.Rejection.Shift
/-! # A shift by an integer pair moves the centre and the coset -/
noncomputable section
namespace RimeCapped.Levers.Reject
open Classical Finset Function Real Common Levers.Row RimeCapped.Reject
open scoped ENNReal
variable {ρ : Row} {κ : Choice}

theorem onCoset_shift (F : Fit ρ κ) (A : Mat) (h : Centre) (I : ρ.Places) (w : Vec 6 Fq) (s : Pair) :
    (onCoset 0 A h I w).map (· + s) = onCoset 0 A (h + cast s) I (w + image A s) := by
  obtain ⟨⟨v0, v1⟩, vB, vA, vW⟩ := F.variances
  have h1 (i) : √(ρ.var1 i - 0 * ρ.V0) ≠ 0 := (sqrt_pos.2 (by unfold var1; split_ifs <;> linarith)).ne'
  have h2 (p : Place) : √(var I p - 0 * ρ.VB) ≠ 0 := (sqrt_pos.2 (by unfold var byRow; split_ifs <;> linarith)).ne'
  have e := indep₂_map_add (u1 := h.1) (u2 := h.2) h1 h2 s
  have t : (fun y : Pair => image A y = w) = fun y : Pair => image A (Equiv.addRight s y) = w + image A s := funext fun y => by
    rw [Equiv.coe_addRight, image_add, add_left_inj]
  rw [onCoset, t]
  refine (given_map_equiv _ (Equiv.addRight s) (image A · = w + image A s)).trans ?_
  rw [Equiv.coe_addRight, e]; rfl
/-- The centre minus the shift, moved by c times the key part, is υ c x - c φ. -/
theorem centre_shift (c : Challenge) (x : Pair) : -ρ.shift c (real x) + cast (scale c (whole x).1, scale c (whole x).2) =
    turn ρ.υ1 ρ.υ2 c (real x) - turn 1 1 c (fraction x) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [shift, turn, fraction, cast, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, scale_sub,
      Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cast_scale] <;> ring
theorem release_shift (F : Fit ρ κ) (A : Mat) (x : Pair) (I : ρ.Places) (w : Vec 6 Fq) (c : Challenge) :
    (idealReads A x).release I w c = (onCoset 0 A (-ρ.shift c (real x)) I w).map fun y => y.1 + scale c (whole x).1 := by
  have := onCoset_shift F A (-ρ.shift c (real x)) I w (scale c (whole x).1, scale c (whole x).2)
  rw [centre_shift, image_scale] at this
  rw [idealReads]; dsimp only
  rw [← this, PMF.map_comp]; rfl
end RimeCapped.Levers.Reject

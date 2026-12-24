import RimeCapped.Proof.Rejection.Engine
import RimeCapped.Proof.BasicsGrid
/-! # A shift by an integer pair moves the centre and the coset -/
noncomputable section
namespace RimeCapped.Reject
open Classical Finset Function Real Common Row
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {α β : Type}

theorem map_equiv_apply (p : PMF α) (e : α ≃ β) (a : α) : p.map e (e a) = p a := by
  rw [← mean_ind_eq, mean_map, ← mean_ind_eq]
  exact mean_congr _ fun _ _ => ind_congr e.injective.eq_iff
/-- A test may be read before or after a one-to-one map. -/
theorem given_map_equiv (p : PMF α) (e : α ≃ β) (test : β → Prop) : (given p fun a => test (e a)).map e = given (p.map e) test := by
  have m : (p.map e).toOuterMeasure {b | test b} = p.toOuterMeasure {a | test (e a)} := by rw [← mean_ind, mean_map, mean_ind]
  by_cases z : p.toOuterMeasure {a | test (e a)} = 0
  · rw [given_of_null z, given_of_null (m.trans z)]
  · refine PMF.ext fun b => ?_
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [map_equiv_apply, given_apply z, given_apply (m.trans_ne z), m, map_equiv_apply]
theorem indep₂_map_add {s1 u1 : Fin (5 * 256) → ℝ} {s2 u2 : Fin (6 * 256) → ℝ} (h1 : ∀ i, s1 i ≠ 0) (h2 : ∀ i, s2 i ≠ 0) (t : Pair) :
    (indep₂ (fun i => gauss (s1 i) (u1 i)) fun i => gauss (s2 i) (u2 i)).map (· + t) =
      indep₂ (fun i => gauss (s1 i) (u1 i + t.1 i)) fun i => gauss (s2 i) (u2 i + t.2 i) := ext_mean fun φ => by
  rw [mean_map, Gauss.mean_indep₂, Gauss.mean_indep₂, ← Gauss.each_gauss_map_add h1, ← Gauss.each_gauss_map_add h2]
  simp only [mean_map]; rfl
theorem onCoset_shift (F : Fit ρ κ) (A : Mat) (h : Centre) (I : Places ρ.m) (w : Vec 6 Fq) (s : Pair) :
    (onCoset 0 A h I w).map (· + s) = onCoset 0 A (h + cast s) I (w + image A s) := by
  obtain ⟨v1, vB, vA⟩ := F.variances
  have h1 : √((1 - 0) * ρ.V1) ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
  have h2 (p : Place) : √(var I p - 0 * ρ.VB) ≠ 0 := (sqrt_pos.2 (by unfold var; split_ifs <;> linarith)).ne'
  have e := indep₂_map_add (u1 := h.1) (u2 := h.2) (fun _ => h1) h2 s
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
theorem release_shift (F : Fit ρ κ) (A : Mat) (x : Pair) (I : Places ρ.m) (w : Vec 6 Fq) (c : Challenge) :
    (idealReads A x).release I w c = (onCoset 0 A (-ρ.shift c (real x)) I w).map fun y => y.1 + scale c (whole x).1 := by
  have := onCoset_shift F A (-ρ.shift c (real x)) I w (scale c (whole x).1, scale c (whole x).2)
  rw [centre_shift, image_scale] at this
  rw [idealReads]; dsimp only
  rw [← this, PMF.map_comp]; rfl
end RimeCapped.Reject

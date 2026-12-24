import Ml87.Glaze.Game.Proof.Untested.TwiceZone
import Ml87.Glaze.Game.Proof.Honest.Passing
-- A copy of `Glaze.Game.Proof.Untested.TwiceFront` at the constants of ML-DSA-87.
/-! # A block that serves twice: image, score and proof of the honest member -/
noncomputable section
namespace Glaze.Game.Untested.Proof.TwiceRate
open Common hiding Vec
open MeasureTheory Real Classical JointTest Prem Glaze.Game.Run Glaze.Game.Run.Passing
open Finset hiding image
open scoped ENNReal

/-- Image and score are within `k` of independent at each challenge that the image can give. -/
theorem one_within {Z W C : Type} (q : PMF Z) (im : Z → W) (pick : W → Option C) (sc : Z → C → PMF ℤ) (base : PMF W)
    (f F : ℤ → ℝ≥0∞) {k : ℝ≥0∞}
    (h : ∀ w c, pick w = some c → ∀ n, Within k (mean q fun z => ind (im z = w) * sc z c n) (base w * f n)) :
    Within k (mean q fun z => (pick (im z)).elim 0 fun c => mean (sc z c) F) (mean base (fun w => ind (pick w ≠ none)) * ∑' n, f n * F n) := by
  rw [funext fun z : Z => tsum_cases (im z) fun w => (pick w).elim 0 fun c => mean (sc z c) F, mean_tsum, mean, ← ENNReal.tsum_mul_right]
  refine .tsum fun w => ?_
  cases e : pick w with
  | none => simp [Within]
  | some c =>
    rw [ind_pos (Option.some_ne_none c), mul_one, ← ENNReal.tsum_mul_left]
    simp only [Option.elim_some, mean.eq_1 (sc _ c), ← ENNReal.tsum_mul_left, ← mul_assoc]
    rw [mean_tsum]
    refine .tsum fun n => ?_
    rw [mean_mul_const]
    simpa only [mul_one] using (h w c e n).mul (.refl (F n))

variable {ρ : Row} {R : Rotation} {A : Mat} {x : Pair} {κ : Fin 128 → ℤ} (pick : Common.Vec 8 Fq → Option Chal)
  (s : ∀ t c, pick t = some c → Signer A ρ.B ρ.dev (partyAt ρ x κ c))
/-- A mean over the score at the pick, and zero if there is none. -/
def atPick (ρ : Row) (A : Mat) (x : Pair) (z : Run.Listed × Drawn) (F : Chal → ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  (pick (image A z.2.2)).elim 0 fun c => mean (scored ρ x z.1.1.κ z.2.1.2 c) (F c)
include s
theorem pick_within (w : Twist R) (F : ℤ → ℝ≥0∞) : Within (.ofReal Numbers.es) (mean (front ρ A x κ w) fun z => atPick pick ρ A x z fun _ => F)
    (mean inside (fun t => ind (pick t ≠ none)) * ∑' n, freeMass ρ.B shells n * F n) :=
  one_within _ (fun z : Run.Listed × Drawn => image A z.2.2) pick (fun z c => scored ρ x z.1.1.κ z.2.1.2 c) inside _ F fun t c e n =>
    front_within (s t c e) w t n
theorem picked_ge (w : Twist R) : mean inside (fun t => ind (pick t ≠ none)) ≤
    .ofReal Numbers.es * mean (front ρ A x κ w) fun z => ind (pick (image A z.2.2) ≠ none) := by
  have := shells_prob
  have h := (pick_within pick s w fun _ => 1).2
  simp only [mul_one, ← freeScore_fst, PMF.tsum_coe] at h
  refine h.trans_eq (congrArg _ (congrArg _ (funext fun z => ?_)))
  unfold atPick
  cases pick (image A z.2.2) <;> simp [ind]
theorem far_pick (r : ρ ∈ rows) (w : Twist R) : mean (front ρ A x κ w) (fun z => atPick pick ρ A x z fun _ θ => ind (Far θ)) ≤
    .ofReal Numbers.es * (mean inside (fun t => ind (pick t ≠ none)) * .ofReal 0.0136) :=
  (pick_within pick s w _).1.trans (by gcongr; exact far_le r)
theorem fail_pick {ε : ℝ≥0∞} (fail : ∀ t c, pick t = some c → failure ρ R κ c True ≤ ε) :
    mean R.twist (fun w => mean (front ρ A x κ w) fun z => atPick pick ρ A x z fun c θ => ind ¬ z.1.1.Proves ρ w c z.2.1.1 θ) ≤
      .ofReal Numbers.es * ε := by
  have e (w : Twist R) (z : Run.Listed × Drawn) := tsum_cases (image A z.2.2) fun t => (pick t).elim 0 fun c =>
    mean (scored ρ x z.1.1.κ z.2.1.2 c) fun θ => ind ¬ z.1.1.Proves ρ w c z.2.1.1 θ
  simp only [atPick, e, mean_tsum]
  refine (ENNReal.tsum_le_tsum (g := fun t => inside t * (.ofReal Numbers.es * ε)) fun t => ?_).trans_eq
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  cases p : pick t with
  | none => simp
  | some c =>
    refine (mean_mono _ fun w _ => le_trans (le_of_eq ?_) (drawn_fail (s t c p).honest w t)).trans ?_
    · simp only [front, Prem.drawn, mean_map, mean_bind, mean_bind', mean_pure', Option.elim_some, ind_and, mean_mul]
    · rw [mean_mul, ← failure_eq, mul_comm (ENNReal.ofReal _), mul_assoc]
      gcongr
      exact fail t c p

end Glaze.Game.Untested.Proof.TwiceRate

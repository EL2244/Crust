import Ml87.Glaze.Centred.Game.Statement.Passing
import Ml87.Glaze.Centred.Game.Proof.Honest.Plain
import Ml87.Glaze.Centred.Game.Proof.Honest.Block
import Ml87.Glaze.Centred.Game.Proof.Premises.Masses
import Ml87.Glaze.Centred.Game.Proof.Premises.Rows
import Ml87.Glaze.Common.Tools.Subgaussian
-- A copy of `Glaze.Centred.Game.Proof.Honest.PassingSplit` at the constants of ML-DSA-87.
/-! # An attempt splits into steering and the window -/
noncomputable section
namespace Glaze.Game.Run.Passing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian MeasureTheory Function Classical JointTest Prem
open Finset hiding image pi
open scoped ENNReal
variable {ι α β : Type} [Fintype ι]

theorem mean_tsum (p : PMF α) (g : α → β → ℝ≥0∞) : mean p (fun a => ∑' b, g a b) = ∑' b, mean p (g · b) := by
  simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem within_mean (p : PMF α) {k : ℝ≥0∞} {f g : α → ℝ≥0∞} (h : ∀ a, Within k (f a) (g a)) : Within k (mean p f) (mean p g) :=
  ⟨(mean_mono p fun a _ => (h a).1).trans_eq (mean_mul ..), (mean_mono p fun a _ => (h a).2).trans_eq (mean_mul ..)⟩
/-- A value by the cases of what it reads. -/
theorem tsum_cases (a : α) (g : α → ℝ≥0∞) : g a = ∑' b, ind (a = b) * g b := by
  rw [tsum_eq_single a fun b hb => by rw [ind_neg hb.symm, zero_mul], ind_pos rfl, one_mul]
/-- One of independent draws may be drawn anew. -/
theorem mean_pi_update (p : ι → PMF α) (j : ι) (g : (ι → α) → ℝ≥0∞) :
    mean (pi p) g = mean (pi p) fun y => mean (p j) fun a => g (update y j a) := by
  have e (y : ι → α) : g y = ∑' a, ind (y j = a) * g (update y j a) := by
    rw [← tsum_cases (y j) fun a => g (update y j a), update_eq_self]
  rw [mean_comm, mean_congr _ fun y _ => e y, mean_tsum]
  refine tsum_congr fun a => ?_
  rw [mean_pi_apart p j (fun b => ind (b = a)) (fun y => g (update y j a)) fun y b => by rw [update_idem], mean_ind_eq]
/-- The sum of the cells of independent images is uniform. -/
theorem mean_cells [Nonempty ι] (ten : Bool) (G : Pad 11 → ℝ≥0∞) (hG : ∀ x y, trim ten x = trim ten y → G x = G y) :
    mean (pi fun _ : ι => inside) (fun w => G (∑ i, cellsAt ten (w i))) = mean (Common.unif (Pad 11)) G := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  rw [mean_pi_update _ j, ← mean_const (pi fun _ : ι => inside) (mean _ G)]
  refine congrArg _ (funext fun w => ?_)
  rw [← Proof.inside_cells ten (∑ i ∈ univ \ {j}, cellsAt ten (w i)) hG]
  refine congrArg _ (funext fun a => congrArg G ?_)
  rw [← sum_update_of_mem (mem_univ j)]
  exact sum_congr rfl fun i _ => apply_update (fun _ => cellsAt ten) w j a i
/-- Let image and score of each member be within `k` of independent at each challenge that the images can give. Then a value of the sum
of the scores is within `k` to the number of members of the chance of a challenge times the mean for free scores. -/
theorem split_within {Z W C : Type} (q : ι → PMF Z) (im : Z → W) (pick : (ι → W) → Option C) (sc : ι → Z → C → PMF ℤ) (base : PMF W)
    (f F : ℤ → ℝ≥0∞) {k : ℝ≥0∞}
    (h : ∀ w c, pick w = some c → ∀ i n, Within k (mean (q i) fun z => ind (im z = w i) * sc i z c n) (base (w i) * f n)) :
    Within (k ^ Fintype.card ι)
      (mean (pi q) fun z => (pick fun i => im (z i)).elim 0 fun c => mean (pi fun i => sc i (z i) c) fun θ => F (∑ i, θ i))
      (mean (pi fun _ => base) (fun w => ind (pick w ≠ none)) * ∑' v, sumMass (fun _ : ι => f) v * F v) := by
  rw [funext fun z : ι → Z => tsum_cases (fun i => im (z i)) fun w =>
    (pick w).elim 0 fun c => mean (pi fun i => sc i (z i) c) fun θ => F (∑ i, θ i), mean_tsum, mean, ← ENNReal.tsum_mul_right]
  refine .tsum fun w => ?_
  cases e : pick w with
  | none => simp [Within]
  | some c =>
    have a (z : ι → Z) : ind ((fun i => im (z i)) = w) = ∏ i, ind (im (z i) = w i) := by
      simp only [ind, Fintype.prod_ite_zero, prod_const_one, funext_iff]
    rw [ind_pos (Option.some_ne_none c), mul_one, tsum_sumMass_mul, ← ENNReal.tsum_mul_left]
    simp only [Option.elim_some, a, mean.eq_1 (pi fun i => sc i _ c), pi_apply, ← ENNReal.tsum_mul_left, ← mul_assoc, ← prod_mul_distrib]
    rw [mean_tsum]
    refine .tsum fun n => ?_
    rw [mean_mul_const, mean_pi_prod q fun i z => ind (im z = w i) * sc i z c (n i)]
    simpa only [mul_one] using (Within.prod fun i => h w c e i (n i)).mul (.refl (F (∑ i, n i)))

variable {ρ : Row} {R : Rotation} {A : Mat} {x : Pair} {κ : Fin 128 → ℤ} {c : Chal}
/-- Entry, radius and nonce of one member. -/
def front (ρ : Row) (A : Mat) (x : Pair) (κ : Fin 128 → ℤ) (w : Twist R) : PMF (Listed × Drawn) :=
  (listed κ).bind fun e => (committed ρ A x e w).map (e, ·)
/-- Image and score of one member are nearly independent. -/
theorem front_within (s : Signer A ρ.B (partyAt ρ x κ c)) (w : Twist R) (t : Common.Vec 8 Fq) (n : ℤ) :
    Within (.ofReal Numbers.es) (mean (front ρ A x κ w) fun z => ind (image A z.2.2 = t) * scored ρ x z.1.1.κ z.2.1.2 c n)
      (inside t * freeMass ρ.B shells n) := by
  have := shells_prob
  have e : mean (front ρ A x κ w) (fun z => ind (image A z.2.2 = t) * scored ρ x z.1.1.κ z.2.1.2 c n) =
      mean ((Prem.drawn ρ A x κ w c).map (·.2.2)) fun d => ind (d.2 = n) * ind (image A d.1 = t) := by
    simp only [front, Prem.drawn, mean_map, mean_bind, mean_bind', mean_pure', mean_mul_const, mean_ind_eq]
    simp only [mul_comm]
  have e' : mean ((Prem.drawn ρ A x κ w c).map (·.2.2)) (fun d => ind (d.2 = n) * ind (image A d.1 = t)) =
      ∑' y, if image A (parts y) = t then massOf A (partyAt ρ x κ c) (spherical shells) y n else 0 := by
    rw [mean_ind_snd _ n fun y => ind (image A y = t), ← (Proof.partsEquiv ℤ).tsum_eq]
    exact tsum_congr fun y => (mul_ind ..).trans (if_congr Iff.rfl (drawn_pair s.honest w y n) rfl)
  rw [e, e', ← s.len]
  exact massOf_coset s.honest shells t n

end Glaze.Game.Run.Passing

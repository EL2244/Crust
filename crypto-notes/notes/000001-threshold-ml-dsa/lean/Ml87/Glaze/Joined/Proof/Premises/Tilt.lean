import Ml87.Glaze.Common.Tools.Product
import Ml87.Glaze.Centred.Game.Proof.Premises.Tilt
import Ml87.Glaze.Joined.Proof.Ripple.Sums
-- A copy of `Glaze.Joined.Proof.Premises.Tilt` at the constants of ML-DSA-87.
/-! # The tilted draw of a block covers the true and the ideal masses -/
noncomputable section
namespace Glaze.Game.Joined.Prem
open Common hiding Vec
open Common.Subgaussian Classical Function JointTest
open Finset hiding image
open scoped ENNReal
variable {ι α β : Type} [Fintype ι] {R : Rotation} {K : ℕ} {L : Line} {Z : ℝ}

theorem bind_at (p : PMF α) (f : α → PMF β) (x : β) : (p >>= f) x = mean p fun a => f a x := PMF.bind_apply ..
theorem mean_indep_prod (p : ι → PMF α) (g : ι → α → ℝ≥0∞) : mean (indep p) (fun y => ∏ i, g i (y i)) = ∏ i, mean (p i) (g i) := by
  simp only [mean, indep_apply, ← prod_mul_distrib]
  exact tsum_pi fun i a => p i a * g i a
theorem ind_forall (E : ι → Prop) : ind (∀ i, E i) = ∏ i, ind (E i) := by
  by_cases h : ∀ i, E i
  · rw [ind_pos h, prod_eq_one fun i _ => ind_pos (h i)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [ind_neg h, prod_eq_zero (mem_univ i) (ind_neg hi)]
theorem padWith_update (d : α) (s : Fin K → α) (a : Fin K) (x : α) : padWith d (update s a x) = update (padWith d s) a x := by
  funext k
  by_cases e : k = a
  · rw [e, update_self, padWith_fin, update_self]
  · rw [update_of_ne e]
    unfold padWith
    split_ifs with h
    · exact update_of_ne (fun c => e (congrArg Fin.val c)) ..
    · rfl

/-! ## The toss, with one attempt set apart -/
/-- The rotation and the shifts of one attempt may be drawn anew. -/
theorem respin (a : Fin K) (φ : Spin R → ℝ≥0∞) :
    mean (spinning R K) φ = mean (spinning R K) fun w => mean (twisting R) fun t => φ (t.1, update w.2 a t.2) := by
  simp only [spinning, twisting, mean_bind', mean_pure', mean_const]
  rw [mean_comm (Common.unif _)]
  refine congrArg _ (funext fun u => ?_)
  rw [unif_pi, mean_each_update _ a, mean_comm]
  simp only [padWith_update]
theorem spun_at {a : ℕ} (ha : a < K) (φ : (ι → Twist R) → ℝ≥0∞) : mean (spun ι R K) (fun ω => φ fun l => (ω l).at a) = mean (tossed ι R) φ := by
  have one : (spinning R K).map (·.at a) = twisting R := ext_mean fun ψ => by
    rw [mean_map, respin ⟨a, ha⟩]
    simp only [Spin.at, update_self, mean_const]
  have pi' (p : PMF (Spin R)) : (indep fun _ : ι => p.map (·.at a)) = (indep fun _ : ι => p).map fun ω l => (ω l).at a := by
    rw [show (indep fun _ : ι => p) = Subgaussian.pi fun _ => p from PMF.ext (indep_apply _)]
    exact (PMF.ext (indep_apply _)).trans (pi_map (fun _ => p) fun _ w => w.at a)
  rw [tossed, ← one, pi', mean_map, spun]
theorem spun_split (a : Fin K) (ω : ι → Spin R) : spun ι R K ω =
    tossed ι R (fun l => (ω l).at a) * mean (spun ι R K) fun ω' => ind (∀ l, update (ω' l).2 a ((ω l).2 a) = (ω l).2) := by
  simp only [ind_forall]
  rw [spun, mean_indep_prod _ fun l (w : Spin R) => ind (update w.2 a ((ω l).2 a) = (ω l).2), tossed, indep_apply, indep_apply, ← prod_mul_distrib]
  refine prod_congr rfl fun l _ => ?_
  generalize ω l = w
  rw [← mean_ind_eq, respin a, ← mean_mul]
  refine congrArg _ (funext fun w' => ?_)
  rw [← mean_ind_eq (twisting R), ← mean_mul_const]
  refine congrArg _ (funext fun t => ?_)
  rw [← ind_and]
  exact ind_congr ⟨by rintro rfl; simp [Spin.at], by rintro ⟨rfl, h⟩; exact Prod.ext rfl h⟩
theorem each_rest (f : PMF ℤ) (a : Fin K) (v : Fin K → ℤ) :
    mean (each K fun _ => f) (fun v' => ind (update v' a (v a) = v)) = ∏ i ∈ univ.erase a, f (v i) := by
  have e (v' : Fin K → ℤ) : ind (update v' a (v a) = v) = ∏ i, ind (i ≠ a → v' i = v i) := by
    rw [← ind_forall]; exact ind_congr (by simp [update_eq_iff])
  simp only [e]
  rw [show (each K fun _ => f) = indep fun _ => f from PMF.ext fun y => by rw [each_apply, indep_apply],
    mean_indep_prod _ fun i y => ind (i ≠ a → y = v i), ← mul_prod_erase _ _ (mem_univ a)]
  simp only [ne_eq, not_true, false_imp_iff, ind_pos, mean_const, one_mul]
  exact prod_congr rfl fun i hi => by simp only [ne_of_mem_erase hi, not_false_iff, true_imp_iff, mean_ind_eq]

/-! ## The draw -/
variable (heavy : ℕ → Chal → PMF ((ι → Twist R) × ℤ)) (picks : Fin K → Option Chal)
/-- The heavy draw for attempt `k`, beside the plain values of the others. -/
def branch (ω : ι → Spin R) (v : Fin K → ℤ) (k : Fin K) : PMF ((ι → Spin R) × (Fin K → ℤ)) :=
  (picks k).elim (pure (ω, v)) fun c => (heavy k c).map fun y => (fun l => ((y.1 l).1, update (ω l).2 k (y.1 l).2), update v k y.2)
theorem tilted_eq (hK : 0 < K) (h : ℕ) : tilted L Z h K heavy picks = spun ι R K >>= fun ω => (each K fun _ => (total L h).map (·.1)) >>= fun v =>
    PMF.bernoulli (min (1 / (1 + K * (Z - 1))).toNNReal 1) (min_le_right ..) >>= fun b =>
      if b then pure (ω, v) else PMF.uniformOfFinset univ ⟨⟨0, hK⟩, mem_univ _⟩ >>= branch heavy picks ω v := by
  simp only [tilted, dif_pos hK]; rfl
theorem branch_apply {a : Fin K} {c} (hc : c ∈ picks a) (ω' ω : ι → Spin R) (v' v : Fin K → ℤ) : branch heavy picks ω' v' a (ω, v) =
    heavy a c (fun l => (ω l).at a, v a) * (ind (∀ l, update (ω' l).2 a ((ω l).2 a) = (ω l).2) * ind (update v' a (v a) = v)) := by
  rw [branch, Option.mem_def.1 hc, Option.elim_some, ← mean_ind_eq, mean_map, ← mean_ind_eq (heavy ..), ← mean_mul_const]
  refine congrArg _ (funext fun y => ?_)
  rw [← ind_and, ← ind_and]
  refine ind_congr ⟨fun h => ?_, ?_⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [Spin.at]
  · rintro ⟨rfl, h1, h2⟩
    exact Prod.ext (funext fun l => Prod.ext rfl (h1 l)) h2
theorem one_le_block (hZ : 1 ≤ Z) (K : ℕ) : 1 ≤ 1 + K * (Z - 1) := le_add_of_nonneg_right (mul_nonneg K.cast_nonneg (sub_nonneg.2 hZ))
/-- **Lemma A12 (a) to (c).** -/
theorem tilt (hZ : 1 ≤ Z) (hK : 0 < K) (C : Finset ι) (e : ℕ → ι → Option Entry) (h : ℕ)
    (cover : ∀ a : Fin K, ∀ c ∈ picks a, ∀ x, weight L C (e a) c h x ≤ .ofReal (Z - 1) * heavy a c x) (ω : ι → Spin R) (v : Fin K → ℤ) :
    spun ι R K ω * ∏ a, (total L h).map (·.1) (v a) ≤ .ofReal Z ^ K * tilted L Z h K heavy picks (ω, v) ∧
    ∀ a, ∀ c ∈ picks a, Safe L C (e a) (fun l => (ω l).at a) c (v a) →
      spun ι R K ω * top L h (v a) * ∏ i ∈ univ.erase a, (total L h).map (·.1) (v i) ≤ .ofReal Z ^ K * tilted L Z h K heavy picks (ω, v) := by
  have pw : ENNReal.ofReal (1 + K * (Z - 1)) ≤ .ofReal Z ^ K := by
    rw [← ENNReal.ofReal_pow (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by simpa using one_add_mul_le_pow (a := Z - 1) (by linarith) K)
  set f := (total L h).map (·.1)
  have main : ENNReal.ofReal (1 + K * (Z - 1)) * tilted L Z h K heavy picks (ω, v) = spun ι R K ω * ∏ a, f (v a) + .ofReal (K * (Z - 1)) *
      mean (spun ι R K) fun ω' => mean (each K fun _ => f) fun v' => mean (PMF.uniformOfFinset univ ⟨⟨0, hK⟩, mem_univ _⟩) fun k => branch heavy picks ω' v' k (ω, v) := by
    rw [tilted_eq _ _ hK, bind_at, ← mean_mul, ← each_apply, ← mean_ind_eq (spun ι R K), ← mean_mul_const, ← mean_mul, ← mean_add]
    refine congrArg _ (funext fun ω' => ?_)
    rw [bind_at, ← mean_mul, ← mean_ind_eq (each ..), ← mean_mul, ← mean_mul, ← mean_add]
    refine congrArg _ (funext fun v' => ?_)
    rw [Game.Prem.mixture_apply (one_le_block hZ K), bind_at, add_sub_cancel_left, ← mean_ind_eq (pure _), mean_pure', ← ind_and, Prod.mk.injEq]
  refine ⟨le_trans ?_ (mul_le_mul_left pw _), fun a c hc hs => le_trans ?_ (mul_le_mul_left pw _)⟩
  · rw [main]; exact le_self_add
  rw [main]
  refine (mul_le_mul_left (mul_le_mul_right (Rip.top_le h hs.2.1 hs.2.2) _) _).trans ?_
  rw [mul_add, add_mul, mul_assoc, mul_prod_erase _ (fun i => f (v i)) (mem_univ a)]
  refine add_le_add le_rfl ?_
  have low (g : Fin K → ℝ≥0∞) : (K : ℝ≥0∞)⁻¹ * g a ≤ mean (PMF.uniformOfFinset univ ⟨⟨0, hK⟩, mem_univ _⟩) g := by
    refine le_trans (le_of_eq (congrArg (· * g a) ((PMF.uniformOfFinset_apply_of_mem _ (mem_univ a)).trans ?_).symm)) (le_of_eq_of_le (by rfl) (ENNReal.le_tsum a))
    rw [card_univ, Fintype.card_fin]
  refine le_trans ?_ (mul_le_mul_right (mean_mono _ fun ω' _ => mean_mono _ fun v' _ => low _) _)
  simp only [branch_apply heavy picks hc, mean_mul, mean_mul_const, each_rest]
  have w := cover a c hc (fun l => (ω l).at a, v a)
  rw [weight, if_pos hs.1] at w
  rw [ENNReal.ofReal_mul K.cast_nonneg, ENNReal.ofReal_natCast, mul_mul_mul_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hK.ne') (ENNReal.natCast_ne_top K),
    one_mul, spun_split a ω, mul_right_comm (tossed ι R _), mul_assoc, ← mul_assoc (ENNReal.ofReal _)]
  exact mul_le_mul_left w _
theorem exactCovers : ExactCovers := by
  intro L R Z tail fail ch
  refine ⟨le_rfl, fun C h e c crew f => ⟨0, fun x => ?_, by simp⟩⟩
  have mass := ch.lack C h e c crew f
  rw [exactly, Pi.zero_apply, add_zero]
  split_ifs with m
  · rw [PMF.normalize_apply, mul_left_comm]
    refine le_mul_of_one_le_right' ?_
    rw [← ENNReal.mul_inv_cancel m.1 m.2]
    exact mul_le_mul' mass le_rfl
  · have m0 : ∑' x, weight (R := R) L C e c h x = 0 := by
      by_contra m0
      exact m ⟨m0, ne_top_of_le_ne_top ENNReal.ofReal_ne_top mass⟩
    rw [ENNReal.tsum_eq_zero.1 m0]
    exact zero_le

end Glaze.Game.Joined.Prem

import Ml87.Glaze.Centred.Game.Proof.Premises.Shells
import Ml87.Glaze.Centred.Game.Proof.Premises.Sums
-- A copy of `Glaze.Centred.Game.Proof.Premises.Tilt` at the constants of ML-DSA-87.
/-! # The tilted draw covers the true and the ideal masses -/
noncomputable section
namespace Glaze.Game.Prem
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real
open Finset hiding image
open scoped ENNReal

theorem total_apply {ι : Type} [Fintype ι] (ρ : Row) (v : ℤ) (b : Bool) :
    total ρ (Fintype.card ι) (v, b) = ∑' e, ρ.coin (e, b) * sumMass (fun _ : ι => freeMass ρ.B shells) (v - e) := by
  have := shells_prob
  rw [← mean_ind_eq, ← mean_ind_snd ρ.coin b fun e => sumMass (fun _ : ι => freeMass ρ.B shells) (v - e), total]
  simp only [mean_bind', mean_pure']
  rw [mean_comm]
  refine congrArg _ (funext fun E => ?_)
  rw [← freeSum_fst, ← mean_ind_eq, mean_map, ← mean_mul]
  refine congrArg _ (funext fun n => ?_)
  rw [← ind_and]
  exact ind_congr (by simp only [Prod.mk.injEq, and_comm, eq_sub_iff_add_eq'])
theorem freeMass_inner_le (B : ℝ) (n : ℤ) : freeMass B inner n ≤ freeMass B shells n := by
  have := chiLaw_prob (n := 257) (by norm_num)
  have : SFinite inner := by unfold inner; infer_instance
  have : SFinite extra := by unfold extra; infer_instance
  rw [shells_eq, freeMass_add]
  exact le_self_add

variable {ρ : Row} {R : Rotation}
/-- **Lemma 5 (a).** -/
theorem top_le (h : ℕ) {hi lo v : ℤ} (h1 : ρ.start - hi ≤ v) (h2 : v < ρ.start + Row.window - lo) :
    top ρ h v ≤ (total ρ h).map (·.1) v + lack ρ h hi lo v := by
  have e1 := funext (uncut_split (ι := Fin h) ρ)
  have e2 := total_apply (ι := Fin h) ρ v true
  rw [Fintype.card_fin] at e1 e2
  have e3 : terms (Set.Ico 0 ρ.chain) (sumMass fun _ : Fin h => freeMass ρ.B inner) v ≤ (total ρ h).map (·.1) v := by
    rw [map_fst_bool, e2, coin_terms]
    refine le_add_left ((terms_le (k := 1) (fun n => ?_) v).trans_eq (one_mul _))
    simpa using sumMass_le (c := fun _ : Fin h => 1) (fun _ n => (freeMass_inner_le ρ.B n).trans_eq (one_mul _).symm) n
  have e4 := congrArg (terms (Set.Ico 0 ρ.chain) · v) e1
  rw [top, terms_split ρ.chain, lack, if_pos h1, if_pos h2]
  simp only [terms_add] at e4
  rw [show terms (Set.Ico 0 ρ.chain) (uncut ρ h) v = _ from e4]
  refine (add_le_add (add_le_add le_rfl (add_le_add e3 le_rfl)) le_rfl).trans_eq ?_
  ring
/-- A draw from `p` with the chance `1/Z` and else from `q`. -/
theorem mixture_apply {β : Type} {Z : ℝ} (hZ : 1 ≤ Z) (p q : PMF β) (x : β) :
    .ofReal Z * (PMF.bernoulli (min (1 / Z).toNNReal 1) (min_le_right ..) >>= fun b => if b then p else q) x =
      p x + .ofReal (Z - 1) * q x := by
  have h0 : 0 < Z := one_pos.trans_le hZ
  have h1 : (1 / Z).toNNReal ≤ 1 := Real.toNNReal_le_one.2 ((div_le_one h0).2 hZ)
  have h2 : ENNReal.ofReal Z * (1 / Z).toNNReal = 1 := by
    rw [show ((1 / Z).toNNReal : ℝ≥0∞) = .ofReal (1 / Z) from rfl, ← ENNReal.ofReal_mul h0.le, mul_one_div_cancel h0.ne',
      ENNReal.ofReal_one]
  show _ * PMF.bind _ _ x = _
  rw [PMF.bind_apply, tsum_bool, PMF.bernoulli_apply, PMF.bernoulli_apply]
  simp only [min_eq_left h1, cond_true, cond_false, if_true, Bool.false_eq_true, if_false]
  rw [mul_add, ← mul_assoc, ← mul_assoc, h2, one_mul, add_comm, ENNReal.coe_sub, ENNReal.mul_sub fun _ _ => ENNReal.ofReal_ne_top,
    h2, ENNReal.coe_one, mul_one, ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
theorem tilt (C : Finset (Party ρ)) (e : Party ρ → Option Entry) (c : Chal) {Z : ℝ} (hZ : 1 ≤ Z) (h : ℕ)
    (heavy : PMF ((Party ρ → Twist R) × ℤ)) (cover : ∀ x, weight C e c h x ≤ .ofReal (Z - 1) * heavy x) (ω : Party ρ → Twist R) (v : ℤ) :
    tossed ρ R ω * (total ρ h).map (·.1) v ≤ .ofReal Z * tilted Z h heavy (ω, v) ∧
    (Safe C e ω c v → tossed ρ R ω * top ρ h v ≤ .ofReal Z * tilted Z h heavy (ω, v)) := by
  have flat : plain ρ R h (ω, v) = tossed ρ R ω * (total ρ h).map (·.1) v := by
    rw [plain, ← mean_ind_eq, ← mean_ind_eq (tossed ρ R), ← mean_ind_eq (PMF.map ..), mean_map, mul_comm, ← mean_mul]
    simp only [mean_bind', mean_pure']
    refine congrArg _ (funext fun w => ?_)
    rw [mul_comm, ← mean_mul]
    exact congrArg _ (funext fun n => by rw [← ind_and, Prod.mk.injEq])
  rw [tilted, mixture_apply hZ, flat]
  refine ⟨le_self_add, fun hs => (mul_le_mul' le_rfl (top_le h hs.2.1 hs.2.2)).trans ?_⟩
  rw [mul_add]
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) (cover (ω, v)))
  rw [weight, if_pos hs.1]
theorem exactCovers : ExactCovers := by
  intro ρ R Z tail fail long ch C h e c h1 h2 h3 f x
  have mass := ch.lack C h e c h1 h2 h3 f
  rw [exactly]
  split_ifs with m
  · rw [PMF.normalize_apply, mul_left_comm]
    refine le_mul_of_one_le_right' ?_
    rw [← ENNReal.mul_inv_cancel m.1 m.2]
    exact mul_le_mul' mass le_rfl
  · have m0 : ∑' x, weight (R := R) C e c h x = 0 := by
      by_contra m0
      exact m ⟨m0, ne_top_of_le_ne_top ENNReal.ofReal_ne_top mass⟩
    rw [ENNReal.tsum_eq_zero.1 m0]
    exact zero_le

end Glaze.Game.Prem

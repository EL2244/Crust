import Glaze.Game.Proof.Line.Draws
/-! # Loops, products and weights -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy
open Finset hiding image
open Cost.Leak (expNeg)
open scoped ENNReal
variable {α β : Type}

/-! ## Loops -/
theorem Draws.mean_tryBy (p : PMF β) (ok : β → PMF Bool) (φ : Option β → ℝ≥0∞) :
    mean (tryBy p ok) φ = mean p fun b => ok b true * φ (some b) + ok b false * φ none := by
  simp only [tryBy, mean_bind, mean_map, Draws.mean_bool, if_true, Bool.false_eq_true, if_false]
/-- The first kept draw has about the mean of the kept draws. -/
theorem Draws.le_retry (p : PMF β) (ok : β → PMF Bool) {F : β → ℝ≥0∞} {u a : ℝ≥0∞} (one : u ≤ 1) (ha : a ≤ mean p (ok · true))
    (h : u * mean p (ok · true) ≤ mean p fun b => ok b true * F b) (n : ℕ) (last : β) : u ≤ mean (retry n p ok last) F + (1 - a) ^ n := by
  have e : tryBy p ok none = mean p (ok · false) := by
    rw [← mean_ind_eq, Draws.mean_tryBy]; simp [ind]
  have o : mean p (ok · true) + tryBy p ok none = 1 := by rw [e, ← mean_add]; simp only [Draws.true_add_false, mean_const]
  have b : tryBy p ok none ≤ 1 - a := ENNReal.le_sub_of_add_le_left
    (ne_top_of_le_ne_top ENNReal.one_ne_top (ha.trans (le_self_add.trans o.le))) ((add_le_add_left ha _).trans o.le)
  have s : (mean p fun b => ok b true * F b) = ∑' x, tryBy p ok (some x) * F x := by
    rw [Turned.tsum_some, Draws.mean_tryBy]; simp only [Option.elim, mul_zero, add_zero]
  calc u = u * mean p (ok · true) * ∑ i ∈ range n, tryBy p ok none ^ i + u * tryBy p ok none ^ n := by rw [mul_assoc, ← mul_add, geom o, mul_one]
    _ ≤ (∑' x, tryBy p ok (some x) * F x) * ∑ i ∈ range n, tryBy p ok none ^ i + 1 * (1 - a) ^ n := by rw [← s]; gcongr
    _ ≤ _ := by
      rw [one_mul, ← ENNReal.tsum_mul_right]
      exact add_le_add_left (ENNReal.tsum_le_tsum fun x => (mul_right_comm ..).trans_le (mul_le_mul_left (le_loop _ _ x n) _)) _
theorem given_near' {p : PMF β} {test : β → Prop} {ok : β → Bool} (hok : ∀ b, ok b ↔ test b) {a : ℝ≥0∞} (a0 : a ≠ 0)
    (h : a ≤ p.toOuterMeasure {b | test b}) (n : ℕ) (last : β) :
    Common.excess (given p test) (retry n p (fun b => pure (ok b)) last) ≤ (1 - a) ^ n := excess_le_of_means fun φ one => by
  have e (b) : (pure (ok b) : PMF Bool) true = ind (test b) := by
    rw [← mean_ind_eq, mean_pure']; exact ind_congr (hok b)
  refine Draws.le_retry _ _ (mean_le_one _ one) ?_ ?_ n last <;> simp only [e, mean_ind]
  · exact h
  · rw [mul_comm, mul_mean_given]
    exact mean_mono _ fun b _ => by by_cases c : test b <;> simp [ind, c]
theorem given_near {p : PMF β} {test : β → Prop} {a : ℝ≥0∞} (a0 : a ≠ 0) (h : a ≤ p.toOuterMeasure {b | test b}) (n : ℕ) (last : β) :
    Common.excess (given p test) (retry n p (fun b => pure (decide (test b))) last) ≤ (1 - a) ^ n :=
  given_near' (fun _ => decide_eq_true_iff) a0 h n last
theorem Draws.loop_near (s s' : PMF (Option α)) (last : PMF α) : ∀ n : ℕ, Common.excess (loop s last n) (loop s' last n) ≤ n * Common.excess s s'
  | 0 => (excess_self _).le.trans zero_le
  | n + 1 => by
    rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
    refine excess_bind_le_add _ _ fun o _ => ?_
    cases o with
    | none => exact Draws.loop_near s s' last n
    | some a => exact (excess_self _).le.trans zero_le
theorem retry_near (n : ℕ) (p p' : PMF β) (ok : β → PMF Bool) (last : β) :
    Common.excess (retry n p ok last) (retry n p' ok last) ≤ n * Common.excess p p' :=
  (Draws.loop_near ..).trans (mul_le_mul_right (excess_bind_left ..) _)
theorem mem_retry {n : ℕ} {p : PMF β} {ok : β → PMF Bool} {last b : β} (h : b ∈ (retry n p ok last).support) : b = last ∨ b ∈ p.support := by
  induction n with
  | zero => exact .inl ((PMF.mem_support_pure_iff ..).1 h)
  | succ n ih =>
    obtain ⟨o, ho, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    cases o with
    | none => exact ih h
    | some a =>
      obtain rfl := (PMF.mem_support_pure_iff ..).1 h
      obtain ⟨c, hc, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
      obtain ⟨k, -, e⟩ := (PMF.mem_support_map_iff ..).1 ho
      cases k with
      | false => cases e
      | true => cases e; exact .inr hc

/-! ## Products and weights -/
theorem indep_eq_each {n : ℕ} (p : Fin n → PMF β) : indep p = each n p := PMF.ext fun x => by rw [indep_apply, each_apply]
theorem Draws.every_eq_allBy [Inhabited α] {n : ℕ} (p : Fin n → PMF (Option α)) : Heavy.every p = allBy n p := by
  rw [Heavy.every, indep_eq_each, allBy]
  congr 1
  funext x
  split_ifs with c
  · exact congrArg some (funext fun i => Option.get_eq_getD _)
  · rfl
theorem every_near [Inhabited α] {n : ℕ} (p p' : Fin n → PMF (Option α)) : Common.excess (Heavy.every p) (allBy n p') ≤ ∑ i, Common.excess (p i) (p' i) :=
  Draws.every_eq_allBy p ▸ (excess_map ..).trans (excess_each n p p')
theorem weighted_near {ι : Type} [Fintype ι] [Inhabited ι] {w w' : ι → ℝ≥0∞} {δ : ℝ≥0∞} (top : ∑ i, w i ≠ ⊤) (pos : ∑ i, w i ≠ 0)
    (h : ∑ i, ((w i - w' i) + (w' i - w i)) ≤ δ * ∑ i, w i) (small : δ ≤ 2⁻¹) : Common.excess (weighted w) (weighted w') ≤ 2 * δ :=
  excess_le_of_means fun φ one => by
    have e {w : ι → ℝ≥0∞} (top : ∑ i, w i ≠ ⊤) : (∑ i, w i) * mean (weighted w) φ = ∑ i, w i * φ i := by
      rw [mean, tsum_fintype, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have := weighted_apply (w := w) (by rwa [tsum_fintype]) i
      rw [tsum_fintype] at this
      rw [← mul_assoc, this]
    have l : ∑ i, w' i ≤ ∑ i, w i + ∑ i, (w' i - w i) := (sum_le_sum fun i _ => le_add_tsub).trans_eq sum_add_distrib
    rw [sum_add_distrib] at h
    have top' : ∑ i, w' i ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨top, ENNReal.mul_ne_top (ne_top_of_le_ne_top (by simp) small) top⟩)
      (l.trans (add_le_add_right (le_add_self.trans h) _))
    rw [← ENNReal.mul_le_mul_iff_right pos top, e top]
    calc ∑ i, w i * φ i ≤ ∑ i, (w' i * φ i + (w i - w' i)) := sum_le_sum fun i _ =>
          (mul_le_mul_left le_add_tsub _).trans ((add_mul ..).trans_le (add_le_add_right (mul_le_of_le_one_right' (one i)) _))
      _ ≤ (∑ i, w i + ∑ i, (w' i - w i)) * mean (weighted w') φ + ∑ i, (w i - w' i) := by rw [sum_add_distrib, ← e top']; gcongr
      _ ≤ (∑ i, w i) * mean (weighted w') φ + (∑ i, (w i - w' i) + ∑ i, (w' i - w i)) := by
        rw [add_mul, add_assoc, add_comm (∑ i, (w i - w' i))]
        gcongr
        exact mul_le_of_le_one_right' (mean_le_one _ one)
      _ ≤ _ := by
        rw [mul_add, mul_comm _ (2 * δ)]
        exact add_le_add_right (h.trans (mul_le_mul_left (two_mul δ ▸ le_self_add) _)) _

end Glaze.Game.Line

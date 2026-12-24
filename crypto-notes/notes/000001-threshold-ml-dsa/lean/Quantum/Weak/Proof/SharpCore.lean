import Quantum.Weak.Proof.PairsTable
/-! # Three runs at three passes, and events with their rest -/
noncomputable section
namespace Quantum.Weak
open Classical Common Matrix Reset Puncture
open Textbook (M M_op M_shift)
open scoped ENNReal
variable {Q G α β σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

theorem mid_real {a t : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (ht : 0 < t) (ht1 : t < 1) (p m o : ℝ) :
    ((a + t) / (1 + a * t) * p - (a - t) / (1 - a * t) * m) ^ 2 +
      1 / t ^ 2 * ((a + t) / (1 + a * t) * p + (a - t) / (1 - a * t) * m - 2 * (a * o)) ^ 2 ≤
    (p - m) ^ 2 + 1 / t ^ 2 * (p + m - 2 * o) ^ 2 + 4 * t ^ 2 / (1 - t ^ 4) * (1 - a ^ 2) * o ^ 2 := by
  have h1 : 0 < 1 + a * t := by positivity
  have h2 : 0 < 1 - a * t := by nlinarith
  have h3 : 0 < 1 - t ^ 4 := sub_pos.2 (pow_lt_one₀ ht.le ht1 (by norm_num))
  have h4 : 0 < 1 - a ^ 2 := by nlinarith
  have : 0 ≤ (1 - a ^ 2) * ((1 - t ^ 4) / t ^ 2) * (p / (1 + a * t) + m / (1 - a * t) - 2 * o / (1 - t ^ 4)) ^ 2 := by positivity
  refine le_of_sub_nonneg (this.trans_eq ?_)
  field_simp; ring
theorem step_mid {a t : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (ht : 0 < t) (ht1 : t < 1) (P : S.Basis → Prop) (u v o : S.Basis → ℂ) :
    M (scale ((a + t) / (1 + a * t)) P u - scale ((a - t) / (1 - a * t)) P v) + .ofReal (1 / t ^ 2) *
      M (scale ((a + t) / (1 + a * t)) P u + scale ((a - t) / (1 - a * t)) P v - (2 : ℂ) • scale a P o) ≤
    M (u - v) + .ofReal (1 / t ^ 2) * M (u + v - (2 : ℂ) • o) + .ofReal (4 * t ^ 2 / (1 - t ^ 4) * (1 - a ^ 2)) * M (cut P o) := by
  have h3 : 0 < 1 - t ^ 4 := sub_pos.2 (pow_lt_one₀ ht.le ht1 (by norm_num))
  have h4 : 0 < 1 - a ^ 2 := by nlinarith
  have n := fun x : S.Basis → ℂ => mass_nonneg x
  simp only [M]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (n _) (mul_nonneg (by positivity) (n _)), ← ENNReal.ofReal_add (n _) (mul_nonneg (by positivity) (n _)),
    ← ENNReal.ofReal_add (add_nonneg (n _) (mul_nonneg (by positivity) (n _))) (mul_nonneg (by positivity) (n _))]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [mass, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : P z
  · have r := mid_real ha ha1 ht ht1 (u z).re (v z).re (o z).re
    have m := mid_real ha ha1 ht ht1 (u z).im (v z).im (o z).im
    generalize (a + t) / (1 + a * t) = w at *
    generalize (a - t) / (1 - a * t) = w' at *
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, scale, cut, if_pos hz, Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, add_zero]
    linarith
  · simp [scale, cut, hz]

variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
variable (h : (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β) (hit stop : σ → Q → Prop)
/-- The distance of the runs at the ends of a step, against the weight of the run at its midpoint. -/
theorem mid_inv {a t : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (ht : 0 < t) (ht1 : t < 1) {T : Tree S Q R α} {c ok q d n}
    (hT : T.Caps c ok q d n) (s u v o e) :
    dd E val h hit stop ((a + t) / (1 + a * t)) ((a - t) / (1 - a * t)) T s u v e ≤
      M (u - v) + .ofReal (1 / t ^ 2) * M (u + v - (2 : ℂ) • o) +
        .ofReal (4 * t ^ 2 / (1 - t ^ 4) * (1 - a ^ 2)) * wt E val h hit (fun s x => hit s x ∨ stop s x) a T o s e := by
  induction T generalizing s u v o e q d n with
  | ret x => exact le_add_right le_self_add
  | draw p k ih =>
    rw [dd, wt, ← wsum_mul, ← psum_const p (M (u - v) + _ * M _), ← wsum_add]
    exact wsum_le fun b hb => ih b (hT b hb) s u v o e
  | ask x k ih =>
    rw [dd, wt]
    by_cases a : hit s x
    · rw [if_pos a]; exact le_add_right le_self_add
    by_cases b : stop s x
    · rw [if_neg a, if_pos b]; exact le_add_right le_self_add
    rw [if_neg a, if_neg b, if_neg (not_or.2 ⟨a, b⟩), ← wsum_mul, ← psum_const (lawWith E (h x s) e) (M (u - v) + _ * M _), ← wsum_add]
    exact wsum_le fun r _ => ih r.1.1 (hT.2 r.1.1) r.1.2 u v o r.2
  | act m op k ih =>
    rw [dd, wt, ← M_op_sub hT.1 u v, ← M_op hT.1 (u + v - (2 : ℂ) • o), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => (ih j (hT.2 j) s _ _ (op j *ᵥ o) e).trans_eq ?_
    rw [mulVec_sub, mulVec_add, mulVec_smul]
  | layer l f k ih =>
    rw [dd, wt, mul_add, ← add_assoc]
    refine (ih hT.2.2.2 s _ _ (shift l (adds val h f s e) (scale a (Meets (hit s) l f) o)) e).trans (add_le_add ?_ le_rfl)
    have sh (x y z : S.Basis → ℂ) (w) : shift l w x + shift l w y - (2 : ℂ) • shift l w z = shift l w (x + y - (2 : ℂ) • z) := rfl
    rw [M_layer, sh, M_shift]
    exact step_mid ha ha1 ht ht1 _ u v o
/-- Weights on verdicts that meet a bound at each leaf meet it on the runs. -/
theorem joint {w w' : ℝ} {B C B' C' : Verdict β → ℝ≥0∞} (hB : B (.found true) = 0) (hC : C (.found true) = 0)
    (leaf : ∀ x (u v : S.Basis → ℂ), B x * M u + C x * M v ≤ M (u - v) + (B' x * M u + C' x * M v)) (T : Tree S Q R α) (s u v e) :
    fm E val (weak h fin hit stop w T s) B u e + fm E val (weak h fin hit stop w' T s) C v e ≤ dd E val h hit stop w w' T s u v e +
      (fm E val (weak h fin hit stop w T s) B' u e + fm E val (weak h fin hit stop w' T s) C' v e) := by
  induction T generalizing s u v e with
  | ret a =>
    simp only [weak, fm_after, dd, fm_ret, ← wsum_add]
    rw [← psum_const (lawWith E (fin a s) e) (M (u - v)), ← wsum_add]
    exact wsum_le fun r _ => leaf _ u v
  | draw p k ih => simp only [weak, fm_draw, dd, ← wsum_add]; exact wsum_le fun b _ => ih b s u v e
  | ask x k ih =>
    simp only [weak, dd]; split_ifs
    · exact leaf _ u v
    · exact leaf _ u v
    · simp only [fm_after, ← wsum_add]; exact wsum_le fun r _ => ih r.1.1 r.1.2 u v r.2
  | act m op k ih =>
    simp only [weak, fm_act, dd, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun o _ => ih o s _ _ e
  | layer l f k ih =>
    simp only [fm_weak_layer_pass, dd, hB, hC, zero_mul, add_zero]
    exact (ih s _ _ e).trans (add_le_add le_rfl (add_le_add le_self_add le_self_add))
theorem leaf_lam {lam : ℝ} (hl : 0 < lam) (u v : S.Basis → ℂ) :
    M u + M v ≤ M (u - v) + (.ofReal lam * M u + .ofReal (1 / lam) * M v) := by
  have := step_pairM (w := 0) (w' := 0) (by norm_num) (by norm_num) (by norm_num) hl (fun _ => True) u v
  rw [cut_true u fun _ => trivial, cut_true v fun _ => trivial] at this
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, ENNReal.ofReal_one, one_mul, mul_zero] at this
  exact (add_le_add le_add_self le_rfl).trans this
end Quantum.Weak

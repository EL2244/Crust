import Ml87.Pingo.Proof.Size
import Ml87.Pingo.Proof.Rotations
-- With parts of `Pingo.Bound.Witness.Size`, `Pingo.Coin.Witness.Window` and `Pingo.Scores.Proof.Rounding`.
/-! # The test on a row reads the level, the chain, the window and the last case

The controls on the lack use the term with no cheater. None shows that the bounds read the cheaters or the number 7.3. The mixed row at 17 of 25 has the
deviation `B` of the 1-bit key under the level and the chain of the narrow key. -/
noncomputable section
namespace Ml87.Pingo.Witness
open Real MeasureTheory ProbabilityTheory Set Common _root_.Pingo Coin Scores Bound.Size Scores.Proof
open _root_.Pingo.Relation (dev Tuned)
open scoped ENNReal

lemma no_cheater (p : PMF ℤ) : sumOf p 0 = pure 0 := ext_mean fun g => by simp [sumOf, each]

lemma minus_ge (r : Row) (h : ℕ) (b : ℤ) (hv : 256 * (r.nE + 1 : ℤ) ≤ r.v1 - b) :
    ENNReal.ofReal (2⁻¹ ^ r.nE) ≤ r.deltaMinus (honestTotal (Fin h) (dev r)) b + ENNReal.ofReal (2⁻¹ ^ (r.nE + 1)) := by
  have pt (n : ℤ) : ENNReal.ofReal (2⁻¹ ^ r.nE) ≤ ENNReal.ofReal (2⁻¹ ^ r.nE - rho ^ (r.v1 - b - n : ℤ)) +
      ENNReal.ofReal (2⁻¹ ^ (r.nE + 1)) * ex n := by
    have a : rho ^ (r.v1 - b - n : ℤ) ≤ 2⁻¹ ^ (r.nE + 1) * exp (delta * n) := by
      rw [rho_zpow, Bound.Size.half_pow, ← exp_add, exp_le_exp]
      have : (256 * (r.nE + 1) : ℝ) ≤ r.v1 - b := by exact_mod_cast hv
      push_cast; nlinarith [Scores.Proof.delta_pos]
    rw [ex, ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
  have := mean_mono (honestTotal (Fin h) (dev r)) fun n _ => pt n
  rwa [mean_const, mean_add, mean_mul, show mean _ ex = 1 from Scores.Proof.mean_exp_total (Fin h) (dev r), mul_one] at this

lemma z_ge (r : Row) (w : Tuned r) (hv : 256 * (r.nE + 1 : ℤ) ≤ r.v1) : 1 + 2⁻¹ ^ (r.nE + 1) ≤ rowZ r := by
  have fin : worst r lackMean ≠ ⊤ := ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun _ _ =>
    (Scores.Proof.lackMean_ne_top (r := r) w _ _).lt_top).ne
  have a := minus_ge r (r.active - 0) 0 (by simpa using hv)
  have c : r.deltaMinus (honestTotal (Fin (r.active - 0)) (dev r)) 0 ≤ worst r lackMean := by
    refine le_trans ?_ (Finset.le_sup (f := fun k => lackMean (Fin k) r (honestTotal (Fin (r.active - k)) (dev r)))
      (Finset.mem_range.2 (Nat.succ_pos _)))
    refine le_add_left (le_of_eq ?_)
    rw [bottoms, indep_sum, no_cheater, mean_pure']
  have e := ENNReal.toReal_mono (by finiteness) (a.trans (add_le_add_left c _))
  rw [ENNReal.toReal_add fin (by simp), ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at e
  have q : (0 : ℝ) ≤ (worst r lackMean).toReal := ENNReal.toReal_nonneg
  rw [rowZ, pow_succ] at *
  nlinarith

theorem toGrid_near (Y w : ℝ) : |toGrid Y w - Y| ≤ 1 := by
  have := Int.floor_le Y; have := Int.lt_floor_add_one Y
  rw [toGrid, abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

theorem score_near (θ : ℝ) (x : (ℝ × ℝ) × ℝ) (h1 : |x.1.1| ≤ 2⁻¹ ^ 11) (h2 : |x.1.2| ≤ 2⁻¹ ^ 11) :
    |delta * score θ x - θ| < 1.001 * delta := by
  have a := abs_le.1 (toGrid_near (θ / delta + nu x.1) x.2)
  have e : delta * score θ x - θ = (score θ x - θ / delta) * delta := by field_simp [delta_pos.ne']
  rw [e, abs_mul, abs_of_pos delta_pos]
  refine mul_lt_mul_of_pos_right ?_ delta_pos
  have := abs_le.1 h1; have := abs_le.1 h2; have := offset_mem
  rw [score, abs_lt]
  unfold nu at a ⊢
  norm_num at *
  constructor <;> linarith

theorem support_near (θ : ℝ) : ∀ n ∈ (scoreLaw θ).support, |delta * n - θ| < 1.001 * delta := fun n hn => by
  by_contra c
  refine hn ?_
  rw [scoreLaw_apply, ← lintegral_zero (μ := coins)]
  refine lintegral_congr_ae (ae_coins.mono fun x hx => ?_)
  exact PMF.pure_apply_of_ne _ _ fun e => c (e ▸ score_near θ x hx.1 hx.2)

/-- **Controls**, on each row. With a chain of eight bits for the coin, `Z - 1` is at least `2⁻⁹`. If the window ends at `256 (n_E + 1)`, `Z - 1` is at least `2^{-(n_E + 1)}`. -/
theorem chainNeeded : ∀ x ∈ rows, 1 + 2⁻¹ ^ 9 ≤ rowZ {x.1 with nE := 8} ∧
    1 + 2⁻¹ ^ (x.1.nE + 1) ≤ rowZ {x.1 with v1 := 256 * (x.1.nE + 1)} := fun x h =>
  have w := Proof.tuned (r := x.1) (b := x.2) h
  ⟨z_ge {x.1 with nE := 8} ⟨w.1, w.2, w.3, w.4, w.5⟩ (by exact_mod_cast (show ∀ x ∈ rows, 256 * (8 + 1) ≤ x.1.v1 by decide) x h),
    z_ge {x.1 with v1 := 256 * (x.1.nE + 1)} ⟨w.1, w.2, w.3, w.4, w.5⟩ (by simp)⟩

lemma sum_ge (p : PMF ℤ) (a : ℤ) (n : ℕ) : ∀ g : ℤ → ℝ≥0∞, Monotone g →
    mean p (fun x => ind (a ≤ x)) ^ n * g (n * a) ≤ mean (sumOf p n) g := by
  induction n with
  | zero => intro g _; simp [no_cheater, mean_pure']
  | succ n ih =>
    intro g hg
    rw [mean_sumOf, pow_succ', mul_assoc, ← mean_mul_const]
    refine mean_mono _ fun x _ => ?_
    by_cases c : a ≤ x
    · rw [ind_pos c, one_mul]
      refine le_trans (mul_le_mul_right (hg ?_) _) (ih (fun y => g (x + y)) fun _ _ h => hg (by gcongr))
      push_cast; linarith
    · rw [ind_neg c, zero_mul]; exact zero_le

lemma normal_ge (μ : ℝ) {B s t e : ℝ} (B0 : 0 < B) (s0 : 0 ≤ s) (e0 : 0 ≤ e) (he : e ≤ exp (-(t ^ 2 / 2))) :
    .ofReal ((t - s) * 0.398 * e) ≤ gaussianReal μ (B ^ 2).toNNReal (Ico (μ + s * B) (μ + t * B)) := by
  have v : ((B ^ 2).toNNReal : ℝ) = B ^ 2 := Real.coe_toNNReal _ (sq_nonneg B)
  rw [gaussianReal_apply _ (by simpa using B0.ne')]
  refine le_trans ?_ (setLIntegral_mono' measurableSet_Ico (f := fun _ => .ofReal (0.398 / B * e)) fun y hy =>
    ENNReal.ofReal_le_ofReal ?_)
  · rw [setLIntegral_const, volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp; ring))
  · rw [gaussianPDFReal, v, sqrt_mul (by positivity), sqrt_sq B0.le, mul_inv, div_eq_mul_inv]
    refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity)) (he.trans (exp_le_exp.2 ?_)) e0 (by positivity)
    · rw [le_inv_comm₀ (by norm_num) (by positivity)]
      exact sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d4]⟩
    · rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (show 0 ≤ y - μ by nlinarith [hy.1]) (show y - μ ≤ t * B by linarith [hy.2]) 2
      nlinarith

lemma exp_ge (k : ℕ) {x e : ℝ} (h : e * 2.7182818286 ^ k ≤ 1 - x) : e ≤ exp (-(k + x)) := by
  have a : exp k ≤ 2.7182818286 ^ k := by
    rw [← mul_one (k : ℝ), exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le _
  rw [neg_add, exp_add, exp_neg, ← div_eq_inv_mul, le_div_iff₀ (exp_pos _)]
  rcases le_total e 0 with c | c
  · exact (mul_nonpos_of_nonpos_of_nonneg c (exp_pos _).le).trans (exp_pos _).le
  · linarith [mul_le_mul_of_nonneg_left a c, add_one_le_exp (-x)]

/-- The row 17 of 25 on the 1-bit key. -/
def oneBit : Row := ⟨.ramp, 17, 25, 8, 17, 112500, 22500, 1011, 393, 20, 611766, 1452, 3668, 6656, 17409088038981191037, 17040733001612434541, 56⟩

/-- **Control.** At 17 of 25, the deviation `B` of the 1-bit key under the level and the chain of the narrow key misses the bound on the lack. -/
theorem levelNeeded : (oneBit, 11) ∈ rows ∧
    0.28 < 2 ^ 72 * (rowZ {oneBit with level2 := 101, nE := 12, v0 := 374, v1 := 2590, far := 5376} - 1) := by
  have mem : (oneBit, 11) ∈ rows := by decide
  refine ⟨mem, ?_⟩
  set r : Row := {oneBit with level2 := 101, nE := 12, v0 := 374, v1 := 2590, far := 5376} with hr
  have w := Proof.tuned mem
  have fin : worst r lackMean ≠ ⊤ := ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun _ _ =>
    (Scores.Proof.lackMean_ne_top (r := r) ⟨w.1, w.2, w.3, w.4, w.5⟩ _ _).lt_top).ne
  have d := Scores.Proof.delta_mem
  have B : 0.10109 ≤ dev r ∧ dev r ≤ 0.10111 := by
    have e : dev r = 611766 / 2 ^ 14 * delta := by
      show ((611766 : ℕ) : ℝ) / varpi = _
      rw [varpi]; push_cast; field_simp
    rw [e]; constructor <;> linarith
  generalize hB : dev r = B' at B
  have B0 : 0 < B' := by linarith
  have one : ENNReal.ofReal (1 / 8) ≤ mean (pi1 B') fun x => ind (23 ≤ x) := by
    rw [pi1, JointTest.Proof.mean_mix _ Scores.Proof.measurable_scoreLaw]
    have le (θ : ℝ) : (Ici (-B' ^ 2 / 2 + 0.67 * B')).indicator 1 θ ≤ mean (scoreLaw θ) fun x => ind (23 ≤ x) := by
      by_cases h : θ ∈ Ici (-B' ^ 2 / 2 + 0.67 * B')
      · rw [indicator_of_mem h, Pi.one_apply, ← mean_const (scoreLaw θ) 1]
        refine mean_mono _ fun n hn => (ind_pos ?_).ge
        have a := (abs_lt.1 (support_near θ n hn)).1
        have h' : -B' ^ 2 / 2 + 0.67 * B' ≤ θ := h
        have : (22 : ℝ) < n := by
          by_contra c
          nlinarith [not_lt.1 c]
        exact_mod_cast this
      · rw [indicator_of_notMem h]; exact zero_le
    refine le_trans ?_ (lintegral_mono le)
    rw [lintegral_indicator_one measurableSet_Ici]
    have p1 := normal_ge (-B' ^ 2 / 2) B0 (s := 0.67) (t := 1.2) (e := 0.47) (by norm_num) (by norm_num)
      ((exp_ge 1 (x := -0.28) (by norm_num)).trans_eq (by norm_num))
    have p2 := normal_ge (-B' ^ 2 / 2) B0 (s := 1.2) (t := 2) (e := 0.135) (by norm_num) (by norm_num)
      ((exp_ge 2 (x := 0) (by norm_num)).trans_eq (by norm_num))
    refine le_trans ?_ ((add_le_add p1 p2).trans ?_)
    · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    · rw [← measure_union Ico_disjoint_Ico_same measurableSet_Ico]
      exact measure_mono (union_subset Ico_subset_Ici_self fun y hy => le_trans (by linarith) hy.1)
  have c : mean (sumOf (pi1 B') 17) (gate 374) ≤ worst r lackMean := by
    refine le_trans ?_ (Finset.le_sup (f := fun k => lackMean (Fin k) r (honestTotal (Fin (r.active - k)) (dev r)))
      (Finset.mem_range.2 (Nat.succ_pos _)))
    refine le_add_right (le_of_eq ?_)
    rw [tops, indep_sum, honestTotal, indep_sum, no_cheater, mean_pure', plus_eq, hB]
    simp only [zero_add]
    rfl
  have g : ENNReal.ofReal 0.045 ≤ gate 374 ((17 : ℕ) * 23) := by
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    linarith [add_one_le_exp (delta * 17)]
  have a := (mul_le_mul' (pow_le_pow_left' one 17) g).trans ((sum_ge _ 23 17 _ (gate_mono 374)).trans c)
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)] at a
  have e := ENNReal.toReal_mono fin a
  rw [ENNReal.toReal_ofReal (by norm_num)] at e
  rw [rowZ]
  norm_num at e ⊢
  linarith

section Window
open Finset Classical
/-- The bits that give the digit 0 in both tables. -/
def zeros : DigitBits := (fun _ => false, fun _ => false)
lemma ones_eq_iff : ∀ {n : ℕ} (r : Fin n → Bool) (K : ℕ),
    ones r = K ↔ K ≤ n ∧ (∀ i : Fin n, i.val < K → r i = true) ∧ ∀ i : Fin n, i.val = K → r i = false
  | 0, _, _ => ⟨fun h => ⟨h.ge, fun i => i.elim0, fun i => i.elim0⟩, fun h => (Nat.le_zero.1 h.1).symm⟩
  | n + 1, r, K => by
    unfold ones
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ]
    rcases K with _ | K
    · cases h : r 0 <;> simp
    · have ih := ones_eq_iff (Fin.tail r) K
      cases h : r 0
      · simp
      · simp only [if_true, Nat.add_right_cancel_iff, ih, Fin.tail, Fin.val_succ, Fin.val_zero, Nat.add_le_add_iff_right,
          Nat.add_lt_add_iff_right]
        simp

lemma small {x : ℤ} (h : |x| ≤ 2696) : (|x| : ℤ) * delta ≤ 7.3 := by
  have h' : ((|x| : ℤ) : ℝ) ≤ 2696 := by exact_mod_cast h
  have := Real.log_two_lt_d9
  have d : 2696 * delta ≤ 7.3 := by unfold delta; linarith
  exact (mul_le_mul_of_nonneg_right h' delta_pos.le).trans d

/-- If the last case passes at an honest total `x` within 7.3 nats, part (c) fails for the row. -/
lemma not_window {r : Row} (x : ℤ) (hx : |x| ≤ 2696)
    (h : r.InWindow (r.coin ((zeros, zeros), fun _ => true) + x : ℤ)) : ¬ r.Window := by
  intro hw
  have e := Coin.Proof.total_eq (ι := Unit) (A := univ) (H := univ) (r.coin ((zeros, zeros), fun _ => true)) (ρ := fun _ => 0)
    (o := fun _ => shown x 0) (n := fun _ => x) (nC := 0) subset_rfl (fun _ _ => rfl) (by simp)
  have := (hw Unit univ univ ((zeros, zeros), fun _ => true) (fun _ => 0) (fun _ => shown x 0) (fun _ => x) 0 0 0 subset_rfl
    (fun _ _ => rfl) (by simp) le_rfl le_rfl (small (by simpa using hx)) (small (by simpa using hx))
    (by rw [e]; simpa using h)).1
  exact this.ne ((ones_eq_iff _ _).2 ⟨le_rfl, fun _ _ => rfl, fun i hi => absurd hi i.2.ne⟩)

/-- **Control.** On the same row, with the last case of the chain at `256 n_E`, nearer to the window, the claim of Lemma 9 (c) of proofs/pingo.md (`Row.Window`) fails. -/
theorem farNeeded : ¬ ({oneBit with far := 256 * oneBit.nE} : Row).Window :=
  not_window (-1500) (by norm_num) (by unfold Row.InWindow; decide +kernel)
end Window

end Ml87.Pingo.Witness

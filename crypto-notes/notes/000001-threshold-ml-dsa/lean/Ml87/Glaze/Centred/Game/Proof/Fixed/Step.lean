import Ml87.Glaze.Centred.Game.Proof.Fixed.Exact
import Ml87.Glaze.Centred.JointTest.Proof.NoncePrice
import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Common.Tools.StatDistBind
-- A copy of `Glaze.Centred.Game.Proof.Fixed.Step` at the constants of ML-DSA-87.
/-! # Samplers in fixed point: nonce and score at one latent -/
noncomputable section
namespace Glaze.Game.Fixed
open Common hiding Vec
open MeasureTheory Classical JointTest JointTest.Proof Prem Real Finset
open scoped ENNReal Matrix RealInnerProductSpace

section Tools
variable {β : Type} {p p' q : PMF β} {T : β → Prop}

theorem renyi_le_left {a : ℝ} (ha : 0 ≤ a) {k : ℝ≥0∞} (h : RatioLe k p p') (q : PMF β) : renyi a p q ≤ k ^ a * renyi a p' q := by
  rw [renyi, renyi, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← mul_div_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ ha]
  exact ENNReal.div_le_div_right (ENNReal.rpow_le_rpow (h x) ha) _

theorem event_le_of_renyi {x : ℝ} (h : renyi 16384 p q ≤ .ofReal (exp x)) (x1 : x ≤ 1) {E : Set β} (k : ℕ) (hk : k < 16384)
    (hE : q.toOuterMeasure E ≤ .ofReal (2⁻¹ ^ (k + 1))) : p.toOuterMeasure E ≤ .ofReal (2 * 2⁻¹ ^ k) := by
  refine (event_le_renyi (by norm_num) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h) E).trans ((mul_le_mul'
    (ENNReal.rpow_le_rpow h (by norm_num)) (ENNReal.rpow_le_rpow hE (by norm_num))).trans ?_)
  rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (by positivity) zero_le_two)
  · rw [← exp_mul, ← le_log_iff_exp_le two_pos]; linarith [log_two_gt_d9]
  · have : (k : ℝ) + 1 ≤ 16384 := by exact_mod_cast hk
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (by norm_num)]
    exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by push_cast; linarith)

theorem le_event {s : ℝ} (s0 : 0 ≤ s) (h : p.toOuterMeasure {x | ¬ T x} ≤ .ofReal s) :
    .ofReal (1 - s) ≤ p.toOuterMeasure {x | T x} := by
  rw [ENNReal.ofReal_sub _ s0, ENNReal.ofReal_one, tsub_le_iff_right]
  exact (event_compl p {x | T x}).ge.trans (add_le_add_right h _)

theorem mem_given {s : ℝ} (s0 : 0 ≤ s) (s1 : s < 1) (h : p.toOuterMeasure {x | ¬ T x} ≤ .ofReal s) {x : β}
    (hx : x ∈ (given p T).support) : x ∈ p.support ∧ T x :=
  ⟨support_given_subset hx, given_passes ((ENNReal.ofReal_pos.2 (sub_pos.2 s1)).trans_le (le_event s0 h)).ne' hx⟩

theorem renyi_given_rare {b : ℝ} (h : renyi 16384 p q ≤ .ofReal (exp (16383 * b)))
    (rare : p.toOuterMeasure {x | ¬ T x} ≤ .ofReal (2 * 2⁻¹ ^ 229)) :
    renyi 16384 (given p T) q ≤ .ofReal (exp (16383 * (b + 2⁻¹ ^ 200))) := by
  refine (renyi_le_left (by norm_num) (ratioLe_given_of_le (le_event (by positivity) rare)) q).trans ((mul_le_mul_right h _).trans ?_)
  rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_rpow_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_add, add_comm (16383 * b), exp_add]
  refine mul_le_mul_of_nonneg_right ((rpow_le_rpow (by norm_num) (le_trans (by norm_num) (add_one_le_exp (2⁻¹ ^ 227)))
    (by norm_num)).trans ?_) (exp_pos _).le
  rw [← exp_mul]; exact exp_le_exp.2 (by norm_num)

theorem given_of_forall (h : ∀ x, T x) : given p T = p := by
  have e : p.toOuterMeasure {x | T x} = 1 := by
    rw [← mean_ind, mean_congr _ fun x _ => ind_pos (h x), mean_const]
  ext x
  rw [given_apply (by rw [e]; exact one_ne_zero), if_pos (h x), e, inv_one, mul_one]

theorem sum_sq_add_le {ι : Type} [Fintype ι] {a b : ι → ℝ} {e f : ℝ} (e0 : 0 ≤ e) (f0 : 0 ≤ f) (ha : ∑ i, a i ^ 2 ≤ e ^ 2)
    (hb : ∑ i, b i ^ 2 ≤ f ^ 2) : ∑ i, (a i + b i) ^ 2 ≤ (e + f) ^ 2 := by
  have c : ∑ i, a i * b i ≤ e * f :=
    (abs_le_of_sq_le_sq' ((sum_mul_sq_le_sq_mul_sq univ a b).trans (by rw [mul_pow]; gcongr)) (by positivity)).2
  simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith
end Tools

section Nonce
variable {d m : ℕ} {W : Type} [Finite W] {I : Images d W} {P : Glaze.Party d m} {s : Fin d → ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
  {base : PMF (Fin d → ℤ)} {centre : (Fin d → ℤ) → Fin d → ℝ} {keep : (Fin d → ℤ) → Fin d → ℤ → ℝ}

/-- The programs keep most images. -/
theorem kept_often (sh : Shapes I P s M) (pos : (noise P).PosDef) (g : Vec (m + 1)) {b e : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 2⁻¹ ^ 80)
    (e1 : e ^ 2 ≤ 2⁻¹ ^ 80) (hb : renyi 16384 base (gaussVec s) ≤ .ofReal (exp (16383 * b)))
    (hc : ∀ n ∈ base.support, (∀ i, JointTest.Keeps (centre n i) (keep n i)) ∧
      ∑ i, (centre n i - (P.lift *ᵥ (Glaze.Party.head g).ofLp + M *ᵥ fun j => (n j : ℝ)) i) ^ 2 ≤ e ^ 2) :
    (base.bind fun n => indep fun i => rounded (centre n i) (keep n i)).toOuterMeasure {y | ¬ I.image y ∈ I.good} ≤
      .ofReal (2 * 2⁻¹ ^ 10) := by
  have := Fintype.ofFinite W
  have h := noncePrice d m W { I with good := univ } P s M g b e base centre keep ⟨sh.size, sh.wide, sh.cov, sh.shape, sh.stretch,
    ⟨sh.smooth.1, sh.smooth.2.1.mono (subset_univ _), sh.smooth.2.2⟩, sh.share.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.2 (card_le_univ _)) sh.smooth.1.le)⟩ b0 b1 e1 hb hc
  rw [programNonce, nonceLaw, given_of_forall fun _ => mem_univ _, given_of_forall fun _ => mem_univ _] at h
  refine event_le_of_renyi h ?_ 10 (by norm_num) ?_
  · rw [← mul_div_assoc, div_le_one (by norm_num)]
    have t1 : (2⁻¹ : ℝ) ^ 80 ≤ 1 / 10 ^ 20 := by norm_num
    have t2 : (2⁻¹ : ℝ) ^ 92 ≤ 1 / 10 ^ 20 := by norm_num
    have t3 : (2⁻¹ : ℝ) ^ 8 ≤ 1 / 2 := by norm_num
    linarith
  · refine (ENNReal.le_ofReal_iff_toReal_le (event_ne_top _ _) (by positivity)).2 ?_
    have a := (good_share sh pos (P.lift *ᵥ (Glaze.Party.head g).ofLp)).2
    refine (toReal_event_compl _ {y | I.image y ∈ I.good}).trans_le ?_
    norm_num at a ⊢; linarith

omit [Finite W] in
/-- A rare cut of `n₀` moves the nonce little. -/
theorem statDist_cut {T : (Fin d → ℤ) → Prop} (rare : base.toOuterMeasure {x | ¬ T x} ≤ .ofReal (2 * 2⁻¹ ^ 229))
    (kept : ((given base T).bind fun n => indep fun i => rounded (centre n i) (keep n i)).toOuterMeasure {y | ¬ I.image y ∈ I.good} ≤
      .ofReal (2 * 2⁻¹ ^ 10)) :
    statDist (programNonce I base centre keep) (programNonce I (given base T) centre keep) ≤ 2⁻¹ ^ 227 := by
  let k (n) := indep fun i => rounded (centre n i) (keep n i)
  have near : Common.excess (base.bind k) ((given base T).bind k) ≤ .ofReal (2 * 2⁻¹ ^ 229) :=
    (excess_bind_left ..).trans ((excess_comm ..).trans_le ((excess_given ..).trans rare))
  have half : ENNReal.ofReal 2⁻¹ ≤ .ofReal (1 - (2 * 2⁻¹ ^ 10 + 2 * 2⁻¹ ^ 229)) := ENNReal.ofReal_le_ofReal (by norm_num)
  refine (statDist_given_given (show (0 : ℝ) < 2⁻¹ by norm_num) (half.trans (le_event (by positivity) ?_))
    (half.trans (le_event (by positivity) (kept.trans (ENNReal.ofReal_le_ofReal (by norm_num)))))).trans ?_
  · rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (event_le_add_excess _ _ _).trans (add_le_add kept near)
  · rw [div_le_iff₀ (by norm_num)]
    exact ((statDist_le_iff (by positivity)).2 near).trans (by norm_num)
end Nonce

variable {ρ : Row} {R : Rotation} {A : Mat} {x : Pair} {κ : Fin 128 → ℤ}

/-- Nonce and score of the programs at the latent `g`, with `n₀` from `base`. -/
def programAt (P : RowRoutine ρ R) (A : Mat) (x : Pair) (κ : Fin 128 → ℤ) (base : PMF Nonce) (c : Pair → Option Chal) (g : P.Latent) :
    PMF (Pair × ℤ) := do
  let y := parts (← programNonce (images A) base (P.centre x κ g) (P.keep x κ g))
  pure (y, ← (c y).elim (pure 0) (P.draws.scored x κ g))

/-- The price of nonce and score, where the latent moves by `μ`. -/
def cost (e μ : ℝ) : ℝ := (2 ^ (-81.7 : ℝ) + 2⁻¹ ^ 200 + 64 * (e + 46958 * μ) ^ 2 + 2⁻¹ ^ 92) / (1 - 2⁻¹ ^ 8) +
  (1.01 * 2 ^ 42 * (2⁻¹ ^ 65 + 0.129 * μ) ^ 2 + 2 ^ (-88.5 : ℝ))

theorem base_le : (2 : ℝ) ^ (-81.7 : ℝ) + 2⁻¹ ^ 200 ≤ 2⁻¹ ^ 80 :=
  (add_le_add_left (Glaze.Proof.two_rpow_le 81 (by norm_num)) _).trans (by norm_num)

theorem renyi_programAt (hS : ScorePart) {P : RowRoutine ρ R} {M} (sh : Shapes (images A) ((ρ.checked x κ).party 0) ρ.devs M)
    (lift : ∀ v, ∑ i, (((ρ.checked x κ).party 0).lift *ᵥ v) i ^ 2 ≤ 46958 ^ 2 * ∑ t, v t ^ 2)
    (key : ∀ c, Fit c → ‖(partyAt ρ x κ c).key‖ ≤ 0.129) {base : PMF Nonce}
    (hb : renyi 16384 base (gaussVec ρ.devs) ≤ .ofReal (exp (16383 * (2 ^ (-81.7 : ℝ) + 2⁻¹ ^ 200))))
    {g : P.Latent} {g' g₀ : Vec 257} {e μ : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 2⁻¹ ^ 42) (μ1 : μ ≤ 1.001 * 2⁻¹ ^ 57) (move : ‖g' - g₀‖ ≤ μ)
    (centre : ∀ n ∈ base.support, (∀ i, JointTest.Keeps (P.centre x κ g n i) (P.keep x κ g n i)) ∧ ∑ i, (P.centre x κ g n i -
      (((ρ.checked x κ).party 0).lift *ᵥ (Party.head (m := 256) g').ofLp + M *ᵥ fun j => (n j : ℝ)) i) ^ 2 ≤ e ^ 2)
    (score : ∀ c, Fit c → |P.score κ g c - (partyAt ρ x κ c).padded g'| ≤ 2⁻¹ ^ 65 ∧ ∀ v : Word 192, v.Kept → ∃ z',
      |z' - normalAt v| ≤ 2⁻¹ ^ 78 ∧ |P.units κ g c v - (P.score κ g c + 2⁻¹ ^ 14 * z' - 2⁻¹ ^ 29) / unit| ≤ 2⁻¹ ^ 56)
    {c : Pair → Option Chal} (fit : ∀ y, ∀ c' ∈ c y, Fit c') :
    renyi 16384 (programAt P A x κ base c g) (exactAt ρ A x κ c g₀) ≤ .ofReal (exp (16383 * cost e μ)) := by
  have a1 : (1 : ℝ) < 16384 := by norm_num
  have μ0 := (norm_nonneg _).trans move
  have head : ∑ t, (Party.head (m := 256) (g' - g₀)).ofLp t ^ 2 ≤ μ ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) move 2)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc (n := 256)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hN := noncePrice _ _ _ (images A) _ _ M g₀ _ (e + 46958 * μ) base (P.centre x κ g) (P.keep x κ g) sh (by positivity) base_le
    ((pow_le_pow_left₀ (by positivity) (add_le_add e1 (mul_le_mul_of_nonneg_left μ1 (by norm_num))) 2).trans (by norm_num)) hb
    fun n hn => ⟨(centre n hn).1, le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (sum_sq_add_le e0 (by positivity) (centre n hn).2
      ((lift _).trans ((mul_le_mul_of_nonneg_left head (by positivity)).trans_eq (mul_pow ..).symm)))⟩
  swap
  · rw [show (Party.head (m := 256) (g' - g₀)).ofLp = (Party.head (m := 256) g').ofLp - (Party.head (m := 256) g₀).ofLp from rfl,
      Matrix.mulVec_sub]
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [cost, mul_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  refine (renyi_bind_le_mul a1 _ _ fun y _ => (renyi_bind_left a1 _ _ _).trans ?_).trans (mul_le_mul_left hN _)
  cases h : c (parts y) with
  | none => exact (renyi_self a1 _).trans_le (ENNReal.one_le_ofReal.2 (one_le_exp (by positivity)))
  | some c' =>
    obtain ⟨s1, s2⟩ := score c' (fit _ _ h)
    refine hS _ _ _ _ ((abs_sub_le _ _ _).trans (add_le_add s1 ?_))
      ((add_le_add_right (mul_le_mul_of_nonneg_left μ1 (by norm_num)) _).trans (by norm_num)) s2
    rw [Party.padded, Party.padded, sub_sub_sub_cancel_right, neg_sub_neg, abs_sub_comm, ← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (key c' (fit _ _ h)) move (norm_nonneg _) (by norm_num))

end Glaze.Game.Fixed

import Common.Ladder.Proof.RoundedTop
import Whiteout.Proof.Entropy
import Whiteout.Proof.Game
import Whiteout.Statement.Claim
/-! # From the hops to the claims -/

noncomputable section
namespace Whiteout
open Common Classical Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {N : ℕ} [NeZero N] {S : Setting N} {Ω : Type} (hS : S.Valid)
def spread (w1 : Vec 6 (ZMod 16)) : Vec 6 Fq := fun k => (523776 * (w1 k).val : Fq)

def solution (A : Mat) (R : Rule N) (t : Vec 6 Fq) (x : Seed × Vec 5 Fq × Vec 6 Bool) : Base.Ring.Ix → ℤ :=
  ofPair (centred x.2.1, centred (spread (recomputed A R t x) - (A.app x.2.1 - scale (R.ball x.1) t)))

theorem sum_abs_int (c : Base.Ring.Chal) : ∑ k, |c.1 k| ≤ (49 : ℕ) := by
  have := sum_abs c
  exact_mod_cast this.le

theorem gap_le (A : Mat) (c : Base.Ring.Chal) (t : Vec 6 Fq) (z : Vec 5 Fq) (h : Vec 6 Bool) :
    size (centred (spread (fun i => useHint (h i) ((A.app z - scale c.1 (scaleUp (high t))) i)) -
      (A.app z - scale c.1 t))) ≤ 724481 := by
  have e : A.app z - scale c.1 t = (A.app z - scale c.1 (scaleUp (high t))) - scale c.1 (modq (low t)) := by
    rw [Ladder.scaleUp_eq, Ladder.scale_sub]; abel
  rw [e, ← sub_add]
  refine (Ladder.size_add _ _).trans ?_
  have h1 := Ladder.size_useHint h (A.app z - scale c.1 (scaleUp (high t)))
  have h2 : size (centred (scale c.1 (modq (low t)))) ≤ 49 * size (low t) := by
    rw [Regularity.scale_modq]; exact (Ladder.size_modq _).trans (size_scale_le (sum_abs_int c) _)
  have h3 := Ladder.size_low t
  exact le_trans (add_le_add h1 (h2.trans (Nat.mul_le_mul_left 49 h3))) (by norm_num)

theorem abs_le_of_size {m : ℕ} {v : Fin m → ℤ} (h : size v ≤ 724481) (i) : |v i| ≤ 724481 := by
  have := Ladder.le_size v i
  rw [Int.abs_eq_natAbs]; omega

theorem size_le_of_abs {m : ℕ} {v : Fin m → ℤ} (h : ∀ i, |v i| ≤ 724481) : size v ≤ 724481 :=
  Ladder.size_le_iff.2 fun i => by have := h i; rw [Int.abs_eq_natAbs] at this; omega
theorem cancel {G : Type} [AddCommGroup G] (a b s : G) : a + (s - (a - b)) - b = s := by abel
theorem solve {G : Type} [AddCommGroup G] {a b s u : G} (h : a + u - b = s) : s - (a - b) = u := by rw [← h]; abel

theorem image_centred (A : Mat) (z : Vec 5 Fq) (u : Vec 6 Fq) : abar A (ofPair (centred z, centred u)) = A.app z + u := by
  change image A (toPair (ofPair _)) = _
  rw [toPair_ofPair, Common.image, Ladder.modq_centred, Ladder.modq_centred]

variable {R : Rule N} (hR : R.Valid) (A : Mat)

omit [NeZero N] in
theorem solution_le (hR : R.Valid) (t : Vec 6 Fq) (x : Seed × Vec 5 Fq × Vec 6 Bool)
    (h : size (centred x.2.1) < 524288 - 196) (i : Base.Ring.Ix) : |solution A R t x i| ≤ 724481 := by
  rcases i with i | i
  · exact abs_le_of_size (le_trans (le_of_lt h) (by norm_num)) _
  · have e := gap_le A ⟨R.ball x.1, ball_challenge hR x.1⟩ t x.2.1 x.2.2
    have side (u v) : ofPair (u, v) (.inr i) = v (finProdFinEquiv i) := rfl
    unfold solution recomputed
    rewrite [side]
    exact abs_le_of_size e _

theorem extract : General.Extract (par hS hR A) spread 724481 (solution A R) := fun t x h =>
  ⟨(congrArg (· - scale (R.ball x.1) t) (image_centred A _ _)).trans (cancel _ _ _), solution_le A hR t x h⟩

theorem fill_eq (T : Table) (U : Set Point) : T.fill U = General.fill (τ := ty N) T U := by
  unfold Table.fill General.fill General.unif
  congr!

theorem run_same (B : Adversary N) (n : ℕ) (sol) (t : Vec 6 Fq) : ∀ m,
    (toStmsis hS hR A B n).run t m = (General.Cap.B2c (lifted A R B n) (hyp hS hR A) sol cap).run t m
  | 0 => rfl
  | m + 1 => by
    rw [Solver.run, General.Solver.run, run_same B n sol t m]
    simp only [fill_eq (N := N)]
    rfl

theorem succ_le (B : Adversary N) (n m : ℕ) :
    General.solveProb (par hS hR A) spread 724481 (General.Cap.B2c (lifted A R B n) (hyp hS hR A) (solution A R) cap) m ≤
      (toStmsis hS hR A B n).success A R.ball m := by
  rw [General.solveProb, Solver.success, mean, tsum_fintype]
  refine sum_le_sum fun t _ => mul_le_mul' (le_of_eq ?_) ?_
  · unfold General.unif; congr!
  · rw [run_same hS hR A B n (solution A R)]
    refine measure_mono ?_
    rintro p ⟨x, hx, h1, h2⟩
    refine ⟨x, hx, size_le_of_abs fun i => ?_, size_le_of_abs fun i => ?_⟩
    · have h3 := h2 (.inl (finProdFinEquiv.symm i))
      simp only [General.Cap.B2c, General.B2, solution, ofPair, unflat, Sum.elim_inl, Equiv.apply_symm_apply] at h3
      exact h3
    · have e := solve ((congrArg (· - scale (R.ball x) t) (image_centred A _ _)).symm.trans h1)
      have key (u) (w w' : Vec 6 Fq) (e : w = w') (h : |ofPair (u, centred w') (.inr (finProdFinEquiv.symm i))| ≤ 724481) :
          |centred w i| ≤ 724481 := by simpa only [e, ofPair, unflat, Sum.elim_inr, Equiv.apply_symm_apply] using h
      have out (sol) : ((General.Cap.B2c (lifted A R B n) (hyp hS hR A) sol cap).out p.1).2 =
          sol p.1.1.b.view.1.1 ((lifted A R B n).out p.1.1.b.view).2 := rfl
      rewrite [out, solution] at h2
      exact key _ _ _ e (h2 _)

theorem capped_prob {τ : General.Ty} [Nonempty τ.Salt] {P : General.Par τ} (𝒜 : General.Adv τ) {L : General.Led P} {w : General.Wid τ}
    (H : General.Hyp P L w) (sol c t m) (p : IsProbabilityMeasure ((General.Cap.B2c 𝒜 H sol c).run t 0)) :
    IsProbabilityMeasure ((General.Cap.B2c 𝒜 H sol c).run t m) := by
  rw [General.Cap.run_eq]; infer_instance

theorem run_le_one (B : Adversary N) (n : ℕ) (t : Vec 6 Fq) (m : ℕ) : (toStmsis hS hR A B n).run t m Set.univ ≤ 1 := by
  have := (toStmsis hS hR A B n).prob t
  have p : IsProbabilityMeasure ((toStmsis hS hR A B n).run t 0) := by rw [Solver.run]; infer_instance
  rw [run_same hS hR A B n (solution A R)]
  exact (capped_prob (τ := ty N) _ _ _ _ t m p).measure_univ.le

theorem success_le_one (B : Adversary N) (n : ℕ) (ball m) : (toStmsis hS hR A B n).success A ball m ≤ 1 :=
  mean_le_one _ fun t => (measure_mono (Set.subset_univ _)).trans (run_le_one hS hR A B n t m)

theorem ask_le (B : Adversary N) (n : ℕ) (y) : ((toStmsis hS hR A B n).ask y).ncard ≤ 256 := by
  change (if y.1.op (par hS hR A) (lifted A R B n) = 0 then y.1.ask (par hS hR A) (lifted A R B n) else ∅).ncard ≤ 256
  split_ifs
  · unfold General.Y4.ask
    split
    · rename_i p _
      exact (Set.ncard_le_ncard (t := {p}) (fun x hx => hx.1) (Set.toFinite _)).trans (by simp)
    · split_ifs
      · refine (Set.ncard_le_ncard (fun x hx => hx.1) (Set.toFinite _)).trans ?_
        rw [← Set.image_univ]
        exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [Set.ncard_univ])
      · simp
    · simp
  · simp

theorem measurable_joined : Measurable joined :=
  Measurable.of_eval fun i => by
    rcases i with p | p
    · exact (measurable_pi_apply (finProdFinEquiv p)).comp measurable_fst
    · exact (measurable_pi_apply (finProdFinEquiv p)).comp measurable_snd

theorem unflat_law (m : ℕ) (a : ℝ) : MeasurePreserving (unflat : Vec m ℝ → _) (normal m a)
    (Measure.pi fun _ : Fin m × Fin 256 => gaussianReal 0 (a ^ 2).toNNReal) :=
  (measurePreserving_piCongrLeft (fun _ : Fin (m * 256) => gaussianReal 0 (a ^ 2).toNNReal) finProdFinEquiv).symm

theorem joined_law (a1 a2 : ℝ) : MeasurePreserving joined ((normal 5 a1).prod (normal 6 a2)) (AdaptiveHints.Proof.Gd 0 (Base.Ring.blk a1 a2)) := by
  have h := (measurePreserving_sumPiEquivProdPi_symm fun i : Base.Ring.Ix =>
    gaussianReal 0 (Base.Ring.blk a1 a2 i ^ 2).toNNReal).comp ((unflat_law 5 a1).prod (unflat_law 6 a2))
  have e : AdaptiveHints.Proof.Gd 0 (Base.Ring.blk a1 a2) = Measure.pi fun i : Base.Ring.Ix => gaussianReal 0 (Base.Ring.blk a1 a2 i ^ 2).toNNReal := by
    unfold AdaptiveHints.Proof.Gd
    congr 1; funext i; congr 1
    exact (Real.toNNReal_of_nonneg (sq_nonneg _)).symm
  rw [e]
  convert h using 1
  funext f i
  rcases i with p | p <;> rfl

theorem frac_joined (e : Vec 5 ℝ × Vec 6 ℝ) :
    AdaptiveHints.Proof.Rounded.frac (joined e) = joined (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i)) := by
  funext i; rcases i with p | p <;> rfl

theorem rnd_joined (e : Vec 5 ℝ × Vec 6 ℝ) :
    toPair (AdaptiveHints.Proof.Rounded.rnd (joined e)) = (fun i => round (e.1 i), fun i => round (e.2 i)) :=
  Prod.ext (flat_unflat fun i => round (e.1 i)) (flat_unflat fun i => round (e.2 i))

theorem mean_support {α : Type} (p : PMF α) (h : α → ℝ≥0∞) : mean p h = ∑' a : p.support, p a * h a :=
  (tsum_subtype_eq_of_support_subset (s := p.support) (f := fun a => p a * h a) fun _ ha => left_ne_zero_of_mul ha).symm

theorem lintegral_mean {α X : Type} [MeasurableSpace X] (μ : Measure X) (p : PMF α) {g : α → X → ℝ≥0∞}
    (hg : ∀ a, Measurable (g a)) : ∫⁻ x, mean p (fun a => g a x) ∂μ = mean p fun a => ∫⁻ x, g a x ∂μ := by
  have := p.support_countable.to_subtype
  simp only [mean_support]
  rw [lintegral_tsum fun a : p.support => ((hg a).const_mul _).aemeasurable]
  exact tsum_congr fun a => lintegral_const_mul _ (hg a)

theorem measurable_mean {α X : Type} [MeasurableSpace X] (p : PMF α) {g : α → X → ℝ≥0∞}
    (hg : ∀ a, Measurable (g a)) : Measurable fun x => mean p fun a => g a x := by
  have := p.support_countable.to_subtype
  simp only [mean_support]
  exact Measurable.tsum fun a => (hg a).const_mul _

section
variable (a1 a2 : ℝ) (ν : PMF Ω) {g : Ω → Mat → (Base.Ring.Ix → ℝ) → Vec 6 Fq → ℝ≥0∞}
  (hg : ∀ ω A t, Measurable fun f => g ω A f t)
include hg

theorem measurable_real (ω A) : Measurable fun e => g ω A (AdaptiveHints.Proof.Rounded.frac e) (abar A (AdaptiveHints.Proof.Rounded.rnd e)) :=
  (measurable_from_prod_countable_left (f := fun p : (Base.Ring.Ix → ℝ) × (Base.Ring.Ix → ℤ) => g ω A p.1 (abar A p.2))
    fun r => hg ω A (abar A r)).comp (AdaptiveHints.Proof.Rounded.measurable_frac.prodMk AdaptiveHints.Proof.Rounded.measurable_rnd)

theorem measurable_ideal (ω A) : Measurable fun e => mean (unif (Vec 6 Fq)) fun t => g ω A (AdaptiveHints.Proof.Rounded.frac e) t :=
  measurable_mean _ fun t => (hg ω A t).comp AdaptiveHints.Proof.Rounded.measurable_frac

omit hg in
theorem swap_out {G : Ω → Mat → (Base.Ring.Ix → ℝ) → ℝ≥0∞} (hG : ∀ ω A, Measurable (G ω A)) :
    ∫⁻ e, mean (unif Mat) (fun A => mean ν fun ω => G ω A (joined e)) ∂(normal 5 a1).prod (normal 6 a2) =
      mean ν fun ω => mean (unif Mat) fun A => ∫⁻ e, G ω A e ∂AdaptiveHints.Proof.Gd 0 (Base.Ring.blk a1 a2) := by
  rw [mean_comm ν, lintegral_mean _ _ (g := fun A e => mean ν fun ω => G ω A (joined e)) fun A =>
    measurable_mean _ fun ω => (hG ω A).comp measurable_joined]
  refine congrArg _ (funext fun A => ?_)
  rw [lintegral_mean _ _ (g := fun ω e => G ω A (joined e)) fun ω => (hG ω A).comp measurable_joined]
  exact congrArg _ (funext fun ω => (joined_law _ _).lintegral_comp (hG ω A))

theorem realR_eq : Ladder.realR a1 a2 (fun A f t => mean ν fun ω => g ω A (joined f) t) =
    (mean ν fun ω => mean (unif Mat) fun A => ∫⁻ e, g ω A (AdaptiveHints.Proof.Rounded.frac e) (abar A (AdaptiveHints.Proof.Rounded.rnd e)) ∂AdaptiveHints.Proof.Gd 0 (Base.Ring.blk a1 a2)).toReal := by
  rw [← swap_out a1 a2 ν (measurable_real hg)]
  unfold Ladder.realR Ladder.runR
  simp only [mean_pure', ← frac_joined, ← rnd_joined]
  rfl

theorem uniformR_eq : Ladder.uniformR a1 a2 (fun A f t => mean ν fun ω => g ω A (joined f) t) =
    (mean ν fun ω => mean (unif Mat) fun A =>
      ∫⁻ e, mean (unif (Vec 6 Fq)) (fun t => g ω A (AdaptiveHints.Proof.Rounded.frac e) t) ∂AdaptiveHints.Proof.Gd 0 (Base.Ring.blk a1 a2)).toReal := by
  rw [← swap_out a1 a2 ν (measurable_ideal hg)]
  unfold Ladder.uniformR Ladder.runR
  simp only [← frac_joined, mean_comm (unif (Vec 6 Fq)) ν]

end

theorem exp_small : Real.exp (1 / 2 ^ 31) * Real.exp (1 / 2 ^ 30) ≤ 1 + 1 / 2 ^ 29 := by
  rw [← Real.exp_add]
  have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2 ^ 31 + 1 / 2 ^ 30) (by positivity) (by norm_num)
  exact this.trans (by norm_num)

theorem numbers {N n : ℕ} (hN : N ≤ 157) {x : ℝ} (hx : 0 ≤ x) :
    (1 / 2 ^ 200 + 1 / 2 ^ 200 : ℝ) + ((n + 1) ^ 2 * (2 * N + 2) * (1 / 2 ^ 384 + 1 / 2 ^ 16000) +
      Real.exp (1 / 2 ^ 31) * ((n + 1) ^ 2 * (256 + 1) * (1 / 2 ^ 5000) + 1 / 2 ^ 1000 +
        Real.exp (1 / 2 ^ 30) * (1 / 2 ^ 293 + x))) ≤ bound N n x := by
  have h1 : Real.exp (1 / 2 ^ 31) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num)
  have hN' : (N : ℝ) ≤ 157 := by exact_mod_cast hN
  have p (a b : ℕ) (h : a ≤ b) : (1 / 2 ^ b : ℝ) ≤ 1 / 2 ^ a := Base.Good.pow_anti h
  have a1 := p 394 16000 (by norm_num)
  have a2 := p 394 5000 (by norm_num)
  have a3 := p 210 1000 (by norm_num)
  have a4 := p 210 293 (by norm_num)
  have e3 : (1 / 2 ^ 200 : ℝ) = 1024 * (1 / 2 ^ 210) := by norm_num
  have f0 : (0 : ℝ) ≤ 1 / 2 ^ 293 := by positivity
  have hf := mul_le_mul_of_nonneg_right (exp_small.trans (show (1 + 1 / 2 ^ 29 : ℝ) ≤ 2 by norm_num)) f0
  have e1 : (1 / 2 ^ 384 : ℝ) = 1024 * (1 / 2 ^ 394) := by
    rw [show 394 = 384 + 10 from rfl, pow_add]; field_simp; norm_num
  have e2 : (1 / 2 ^ 198 : ℝ) = 4 * (1 / 2 ^ 200) := by norm_num
  have b0 : (0 : ℝ) ≤ 1 / 2 ^ 16000 := by positivity
  have c0 : (0 : ℝ) ≤ 1 / 2 ^ 5000 := by positivity
  have d0 : (0 : ℝ) ≤ 1 / 2 ^ 1000 := by positivity
  rw [bound, div_eq_mul_one_div (_ * _), e1, e2, e3]
  have hx' := mul_le_mul_of_nonneg_right exp_small hx
  generalize (1 / 2 ^ 16000 : ℝ) = b at *
  generalize (1 / 2 ^ 5000 : ℝ) = c at *
  generalize (1 / 2 ^ 1000 : ℝ) = d at *
  generalize (1 / 2 ^ 394 : ℝ) = u at *
  clear e1 e2 e3 p
  generalize (1 / 2 ^ 293 : ℝ) = f at *
  generalize (1 / 2 ^ 210 : ℝ) = v at *
  have hm : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by positivity
  generalize ((n : ℝ) + 1) ^ 2 = m at *
  have e0 := (Real.exp_pos (1 / 2 ^ 31)).le
  have t1 : (2 * N + 2) * b ≤ 316 * u := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have t2 : Real.exp (1 / 2 ^ 31) * (257 * c) ≤ 514 * u := by nlinarith
  have t3 : Real.exp (1 / 2 ^ 31) * d ≤ 2 * v := by nlinarith
  have u0 : 0 ≤ u := c0.trans a2
  have v0 : 0 ≤ v := d0.trans a3
  nlinarith [mul_le_mul_of_nonneg_left t1 hm, mul_le_mul_of_nonneg_left t2 hm, mul_nonneg hm u0]

theorem slack_le {a r : ℝ} (h : Real.exp (-2 * Real.pi ^ 2 * a ^ 2 / 81) ≤ r) : Ladder.slack a ≤ 2 * r + 4 * r ^ 4 := by
  unfold Ladder.slack
  have := (Real.exp_pos (-2 * Real.pi ^ 2 * a ^ 2 / 81)).le
  dsimp only
  gcongr

theorem exp_neg_le {x y r : ℝ} (hx : y ≤ x) (hr : 1 ≤ r * Real.exp y) : Real.exp (-x) ≤ r := by
  have h := Real.exp_le_exp.2 hx
  have h0 := Real.exp_pos y
  have hr0 : 0 ≤ r := by by_contra c; nlinarith
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  nlinarith

theorem left_sq : 100 ≤ frugal.left₁ ^ 2 ∧ 36.25 ≤ frugal.left₂ ^ 2 := by
  unfold Params.left₁ Params.left₂ frugal
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  norm_num
theorem le_of_sq_le_sq₀' {a : ℝ} (h : 2 ^ 2 ≤ a ^ 2) (h0 : 0 ≤ a) : 2 ≤ a := by nlinarith

theorem two_le_left : 2 ≤ frugal.left₁ ∧ 2 ≤ frugal.left₂ :=
  ⟨le_of_sq_le_sq₀' (by linarith [left_sq.1]) (Real.sqrt_nonneg _), le_of_sq_le_sq₀' (by linarith [left_sq.2]) (Real.sqrt_nonneg _)⟩

theorem factor_le : Real.exp (1280 * Ladder.slack frugal.left₁ + 1536 * Ladder.slack frugal.left₂) ≤ 1.6 := by
  have hπ : 9.8695 ≤ Real.pi ^ 2 := by have := Real.pi_gt_d6; nlinarith
  have e1 := Real.exp_one_gt_d9
  have e8 : 2980 ≤ Real.exp 8 := by
    rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) e1.le 8)
  have e16 : 2980 ^ 2 ≤ Real.exp 16 := by
    rw [show (16 : ℝ) = (2 : ℕ) * 8 by norm_num, Real.exp_nat_mul]; gcongr
  have ef : 2.27 ≤ Real.exp 0.833 := le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (Real.sum_le_exp_of_nonneg (by norm_num) 4)
  have h1 : Ladder.slack frugal.left₁ ≤ 2 * 2e-7 + 4 * 2e-7 ^ 4 := slack_le <| by
    rw [show -2 * Real.pi ^ 2 * frugal.left₁ ^ 2 / 81 = -(2 * Real.pi ^ 2 * frugal.left₁ ^ 2 / 81) by ring]
    exact exp_neg_le (y := 16) (by nlinarith [left_sq.1]) (by nlinarith)
  have h2 : Ladder.slack frugal.left₂ ≤ 2 * 1.48e-4 + 4 * 1.48e-4 ^ 4 := slack_le <| by
    rw [show -2 * Real.pi ^ 2 * frugal.left₂ ^ 2 / 81 = -(2 * Real.pi ^ 2 * frugal.left₂ ^ 2 / 81) by ring]
    exact exp_neg_le (y := 8 + 0.833) (by nlinarith [left_sq.2]) (by rw [Real.exp_add]; nlinarith)
  refine (Real.exp_le_exp.2 (show _ ≤ 0.46 by norm_num at h1 h2 ⊢; linarith)).trans ?_
  refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 4) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

section
variable (ν : PMF Ω) {R : Ω → Mat → Rule N} (hR : ∀ ω A, (R ω A).Valid) (B : Ω → Mat → Adversary N) (n : ℕ)

/-- The distinguisher for fixed coins and matrix. -/
def single (ω : Ω) (A : Mat) (f : Base.Ring.Ix → ℝ) (t : Vec 6 Fq) : ℝ≥0∞ :=
  General.Cap.B1c (lifted A (R ω A) (B ω A) n) (hyp hS (hR ω A) A) cap (n + 1) (f, t)
theorem single_le_one (ω A f t) : single hS hR B n ω A f t ≤ 1 := B1_le_one (τ := ty N) _ _ _ _ _

theorem measurable_single (ω A t) : Measurable fun f => single hS hR B n ω A f t := by
  unfold single; exact measurable_B1_left (τ := ty N) _ _ _ _ t
theorem toMlwe_eq : toMlwe hS ν hR B n = fun A f t => mean ν fun ω => single hS hR B n ω A (joined f) t := rfl

theorem solved_ne_top : (mean ν fun ω => mean (unif Mat) fun A =>
    (toStmsis hS (hR ω A) A (B ω A) n).success A (R ω A).ball (n + 1)) ≠ ⊤ :=
  mean_ne_top _ fun _ => mean_le_one _ fun _ => success_le_one hS _ _ _ _ _ _

theorem uniform_le : Ladder.uniformR S.P.left₁ S.P.left₂ (toMlwe hS ν hR B n) ≤ solved hS ν hR B n := by
  rw [toMlwe_eq, uniformR_eq _ _ _ (measurable_single hS hR B n)]
  exact ENNReal.toReal_mono (solved_ne_top hS ν hR B n) <| mean_mono _ fun ω _ => mean_mono _ fun A _ =>
    (ideal_le (τ := ty N) _ _ _ _ _ _ _ (extract hS (hR ω A) A)).trans (succ_le hS (hR ω A) A _ _ _)

theorem forgery_le (hn : n < 2 ^ 207) {x : ℝ} (hx : Ladder.realR S.P.left₁ S.P.left₂ (toMlwe hS ν hR B n) ≤ x) :
    forgery S ν R B n ≤ bound N n x := by
  rw [toMlwe_eq, realR_eq _ _ _ (measurable_single hS hR B n)] at hx
  set r := fun ω A => ∫⁻ e, single hS hR B n ω A (AdaptiveHints.Proof.Rounded.frac e) (abar A (AdaptiveHints.Proof.Rounded.rnd e)) ∂AdaptiveHints.Proof.Gd 0 (Base.Ring.blk S.P.left₁ S.P.left₂) with hr
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg.trans hx
  have hx1 : (mean ν fun ω => mean (unif Mat) (r ω)) ≤ ENNReal.ofReal x :=
    (ENNReal.le_ofReal_iff_toReal_le (mean_ne_top _ fun _ => mean_le_one _ fun _ =>
      (lintegral_mono fun _ => single_le_one hS hR B n _ _ _ _).trans (by simp)) hx0).2 hx
  set c := ENNReal.ofReal (Real.exp (1 / 2 ^ 31))
  set d := ENNReal.ofReal (Real.exp (1 / 2 ^ 30))
  set e1 : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 * (2 * N + 2) * ((2 ^ 384)⁻¹ + 2⁻¹ ^ 16000)
  set e4 : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 * (256 + 1) * 2⁻¹ ^ 5000 + 2⁻¹ ^ 1000
  have each (ω A) : General.win0 (par hS (hR ω A) A) (lifted A (R ω A) (B ω A) n) (n + 1) ≤
      LowBits.oneIf (¬ Smooths hS A) + (e1 + (c * e4 + (c * d * 2⁻¹ ^ 293 + c * d * r ω A))) := by
    by_cases h : Smooths hS A
    · refine ((hops hS (hR ω A) h _ (c := cap) le_rfl _).trans ?_).trans le_add_self
      have hc : Fintype.card Base.Ring.Ix = 2816 := by simp
      have h6 : General.R6 (wid hS) (n + 1) * General.R7 (wid hS) ≤ d := by
        unfold General.R6 General.R7
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have := Base.Good.total_cost (n := n + 1) hn
        rw [← hc] at this
        exact this
      have h7 : ((n + 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 500 ≤ 2⁻¹ ^ 293 := by
        have : ((n + 1 : ℕ) : ℝ≥0∞) ≤ 2 ^ 207 := by exact_mod_cast hn
        refine (mul_le_mul' this le_rfl).trans_eq ?_
        rw [show 500 = 207 + 293 from rfl, pow_add, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp),
          one_pow, one_mul]
      rw [← mul_add (c * d), mul_assoc c d, ← mul_add c]
      refine add_le_add (le_of_eq ?_) (mul_le_mul' (hc ▸ General.DeferSmooth.cD_pow_le hn)
        (add_le_add (le_of_eq ?_) (mul_le_mul' h6 (add_le_add h7 le_rfl))))
      · unfold General.eps1
        exact congrArg₂ (fun a b : ℝ≥0∞ => ((n + 1 : ℕ) : ℝ≥0∞) ^ 2 * (2 * a + 2) * (b⁻¹ + 2⁻¹ ^ 16000))
          (congrArg Nat.cast (Fintype.card_fin N)) (by convert card_Seed)
      · rfl
    · rw [LowBits.oneIf, if_pos h]
      exact (General.Pr_le_one _ _).trans le_self_add
  have total : (mean ν fun ω => mean (unif Mat) fun A => mean (setup S A) fun E =>
      mean (play S A (R ω A) E (B ω A) n) fun y =>
        LowBits.oneIf (Wins A (R ω A) E y.log ((B ω A).out E.t (seen S E) y.log))) ≤
      (2⁻¹ ^ 200 + 2⁻¹ ^ 200) + (e1 + c * (e4 + d * (2⁻¹ ^ 293 + ENNReal.ofReal x))) := by
    refine (mean_mono _ fun ω _ => mean_mono _ fun A _ => (game_le hS (hR ω A) A _ n).trans (each ω A)).trans ?_
    clear_value e1 e4
    rw [mul_add c, ← mul_assoc c d, mul_add (c * d)]
    simp only [mean_add, mean_const, mean_mul]
    rw [← LowBits.outer_eq]
    exact add_le_add (bad_le hS) (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hx1))))
  unfold forgery
  rw [LowBits.apply_true]
  simp only [mean_bind', mean_pure']
  refine ((ENNReal.toReal_mono (by simp only [e1, e4, c, d]; finiteness) total).trans_eq ?_).trans
    (numbers (hS.2.2.2.1.trans (facts hS.1).nums.2.2.2.2.1) hx0)
  simp (disch := finiteness) only [e1, e4, c, d, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.toReal_ofReal hx0,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, inv_pow, one_div, Nat.cast_add, Nat.cast_one]

end

theorem unforgeable : Unforgeable := fun N _ S hS Ω ν R hR B n hn => by
  refine ⟨forgery_le hS ν hR B n hn ?_, fun ω A y => ask_le hS (hR ω A) A _ n y⟩
  have h1 := uniform_le hS ν hR B n
  have h2 : Ladder.realR S.P.left₁ S.P.left₂ (toMlwe hS ν hR B n) - Ladder.uniformR S.P.left₁ S.P.left₂
      (toMlwe hS ν hR B n) ≤ mlweR S.P.left₁ S.P.left₂ (toMlwe hS ν hR B n) := le_abs_self _
  linarith

theorem unforgeableStock : UnforgeableStock := fun N _ S hS Ω ν R hR B n ε hn hP hε => by
  refine forgery_le hS ν hR B n hn ?_
  have h1 := uniform_le hS ν hR B n
  have h0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
  have h2 := (Ladder.roundedSecret _ _ (toMlwe hS ν hR B n) ε (hP ▸ two_le_left.1) (hP ▸ two_le_left.2)
    (fun A f t => mean_le_one _ fun ω => single_le_one hS hR B n ω A _ t)
    (fun A t => measurable_mean _ fun ω => (measurable_single hS hR B n ω A t).comp measurable_joined) hε).2.2.1
  have h3 : 0 ≤ Ladder.uniformR S.P.left₁ S.P.left₂ (toMlwe hS ν hR B n) := ENNReal.toReal_nonneg
  exact h2.trans (mul_le_mul (hP ▸ factor_le) (by linarith) (by linarith) (by norm_num))

end Whiteout
end

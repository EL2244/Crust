import Ml87.Glaze.Centred.JointTest.Proof.NonceRound
import Ml87.Glaze.JointTest.Proof.NonceLaw
import Ml87.Glaze.Common.Tools.LatticeImage
-- A copy of `Glaze.Centred.JointTest.Proof.NoncePrice` at the constants of ML-DSA-87.
/-! # The price of the nonce: the convolution and the second draw -/
noncomputable section
namespace JointTest.Proof
open MeasureTheory ProbabilityTheory Real Finset Classical Matrix Common.Gauss
open Common hiding Vec
open Common.Lattice
open scoped ENNReal
variable {β : Type} {a : ℝ} {d m : ℕ}

theorem renyi_le_ratio (ha : 1 < a) (p : PMF β) {q q' : PMF β} {k : ℝ} (k0 : 0 < k) (h : RatioLe (.ofReal k) q q') :
    renyi a p q' ≤ .ofReal (k ^ (a - 1)) * renyi a p q := by
  rw [renyi, renyi, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have a1 : 0 < a - 1 := by linarith
  have e := ENNReal.rpow_le_rpow (h x) a1.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ a1.le, ENNReal.ofReal_rpow_of_pos k0] at e
  rw [← ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 (rpow_pos_of_pos k0 (a - 1))).ne' ENNReal.ofReal_ne_top, mul_div_assoc]
  exact mul_le_mul_right (ENNReal.div_le_div_left e _) _

theorem renyi_indep (ha : 1 < a) {ι : Type} [Fintype ι] (p q : ι → PMF β) : renyi a (indep p) (indep q) ≤ ∏ i, renyi a (p i) (q i) :=
  (renyi_map ha _ _ _).trans ((renyi_each ha _ _ _).trans_eq
    ((Fintype.equivFin ι).symm.prod_comp fun i => renyi a (p i) (q i)))

/-! ## The second draw -/

/-- The tangent to `t ^ a` at `t = μ`. -/
theorem tangent (ha : 1 < a) {μ : ℝ} (μ0 : 0 < μ) {p q : ℝ≥0∞} (hp : p ≠ ⊤) (hq : q ≠ ⊤) :
    .ofReal a * p ≤ .ofReal ((a - 1) * μ) * q + .ofReal (μ ^ (1 - a)) * (p ^ a * q ^ (1 - a)) := by
  by_cases p0 : p = 0
  · simp [p0]
  by_cases q0 : q = 0
  · rw [q0, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top (by simp [p0, hp]),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (rpow_pos_of_pos μ0 _)).ne', add_top]
    exact le_top
  lift p to NNReal using hp; lift q to NNReal using hq
  have p1 : (0 : ℝ) < p := by positivity [show p ≠ 0 by simpa using p0]
  have q1 : (0 : ℝ) < q := by positivity [show q ≠ 0 by simpa using q0]
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := q), ENNReal.ofReal_rpow_of_pos p1,
    ENNReal.ofReal_rpow_of_pos q1, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (mul_nonneg (by linarith) μ0.le),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by linarith) μ0.le) q1.le) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have n := mul_pos μ0 q1
  have b := mul_le_mul_of_nonneg_left (one_add_mul_self_le_rpow_one_add (s := p / (μ * q) - 1)
    (by linarith [div_pos p1 n]) ha.le) n.le
  have e : μ * q * (p / (μ * q)) ^ a = μ ^ (1 - a) * (p ^ a * q ^ (1 - a)) := by
    rw [div_rpow p1.le n.le, mul_left_comm, ← mul_rpow μ0.le q1.le, rpow_sub n, rpow_one]; ring
  rw [add_sub_cancel, e, mul_add, mul_left_comm, mul_sub, mul_div_cancel₀ _ n.ne'] at b
  linarith

theorem tangent_sum (ha : 1 < a) {μ : ℝ} (μ0 : 0 < μ) (p q : PMF β) (E : Set β) : .ofReal a * p.toOuterMeasure E ≤
    .ofReal ((a - 1) * μ) * q.toOuterMeasure E + .ofReal (μ ^ (1 - a)) * ∑' x, E.indicator (fun x => p x ^ a * q x ^ (1 - a)) x := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases c : x ∈ E
  · simp only [Set.indicator_of_mem c]; exact tangent ha μ0 (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  · simp [Set.indicator_of_notMem c]

theorem renyi_given {p q : PMF β} {test : β → Prop} {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1 / 1000)
    (h : renyi 16384 p q ≤ .ofReal (exp x)) (hq : 1 - 2.63 / 10 ^ 4 ≤ (q.toOuterMeasure {y | test y}).toReal) :
    renyi 16384 (given p test) (given q test) ≤ .ofReal (exp (x / (1 - 2⁻¹ ^ 8))) := by
  set G := {y | test y}
  set X := ∑' y, G.indicator (fun y => p y ^ (16384 : ℝ) * q y ^ (1 - 16384 : ℝ)) y
  set Y := ∑' y, Gᶜ.indicator (fun y => p y ^ (16384 : ℝ) * q y ^ (1 - 16384 : ℝ)) y
  have sum : X + Y ≤ .ofReal (exp x) := by
    rw [← ENNReal.tsum_add]
    exact (tsum_congr fun y => Set.indicator_self_add_compl_apply _ _ _).trans_le (renyi_eq_sum _ p q ▸ h)
  have fX := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans sum)
  have fY := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans sum)
  have real : ∀ μ : ℝ, 0 < μ → 16384 * (1 - (p.toOuterMeasure G).toReal) ≤
      16383 * μ * (1 - (q.toOuterMeasure G).toReal) + μ ^ (1 - 16384 : ℝ) * Y.toReal := fun μ μ0 => by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (event_ne_top _ _),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top fY⟩) (tangent_sum (a := 16384) (by norm_num) μ0 p q Gᶜ)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (event_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fY), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      toReal_event_compl, toReal_event_compl] at this
    linarith
  have s := ENNReal.toReal_le_of_le_ofReal (exp_pos x).le sum
  rw [ENNReal.toReal_add fX fY] at s
  set P := (p.toOuterMeasure G).toReal
  set Q := (q.toOuterMeasure G).toReal
  have Q1 : Q ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact event_le_one _ _)
  have r1 := real 1 one_pos
  have r2 := real _ (exp_pos (8 / 16383))
  rw [one_rpow] at r1
  have m1 : exp (8 / 16383) ≤ 1 + 8.01 / 16383 := by
    have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := 8 / 16383) (by norm_num [abs_of_pos]))).2
    norm_num at this ⊢; linarith
  have m2 : exp (8 / 16383) ^ (1 - 16384 : ℝ) ≤ 1 / 2900 := by
    rw [← exp_mul, show 8 / 16383 * (1 - 16384 : ℝ) = -((8 : ℕ) * 1) by norm_num, exp_neg, exp_nat_mul, one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 8))
  have ex : exp x ≤ 1.002 := by
    have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg x0]; linarith))).2
    nlinarith
  have X0 : 0 ≤ X.toReal := ENNReal.toReal_nonneg
  have Y0 : 0 ≤ Y.toReal := ENNReal.toReal_nonneg
  have low : 1 - 2⁻¹ ^ 8 ≤ 16384 * P - 16383 * Q := by
    have u1 := mul_le_mul m2 (show Y.toReal ≤ 1.002 by linarith) Y0 (by norm_num)
    have u2 := mul_le_mul_of_nonneg_right m1 (sub_nonneg.2 Q1)
    norm_num at u1 u2 r2 hq ⊢; nlinarith
  have Q0 : 0 < Q := by norm_num at hq; linarith
  have P0 : 0 < P := by norm_num at low; linarith
  have f := mul_le_mul_of_nonneg_left (one_add_mul_self_le_rpow_one_add (s := P / Q - 1) (by linarith [div_pos P0 Q0])
    (show (1 : ℝ) ≤ 16384 by norm_num)) Q0.le
  rw [add_sub_cancel, mul_add, mul_left_comm, mul_sub, mul_div_cancel₀ _ Q0.ne'] at f
  set F := Q * (P / Q) ^ (16384 : ℝ) with hF
  have F0 : 1 - 2⁻¹ ^ 8 ≤ F := by linarith
  have Fp : 0 < F := lt_of_lt_of_le (by norm_num) F0
  have eP : p.toOuterMeasure G = .ofReal P := (ENNReal.ofReal_toReal (event_ne_top _ _)).symm
  have eQ : q.toOuterMeasure G = .ofReal Q := (ENNReal.ofReal_toReal (event_ne_top _ _)).symm
  have val : renyi 16384 (given p test) (given q test) = X * .ofReal F⁻¹ := by
    rw [renyi_eq_sum, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun y => ?_
    rw [given_apply (eP ▸ (ENNReal.ofReal_pos.2 P0).ne'), given_apply (eQ ▸ (ENNReal.ofReal_pos.2 Q0).ne'), eP, eQ]
    by_cases c : test y
    · rw [if_pos c, if_pos c, Set.indicator_of_mem (show y ∈ G from c), ← ENNReal.ofReal_inv_of_pos P0, ← ENNReal.ofReal_inv_of_pos Q0,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top,
        mul_mul_mul_comm, ENNReal.ofReal_rpow_of_pos (inv_pos.2 P0), ENNReal.ofReal_rpow_of_pos (inv_pos.2 Q0),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [hF, div_rpow P0.le Q0.le, inv_rpow P0.le, inv_rpow Q0.le, rpow_sub Q0, rpow_one]
      have := (rpow_pos_of_pos P0 16384).ne'; have := (rpow_pos_of_pos Q0 16384).ne'
      field_simp
    · rw [if_neg c, if_neg c, Set.indicator_of_notMem (show y ∉ G from c), zero_mul, ENNReal.zero_rpow_of_pos (by norm_num),
        zero_mul, zero_mul]
  rw [val, ← ENNReal.ofReal_toReal fX, ← ENNReal.ofReal_mul X0]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 := add_one_le_exp x
  have b := one_add_mul_self_le_rpow_one_add (s := exp x - 1) (by linarith) (p := (1 - 2⁻¹ ^ 8)⁻¹) (by norm_num)
  rw [add_sub_cancel, ← exp_mul, ← div_eq_mul_inv] at b
  refine le_trans ?_ b
  rw [← div_eq_mul_inv, div_le_iff₀ Fp, add_mul, one_mul]
  have : exp x - 1 ≤ (1 - 2⁻¹ ^ 8)⁻¹ * (exp x - 1) * F := by
    rw [mul_right_comm]
    exact le_mul_of_one_le_left (by linarith) (by rw [← div_eq_inv_mul, one_le_div (by norm_num)]; exact F0)
  linarith

/-! ## The convolution -/

theorem form_add (A B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : form (A + B) x = form A x + form B x := by
  simp [form, add_mulVec, dotProduct_add]
theorem form_gram (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (x : Fin d → ℝ) : form (c • (Mᵀ * M)) x = c * ∑ i, (M *ᵥ x) i ^ 2 := by
  rw [form, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, smul_eq_mul]
  simp only [dotProduct, sq]

section Square
variable {s : Fin d → ℝ} {M N : Matrix (Fin d) (Fin d) ℝ} (hs : ∀ i, 1000 ≤ s i)
  (hN : N = M * diagonal (fun i => s i ^ 2) * Mᵀ + (256 : ℝ) • 1)
include hs hN

omit hs in
theorem noise_pos : N.PosDef := by
  have e : M * diagonal (fun i => s i ^ 2) * Mᵀ = (M * diagonal s) * (M * diagonal s)ᵀ := by
    rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal s), diagonal_mul_diagonal]
    simp only [sq]
  rw [hN, e, add_comm]
  exact posDef_add (PosDef.one.smul (by norm_num)) _

theorem square (x y : Fin d → ℝ) : form (diagP s) y + form (diagP fun _ => 16) (x - M *ᵥ y) =
    form N⁻¹ x + form (diagP s + (256 : ℝ)⁻¹ • (Mᵀ * M)) (y - (diagonal (fun i => s i ^ 2) * Mᵀ * N⁻¹) *ᵥ x) := by
  set D := diagonal fun i => s i ^ 2
  set S := diagP s + (256 : ℝ)⁻¹ • (Mᵀ * M) with hS
  have u : N * N⁻¹ = 1 := mul_nonsing_inv _ (noise_pos hN).det_pos.ne'.isUnit
  have HD : diagP s * D = 1 := by
    rw [diagP, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => one_div_mul_cancel (by nlinarith [hs i]))
  have MK : M * (D * Mᵀ * N⁻¹) = 1 - (256 : ℝ) • N⁻¹ := by
    rw [← u, ← Matrix.mul_assoc, ← Matrix.mul_assoc, eq_sub_of_add_eq hN.symm, sub_mul, smul_mul_assoc, one_mul]
  have SK : S * (D * Mᵀ * N⁻¹) = (256 : ℝ)⁻¹ • Mᵀ := by
    rw [hS, add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, HD, one_mul, smul_mul_assoc, Matrix.mul_assoc Mᵀ M, MK, Matrix.mul_sub,
      Matrix.mul_one, Matrix.mul_smul, smul_sub, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, add_sub_cancel]
  have sym : S.IsSymm := (diagP_symm s).add ((isSymm_transpose_mul_self M).smul _)
  set k := (D * Mᵀ * N⁻¹) *ᵥ x
  have Sk : S *ᵥ k = (256 : ℝ)⁻¹ • Mᵀ *ᵥ x := by rw [mulVec_mulVec, SK, smul_mulVec]
  have Mk : M *ᵥ k = x - (256 : ℝ) • N⁻¹ *ᵥ x := by rw [mulVec_mulVec, MK, sub_mulVec, one_mulVec, smul_mulVec]
  have T : ∀ v, v ⬝ᵥ Mᵀ *ᵥ x = x ⬝ᵥ M *ᵥ v := fun v => by rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have e : form S (y - k) = form S y - 2 * (y ⬝ᵥ S *ᵥ k) + k ⬝ᵥ S *ᵥ k := by
    simp only [form, mulVec_sub, sub_dotProduct, dotProduct_sub, dot_symm sym k y]; ring
  rw [e, Sk, dotProduct_smul, dotProduct_smul, T, T, Mk, hS, form_add, form_gram, form_const, dotProduct_sub x x, dotProduct_smul]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (M *ᵥ y) x, smul_eq_mul, form]
  rw [show (M *ᵥ y) ⬝ᵥ M *ᵥ y = ∑ i, (M *ᵥ y) i ^ 2 by simp only [dotProduct, sq]]
  ring

omit hN in
theorem good_inner (st : ∀ v : Fin d → ℝ, ∑ i, (M *ᵥ v) i ^ 2 ≤ 6.2 ^ 2 * ∑ i, v i ^ 2) :
    Good (diagP s + (256 : ℝ)⁻¹ • (Mᵀ * M)) fun _ => 2.5 := by
  refine ⟨⟨(diagP_symm s).add ((isSymm_transpose_mul_self M).smul _), fun x hx => ?_⟩, fun x => ?_, fun _ => by norm_num⟩
  · rw [form_add, form_gram]
    exact add_pos_of_pos_of_nonneg (form_diagP_pos (fun i => by linarith [hs i]) hx) (by positivity)
  · have a : ∑ i, x i ^ 2 / s i ^ 2 ≤ ∑ i, x i ^ 2 / 1000 ^ 2 := sum_le_sum fun i _ => by gcongr; exact hs i
    have b := st x
    have c : 0 ≤ ∑ i, x i ^ 2 := by positivity
    rw [form_add, form_gram, form_diagP, ← sum_div]
    rw [← sum_div] at a
    norm_num at a b ⊢; linarith

theorem convolution (st : ∀ v : Fin d → ℝ, ∑ i, (M *ᵥ v) i ^ 2 ≤ 6.2 ^ 2 * ∑ i, v i ^ 2) (u : Fin d → ℝ) (fin : lattice N⁻¹ u ≠ ⊤) :
    RatioLe (.ofReal (loss (fun _ : Fin d => 2.5) * loss fun _ : Fin d => 16))
      ((gaussVec s).bind fun n => indep fun i => gauss 16 ((u + M *ᵥ fun j => (n j : ℝ)) i)) (gaussMat N⁻¹ u) := by
  obtain ⟨lo, hi, -, -, -, band, h⟩ := lattice_band (good_inner hs st)
  have g16 := good_diagP (h := fun _ : Fin d => 16) fun _ => by norm_num
  obtain ⟨lo', hi', l0, h0, ht, band', h'⟩ := lattice_band g16
  have gs := good_diagP (h := s) fun i => by linarith [hs i]
  have lt : lo' ≠ ⊤ := ne_top_of_le_ne_top ht ((h' 0).1.trans (h' 0).2)
  set K := diagonal (fun i => s i ^ 2) * Mᵀ * N⁻¹
  let c (n : Fin d → ℤ) : Fin d → ℝ := u + M *ᵥ fun j => (n j : ℝ)
  refine (ratio_both_of_band (k := lattice N⁻¹ u * (lattice (diagP s) 0)⁻¹) (lo := lo * hi'⁻¹) (hi := hi * lo'⁻¹)
    (f := fun z => ∑' n, wt (diagP s + (256 : ℝ)⁻¹ • (Mᵀ * M)) (K *ᵥ fun i => z i - u i) n * (lattice (diagP fun _ => 16) (c n))⁻¹)
    (fun z => ?_) (fun z => ⟨?_, ?_⟩) ?_).2
  · rw [PMF.bind_apply, gaussMat_apply fin, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    have point : wt (diagP s) 0 n * wt (diagP fun _ => 16) (c n) z =
        wt N⁻¹ u z * wt (diagP s + (256 : ℝ)⁻¹ • (Mᵀ * M)) (K *ᵥ fun i => z i - u i) n := by
      have q := square hs hN (fun i => z i - u i) fun i => n i
      have e1 : (fun i => ((n i : ℤ) : ℝ) - (0 : Fin d → ℝ) i) = fun i => (n i : ℝ) := by funext i; simp
      have e2 : (fun i => (z i : ℝ) - c n i) = (fun i => (z i : ℝ) - u i) - M *ᵥ fun i => (n i : ℝ) := by
        funext i; simp only [c, Pi.sub_apply, Pi.add_apply]; ring
      simp only [wt]
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add, e1, e2]
      congr 2
      have e3 : (fun i => ((n i : ℤ) : ℝ) - (K *ᵥ fun i => z i - u i) i) = (fun i => (n i : ℝ)) - K *ᵥ fun i => z i - u i := rfl
      rw [e3]; linarith
    rw [← gaussMat_diagP (c := 0) gs.one (p := gaussVec s) fun z => indep_apply _ z,
      ← gaussMat_diagP (c := c n) g16.one (p := indep fun i => gauss 16 (c n i)) fun z => indep_apply _ z,
      gaussMat_apply (gs.finite 0), gaussMat_apply (g16.finite _), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_mul_mul_comm,
      point, ← mul_one (_ * _ * _), ← ENNReal.inv_mul_cancel (lattice_ne_zero N⁻¹ u) fin]
    ring
  · refine (mul_le_mul_left (h (K *ᵥ fun i => z i - u i)).1 _).trans ?_
    rw [lattice_eq, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun n => mul_le_mul_right (ENNReal.inv_le_inv.2 (h' _).2) _
  · refine le_trans ?_ (mul_le_mul_left (h (K *ᵥ fun i => z i - u i)).2 _)
    rw [lattice_eq, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun n => mul_le_mul_right (ENNReal.inv_le_inv.2 (h' _).1) _
  · have p : ENNReal.ofReal (loss fun _ : Fin d => 16) ≠ 0 := (ENNReal.ofReal_pos.2 (loss_pos g16.one)).ne'
    rw [ENNReal.ofReal_mul (loss_pos fun _ => by norm_num).le, mul_mul_mul_comm, band, ← band',
      ENNReal.mul_inv (.inl p) (.inl ENNReal.ofReal_ne_top), ← mul_assoc (ENNReal.ofReal _),
      ENNReal.mul_inv_cancel p ENNReal.ofReal_ne_top, one_mul]
end Square

theorem delta_small {w : ℝ} (hw : 2.5 ≤ w) : delta w ≤ 2⁻¹ ^ 150 := by
  refine (delta_antitone (by norm_num) hw).trans ((delta_le_rpow (k := (150 : ℕ)) (by norm_num) ?_ ?_).trans_eq (by
    rw [rpow_neg zero_le_two, rpow_natCast, inv_pow])) <;> push_cast <;> nlinarith [pi_gt_three, log_two_lt_d9]

theorem loss_le (hd : d ≤ 3840) {w : ℝ} (hw : 2.5 ≤ w) : loss (fun _ : Fin d => w) ≤ exp (2⁻¹ ^ 130) := by
  have a := delta_small hw; have b := delta_nonneg w
  have c : (2⁻¹ : ℝ) ^ 150 ≤ 1 / 4 := by norm_num
  have k : (1 + delta w) / (1 - delta w) ≤ exp (3 * 2⁻¹ ^ 150) :=
    le_trans (by rw [div_le_iff₀ (by linarith)]; nlinarith) (add_one_le_exp _)
  rw [loss, prod_const, card_univ, Fintype.card_fin]
  refine (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) k d).trans ?_
  rw [← exp_nat_mul]
  have : (d : ℝ) ≤ 3840 := by exact_mod_cast hd
  exact exp_le_exp.2 ((mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num))

/-! ## The share of kept images -/

theorem sum_normal_diagonal {σ : Fin d → ℝ} (h : ∀ i, 2.5 ≤ σ i) :
    ∑' y : Fin d → ℤ, ENNReal.ofReal (normal (diagonal fun i => σ i ^ 2) fun i => y i) ≤ .ofReal ((1 + 2⁻¹ ^ 150) ^ d) := by
  have p : ∀ i, 0 < σ i := fun i => by linarith [h i]
  have inv : (diagonal fun i => σ i ^ 2)⁻¹ = diagP σ := inv_eq_left_inv (by
    rw [diagP, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => one_div_mul_cancel (pow_pos (p i) 2).ne'))
  have sc : √((2 * π) ^ d * (diagonal fun i => σ i ^ 2).det) = ∏ i, σ i * √(2 * π) := by
    rw [sqrt_eq_iff_mul_self_eq (mul_nonneg (by positivity) (by rw [det_diagonal]; positivity))
      (prod_nonneg fun i _ => (mul_pos (p i) (by positivity)).le), ← prod_mul_distrib, det_diagonal, ← Fin.prod_const,
      ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [mul_mul_mul_comm, mul_self_sqrt (by positivity)]; ring
  rw [← mul_one (ENNReal.ofReal _), ← (each d fun i => gauss (σ i) 0).tsum_coe, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y => ?_
  have e : exp (-form (diagP σ) (fun i => y i) / 2) = ∏ i, rho (σ i) (y i - 0) := by
    simp only [form_diagP, rho, ← exp_sum, neg_div, sum_div, sum_neg_distrib, sub_zero]
    exact congrArg _ (congrArg _ (sum_congr rfl fun i _ => by ring))
  rw [normal, inv, sc, e, ← prod_div_distrib, each_apply, ← Fin.prod_const,
    ENNReal.ofReal_prod_of_nonneg fun i _ => (div_pos (rho_pos _ _) (mul_pos (p i) (by positivity))).le,
    ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity, ← prod_mul_distrib]
  refine prod_le_prod' fun i _ => ?_
  rw [gauss_apply (p i).ne', ← ENNReal.ofReal_mul (by positivity), ← mul_div_assoc]
  refine ENNReal.ofReal_le_ofReal ?_
  have t := (theta_mem (a := 2.5) (by norm_num) (h i) 0).2
  have r := mul_pos (p i) (show 0 < √(2 * π) by positivity)
  rw [div_le_div_iff₀ r (theta_pos (p i) 0), mul_comm _ (rho _ _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.trans (by nlinarith [delta_small (w := 2.5) le_rfl])) (rho_pos _ _).le

theorem good_share {W : Type} [Finite W] {I : Images d W} {P : Glaze.Party d m} {s M} (h : Shapes I P s M) (hn : (noise P).PosDef)
    (u : Fin d → ℝ) : lattice (noise P)⁻¹ u ≠ ⊤ ∧
      1 - 2.63 / 10 ^ 4 ≤ ((gaussMat (noise P)⁻¹ u).toOuterMeasure {y | I.image y ∈ I.good}).toReal := by
  haveI := Fintype.ofFinite W
  have h1 : (1 / 2 ^ 110 : ℝ) < 1 := by norm_num
  set S := noise P
  have c := scale_pos hn
  set k := ENNReal.ofReal √((2 * π) ^ d * S.det)
  have k0 : k ≠ 0 := by simpa [k] using c
  have w : ∀ y, wt S⁻¹ u y = .ofReal (normal S fun i => y i - u i) * k := fun y => by
    rw [← ENNReal.ofReal_mul (normal_nonneg _ _), normal, div_mul_cancel₀ _ c.ne']; rfl
  have l : lattice S⁻¹ u = sumOver I S univ u * k := by
    rw [lattice_eq, sumOver, ← ENNReal.tsum_mul_right]; simp only [w, mem_univ, if_true]
  have ne := h.smooth.2.1.mono (subset_univ I.good)
  obtain ⟨t0, t1⟩ := over_ne h.smooth h1 ne u
  have fin : lattice S⁻¹ u ≠ ⊤ := by rw [l]; exact ENNReal.mul_ne_top t1 ENNReal.ofReal_ne_top
  have e : (gaussMat S⁻¹ u).toOuterMeasure {y | I.image y ∈ I.good} = sumOver I S I.good u * (sumOver I S univ u)⁻¹ := by
    rw [PMF.toOuterMeasure_apply, sumOver, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun y => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, gaussMat_apply fin, w, l, ite_mul, zero_mul,
      ENNReal.mul_div_mul_right _ _ k0 ENNReal.ofReal_ne_top, div_eq_mul_inv]
  have all : ENNReal.ofReal ((1 - 1 / 2 ^ 110) * (I.share * #(univ : Finset W))) ≤ .ofReal ((1 + 2⁻¹ ^ 150) ^ d) := by
    have cov : S + wide P * (wide P)ᵀ = diagonal fun i => √(s i ^ 2 + 16 ^ 2) ^ 2 := by
      rw [noise_add, h.cov]; exact congrArg diagonal (funext fun i => (sq_sqrt (by positivity)).symm)
    refine le_trans ?_ (sum_normal_diagonal (σ := fun i => √(s i ^ 2 + 16 ^ 2)) fun i =>
      le_sqrt_of_sq_le (by nlinarith [sq_nonneg (s i)]))
    simp only [← cov, ← normal_mix hn, S]
    rw [← lintegral_tsum fun y : Fin d → ℤ => (measurable_density P fun i => (y i : ℝ)).aemeasurable]
    refine ((lintegral_const _).trans (by rw [measure_univ, mul_one])).ge.trans (lintegral_mono fun g => ?_)
    refine (over_mem h.smooth univ (wide P *ᵥ g.ofLp)).1.trans_eq ?_
    simp only [sumOver, mem_univ, if_true]; rfl
  have pw : (1 + 2⁻¹ ^ 150 : ℝ) ^ d ≤ 1 + 1 / 10 ^ 8 := by
    refine (pow_le_pow_right₀ (by norm_num) h.size).trans ((pow_le_pow_left₀ (by positivity)
      ((add_comm _ _).trans_le (add_one_le_exp _)) _).trans ?_)
    rw [← exp_nat_mul]
    have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := (3840 : ℕ) * 2⁻¹ ^ 150) (by norm_num [abs_of_pos]))).2
    refine (sub_le_iff_le_add'.1 (sub_le_iff_le_add'.1 this)).trans (by norm_num)
  have sz := size_pos h.smooth ne
  have a := ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 all).trans pw
  have sh := h.share
  have b : (2 : ℝ) ^ (-11.9 : ℝ) ≤ 2.62 / 10 ^ 4 := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num) (by
    rw [← rpow_natCast ((2 : ℝ) ^ (-11.9 : ℝ)), ← rpow_mul zero_le_two, show (-11.9 * (10 : ℕ) : ℝ) = -(119 : ℕ) by norm_num,
      rpow_neg zero_le_two, rpow_natCast]; norm_num)
  refine ⟨fin, (ENNReal.ofReal_le_iff_le_toReal (event_ne_top _ _)).1 ?_⟩
  rw [e]
  refine le_trans ?_ (mul_le_mul' (over_mem h.smooth I.good u).1 (inv_over_mem h.smooth h1 ne u).1)
  have η : (1 / 2 ^ 110 : ℝ) ≤ 1 / 10 ^ 8 := by norm_num
  have η0 : (0 : ℝ) ≤ 1 / 2 ^ 110 := by positivity
  generalize (1 / 2 ^ 110 : ℝ) = y at *
  rw [← ENNReal.ofReal_mul (mul_nonneg (by linarith) (by linarith)), ← div_eq_mul_inv]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity)]
  generalize I.share * #(univ : Finset W) = A at *
  generalize I.share * #I.good = B at *
  have A1 : A ≤ 1 + 3 / 10 ^ 8 := by nlinarith
  nlinarith

theorem noncePrice : NoncePrice := by
  intro d m W _ I P s M g b e base centre keep sh b0 b1 e1 hb hc
  have a1 : (1 : ℝ) < 16384 := by norm_num
  have hN : noise P = M * diagonal (fun i => s i ^ 2) * Mᵀ + (256 : ℝ) • 1 := by
    rw [sh.shape, noise, sh.cov, sub_add_eq_add_sub, ← diagonal_one, ← diagonal_smul, diagonal_add]
    congr 2; funext i; norm_num
  obtain ⟨fin, share⟩ := good_share sh (noise_pos hN) (P.lift *ᵥ (Glaze.Party.head g).ofLp)
  have d1 : (d : ℝ) ≤ 3840 := by exact_mod_cast sh.size
  have e0 := sq_nonneg e
  have t1 : (2⁻¹ : ℝ) ^ 80 ≤ 1 / 10 ^ 20 := by norm_num
  have t2 : (2⁻¹ : ℝ) ^ 92 ≤ 1 / 10 ^ 20 := by norm_num
  rw [← mul_div_assoc]
  refine renyi_given (by positivity) (by linarith) ?_ share
  have L := mul_le_mul (loss_le sh.size le_rfl) (loss_le sh.size (w := 16) (by norm_num)) (loss_pos fun _ => by norm_num).le (exp_pos _).le
  have L0 := mul_pos (loss_pos (w := fun _ : Fin d => 2.5) fun _ => by norm_num) (loss_pos (w := fun _ : Fin d => 16) fun _ => by norm_num)
  refine (renyi_le_ratio a1 _ L0 (convolution sh.wide hN sh.stretch _ fin)).trans ((mul_le_mul'
    (ENNReal.ofReal_le_ofReal (rpow_le_rpow L0.le L (by norm_num))) ((renyi_bind_le_mul a1 _ _
      (r := .ofReal (exp (3840 * 2⁻¹ ^ 91 + 16383 * (64 * e ^ 2)))) fun n hn => ?_).trans (mul_le_mul_left hb _))).trans ?_)
  · refine (renyi_indep a1 _ _).trans ((prod_le_prod' fun i _ => renyi_rounded ((hc n hn).1 i) _).trans ?_)
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← mul_sum]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 (add_le_add (mul_le_mul_of_nonneg_right d1 (by positivity)) ?_))
    linarith [(hc n hn).2]
  · rw [← exp_add, ← exp_mul, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    have : ((2⁻¹ : ℝ) ^ 130 + 2⁻¹ ^ 130) * (16384 - 1) + 3840 * 2⁻¹ ^ 91 ≤ 16383 * 2⁻¹ ^ 92 := by norm_num
    linarith

end JointTest.Proof

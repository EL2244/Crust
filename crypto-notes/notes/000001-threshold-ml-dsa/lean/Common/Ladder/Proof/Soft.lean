import Common.Ladder.Statement.Hint
import Common.Ladder.Proof.Klein
/-! # A discrete Gaussian vector as a spherical Gaussian around a centre on a fine grid -/
noncomputable section
namespace Common.Ladder
open Classical Finset Matrix Common.Lattice Common.Gauss
open scoped ENNReal
variable {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ} {a β : ℝ}

theorem form_smul (r : ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) : form (r • Q) x = r * form Q x := by
  simp [form, smul_mulVec]
theorem form_sub (Q Q' : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) : form (Q - Q') x = form Q x - form Q' x := by
  simp [form, sub_mulVec]
theorem form_add (Q Q' : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) : form (Q + Q') x = form Q x + form Q' x := by
  simp [form, add_mulVec]
theorem form_one (x : Fin m → ℝ) : form 1 x = x ⬝ᵥ x := by simp [form]
theorem form_scale (Q : Matrix (Fin m) (Fin m) ℝ) (r : ℝ) (x : Fin m → ℝ) : form Q (r • x) = r ^ 2 * form Q x := by
  simp [form, mulVec_smul]; ring
theorem form_diff {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm) (x y : Fin m → ℝ) :
    form Q (x - y) = form Q x - 2 * (x ⬝ᵥ Q *ᵥ y) + form Q y := by
  simp only [form, mulVec_sub, sub_dotProduct, dotProduct_sub, dot_symm hQ y x]; ring
theorem dot_self_nonneg (x : Fin m → ℝ) : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _
theorem dot_self_pos {x : Fin m → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  (dot_self_nonneg x).lt_of_ne fun h => hx (dotProduct_self_eq_zero.1 h.symm)
/-- `|P y|² ≤ β y ⬝ P y` for `0 ≤ P ≤ β`. -/
theorem sq_le_form (hP : PD P) (hβ : 0 < β) (hb : ∀ x, form P x ≤ β * (x ⬝ᵥ x)) (y : Fin m → ℝ) :
    P *ᵥ y ⬝ᵥ P *ᵥ y ≤ β * form P y := by
  have h := hP.nonneg (β • y - P *ᵥ y)
  rw [form_diff hP.symm, form_scale, smul_dotProduct, smul_eq_mul, dot_symm hP.symm y] at h
  have := hb (P *ᵥ y)
  nlinarith
/-- The gap `1/a² - P`. -/
def gapM (a : ℝ) (P : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ := (1 / a ^ 2) • 1 - P
theorem form_gap (x : Fin m → ℝ) : form (gapM a P) x = 1 / a ^ 2 * (x ⬝ᵥ x) - form P x := by
  rw [gapM, form_sub, form_smul, form_one]
structure Fits (P : Matrix (Fin m) (Fin m) ℝ) (a β : ℝ) : Prop where
  (pd : PD P) (pos : 0 < β) (below : ∀ x, form P x ≤ β * (x ⬝ᵥ x)) (a0 : 0 < a) (lt : β < 1 / a ^ 2)
namespace Fits
variable (h : Fits P a β)
include h
theorem gap_symm : (gapM a P).IsSymm := (isSymm_one.smul _).sub h.pd.symm
theorem gap_ge (x : Fin m → ℝ) : (1 / a ^ 2 - β) * (x ⬝ᵥ x) ≤ form (gapM a P) x := by
  rw [form_gap]; linarith [h.below x]
theorem gap_pd : PD (gapM a P) := ⟨h.gap_symm, fun x hx => (mul_pos (sub_pos.2 h.lt) (dot_self_pos hx)).trans_le (h.gap_ge x)⟩
theorem gap_inv (x : Fin m → ℝ) : gapM a P *ᵥ ((gapM a P)⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, mul_nonsing_inv _ h.gap_pd.isUnit_det, one_mulVec]
theorem inv_gap (x : Fin m → ℝ) : (gapM a P)⁻¹ *ᵥ (gapM a P *ᵥ x) = x := by
  rw [mulVec_mulVec, nonsing_inv_mul _ h.gap_pd.isUnit_det, one_mulVec]
theorem inv_symm : (gapM a P)⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, h.gap_symm.eq]
theorem form_inv (y : Fin m → ℝ) : form (gapM a P)⁻¹ (gapM a P *ᵥ y) = form (gapM a P) y := by
  rw [form, h.inv_gap, form, dotProduct_comm]
theorem form_inv_le (x : Fin m → ℝ) : form (gapM a P)⁻¹ x ≤ (1 / a ^ 2 - β)⁻¹ * (x ⬝ᵥ x) := by
  obtain ⟨y, rfl⟩ : ∃ y, x = gapM a P *ᵥ y := ⟨_, (h.gap_inv x).symm⟩
  have l := sub_pos.2 h.lt
  have g := h.gap_ge y
  have c := dot_self_nonneg (gapM a P *ᵥ y - (1 / a ^ 2 - β) • y)
  rw [h.form_inv, le_inv_mul_iff₀ l]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at c
  rw [dotProduct_comm (gapM a P *ᵥ y) y] at c
  change _ ≤ _ - _ * form (gapM a P) y - _ * (form (gapM a P) y - _) at c
  nlinarith
theorem inv_pd : PD (gapM a P)⁻¹ := ⟨h.inv_symm, fun x hx => by
  obtain ⟨y, rfl⟩ : ∃ y, x = gapM a P *ᵥ y := ⟨_, (h.gap_inv x).symm⟩
  rw [h.form_inv]; exact h.gap_pd.pos y fun e => hx (by rw [e, mulVec_zero])⟩
omit h in
theorem form_soft (x : Fin m → ℝ) : form (soft a P) x = 1 / a ^ 4 * form (gapM a P)⁻¹ x - 1 / a ^ 2 * (x ⬝ᵥ x) := by
  rw [soft, form_sub, form_smul, form_smul, form_one]; rfl
theorem soft_pd : PD (soft a P) := ⟨(h.inv_symm.smul _).sub (isSymm_one.smul _), fun x hx => by
  obtain ⟨y, rfl⟩ : ∃ y, x = gapM a P *ᵥ y := ⟨_, (h.gap_inv x).symm⟩
  have y0 : y ≠ 0 := fun e => hx (by rw [e, mulVec_zero])
  have p := h.pd.pos y y0
  have s := sq_le_form h.pd h.pos h.below y
  have e : gapM a P *ᵥ y ⬝ᵥ gapM a P *ᵥ y = (1 / a ^ 2) ^ 2 * (y ⬝ᵥ y) - 2 * (1 / a ^ 2) * form P y + P *ᵥ y ⬝ᵥ P *ᵥ y := by
    simp only [gapM, sub_mulVec, smul_mulVec, one_mulVec, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, form, dotProduct_comm (P *ᵥ y) y]
    ring
  have a0 := h.a0
  have d0 : 0 < 1 / a ^ 2 := by positivity
  rw [Fits.form_soft, h.form_inv, form_gap, e, show 1 / a ^ 4 = (1 / a ^ 2) ^ 2 by field_simp]
  have l := h.lt
  generalize 1 / a ^ 2 = d at *
  nlinarith [mul_pos d0 (mul_pos (sub_pos.2 l) p), mul_le_mul_of_nonneg_left s d0.le]⟩
/-- Completing the square. -/
theorem square (y w : Fin m → ℝ) : form (soft a P) w + 1 / a ^ 2 * ((y - w) ⬝ᵥ (y - w)) =
    form P y + 1 / a ^ 4 * form (gapM a P)⁻¹ (w - a ^ 2 • gapM a P *ᵥ y) := by
  have a0 := h.a0
  rw [Fits.form_soft, form_diff h.inv_symm, form_scale, h.form_inv, mulVec_smul, h.inv_gap, form_gap]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm w y]
  field_simp
  ring
/-- The covariance of `soft a P` is that of `P` less `a²`. -/
theorem soft_inv : (soft a P)⁻¹ = P⁻¹ - a ^ 2 • 1 := by
  have a0 := h.a0
  have e : P⁻¹ - a ^ 2 • 1 = a ^ 2 • (gapM a P * P⁻¹) := by
    rw [gapM, sub_mul, mul_nonsing_inv _ h.pd.isUnit_det, smul_mul, one_mul, smul_sub, smul_smul,
      mul_one_div_cancel (by positivity), one_smul]
  refine inv_eq_right_inv ?_
  rw [e, Matrix.mul_smul, ← Matrix.mul_assoc, ← smul_mul, soft, sub_mul, smul_mul (1 / a ^ 4), smul_mul (1 / a ^ 2), one_mul]
  change (a ^ 2 • ((1 / a ^ 4) • ((gapM a P)⁻¹ * gapM a P) - _)) * _ = _
  rw [nonsing_inv_mul _ h.gap_pd.isUnit_det, smul_sub, smul_smul, smul_smul, mul_one_div_cancel (by positivity), one_smul,
    show a ^ 2 * (1 / a ^ 4) = 1 / a ^ 2 by field_simp, gapM, sub_sub_cancel, mul_nonsing_inv _ h.pd.isUnit_det]
end Fits
theorem wt_grid (Q : Matrix (Fin m) (Fin m) ℝ) {M : ℝ} (hM : M ≠ 0) (c : Fin m → ℝ) (x : Fin m → ℤ) :
    wt ((1 / M ^ 2) • Q) (M • c) x = .ofReal (Real.exp (-form Q ((fun i => (x i : ℝ) / M) - c) / 2)) := by
  have : (fun i => (x i : ℝ) - (M • c) i) = M • ((fun i => (x i : ℝ) / M) - c) := by
    funext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp
  rw [wt, this, form_smul, form_scale]
  congr 3
  field_simp
theorem good_of_le {Q : Matrix (Fin m) (Fin m) ℝ} {M : ℝ} (hM : M ≠ 0) (hQ : PD Q) (hb : ∀ x, form Q x ≤ M ^ 2 / 9 * (x ⬝ᵥ x)) :
    Good ((1 / M ^ 2) • Q) fun _ => 3 := by
  refine ⟨⟨hQ.symm.smul _, fun x hx => ?_⟩, fun x => ?_, fun _ => by norm_num⟩
  · rw [form_smul]; exact mul_pos (by positivity) (hQ.pos x hx)
  · rw [form_smul, ← sum_div]
    refine (mul_le_mul_of_nonneg_left (hb x) (by positivity)).trans_eq ?_
    simp only [dotProduct, ← sq]
    field_simp
    ring
/-- **The split.** -/
theorem soft_split (h : Fits P a β) (ha : 3 ≤ a) {M : ℝ} (hM : M ≠ 0) (hg : 1 / a ^ 4 * (1 / a ^ 2 - β)⁻¹ ≤ M ^ 2 / 9)
    (c : Fin m → ℝ) (hL : lattice P c ≠ ⊤) :
    RatioLe (.ofReal (loss fun _ : Fin m => 3) ^ 3) (gaussMat P c)
      ((((fun x i => (x i : ℝ) / M) <$> kleinFin m ((1 / M ^ 2) • soft a P) (M • c) : PMF (Fin m → ℝ))).bind fun u =>
        each m fun i => gauss a (u i)) := by
  have a0 := h.a0
  have bS : ∀ x, form ((1 / a ^ 4) • (gapM a P)⁻¹) x ≤ M ^ 2 / 9 * (x ⬝ᵥ x) := fun x => by
    rw [form_smul]
    refine (mul_le_mul_of_nonneg_left (h.form_inv_le x) (by positivity)).trans ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hg (dot_self_nonneg x)
  have GS := good_of_le hM (Q := (1 / a ^ 4) • (gapM a P)⁻¹) ⟨h.inv_symm.smul _, fun x hx => by
    rw [form_smul]; exact mul_pos (by positivity) (h.inv_pd.pos x hx)⟩ bS
  have GK := good_of_le hM h.soft_pd fun x => by
    refine le_trans ?_ (bS x)
    rw [Fits.form_soft, form_smul]
    linarith [mul_nonneg (show 0 ≤ 1 / a ^ 2 by positivity) (dot_self_nonneg x)]
  obtain ⟨lS, hS, lS0, hS0, hSt, eS, bandS⟩ := lattice_band GS
  obtain ⟨lK, lK0, lKt, bandK⟩ := klein_band GK
  obtain ⟨lA, lA0, lAt, bandA⟩ := each_band m (by norm_num) ha
  set k := ENNReal.ofReal (loss fun _ : Fin m => (3 : ℝ))
  let mid (s : Fin m → ℤ) : Fin m → ℝ := M • (c + a ^ 2 • gapM a P *ᵥ ((fun i => (s i : ℝ)) - c))
  have PW : ∀ s x : Fin m → ℤ, wt ((1 / M ^ 2) • soft a P) (M • c) x * wt (diagP fun _ => a) (fun i => (x i : ℝ) / M) s =
      wt P c s * wt ((1 / M ^ 2) • (1 / a ^ 4) • (gapM a P)⁻¹) (mid s) x := fun s x => by
    have e := h.square ((fun i => (s i : ℝ)) - c) ((fun i => (x i : ℝ) / M) - c)
    rw [wt_grid _ hM, wt_grid _ hM, wt, wt, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add, form_smul, form_diagP, ← sum_div, ← sub_sub]
    rw [sub_sub_sub_cancel_right] at e
    simp only [dotProduct, Pi.sub_apply, ← sq] at e
    congr 2
    change _ = -form P ((fun i => (s i : ℝ)) - c) / 2 + _
    rw [div_eq_inv_mul (∑ _i, _), ← one_div]
    linarith
  refine ratio_of_band (w := fun s => wt P c s * hS) (L := lattice P c * hS) (lo := lK * lA) (fun s => ?_)
    (by rw [lattice_eq, ENNReal.tsum_mul_right]) (mul_ne_zero lK0 lA0) (ENNReal.mul_ne_top lKt lAt) fun s => ?_
  · rw [gaussMat_apply hL, ENNReal.mul_div_mul_right _ _ hS0 hSt]
  · have sum : ∑' x : Fin m → ℤ, wt ((1 / M ^ 2) • soft a P) (M • c) x * wt (diagP fun _ => a) (fun i => (x i : ℝ) / M) s =
        wt P c s * lattice ((1 / M ^ 2) • (1 / a ^ 4) • (gapM a P)⁻¹) (mid s) := by
      rw [lattice_eq, ← ENNReal.tsum_mul_left]; exact tsum_congr (PW s)
    rw [PMF.monad_map_eq_map, PMF.bind_map, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    constructor
    · refine le_trans (ENNReal.tsum_le_tsum fun x => ?_) (sum.trans_le (mul_le_mul_right (bandS _).2 _))
      exact le_of_eq_of_le (by simp only [Function.comp_apply]; ring) (mul_le_mul' (bandK _ x).1 (bandA _ s).1)
    · calc wt P c s * hS = k * (wt P c s * lS) := by rw [← eS]; ring
        _ ≤ k * _ := mul_le_mul_right ((mul_le_mul_right (bandS (mid s)).1 _).trans_eq sum.symm) _
        _ ≤ _ := by
          rw [← ENNReal.tsum_mul_left]
          refine ENNReal.tsum_le_tsum fun x => ?_
          exact (mul_le_mul_right (mul_le_mul' (bandK _ x).2 (bandA _ s).2) _).trans_eq (by simp only [Function.comp_apply]; ring)
end Common.Ladder

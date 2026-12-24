import Graupel.Keygen.Whole.Proof.Laws.Plan
import Graupel.Keygen.Whole.Proof.Laws.Widths
import Graupel.Keygen.Checks.Proof.Digits
import Common.Tools.GaussConv
/-! # Key generation: the hints on the masks of projections come first, and the masks split -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Lattice Common.Gauss Matrix
open Checks (Bits)
open scoped ENNReal

namespace Masks
variable {ι ρ δ β : Type} [Fintype ι] [Fintype ρ] [Fintype δ]

/-! ## Independent coordinates -/
theorem ratioLe_indep {p p' : ι → PMF β} {k : ι → ℝ≥0∞} (h : ∀ i, RatioLe (k i) (p i) (p' i)) :
    RatioLe (∏ i, k i) (indep p) (indep p') := fun x => by
  rw [indep_apply, indep_apply, ← prod_mul_distrib]
  exact prod_le_prod' fun i _ => h i _
theorem conv_indep [AddGroup β] (p p' : ι → PMF β) : conv (indep p) (indep p') = indep fun i => conv (p i) (p' i) := by
  rw [indep, indep, indep, ← conv_each]
  exact ext_mean fun g => by simp only [conv, mean_map, mean_bind', mean_pure']; rfl
theorem indep_sum (p : ρ ⊕ δ → PMF β) :
    indep p = (indep fun r => p (.inl r)).bind fun a => (indep fun d => p (.inr d)).map (Sum.elim a) := by
  ext x
  rw [indep_apply, Fintype.prod_sum_type, ← indep_apply (fun r => p (.inl r)), ← indep_apply (fun d => p (.inr d)),
    ← mean_ind_eq, ← mean_ind_eq (indep _), ← mean_ind_eq (PMF.bind ..), mean_bind, ← mean_mul_const]
  refine congrArg _ (funext fun a => ?_)
  rw [mean_map, ← mean_mul]
  refine congrArg _ (funext fun b => ?_)
  rw [← ind_and]
  exact ind_congr ⟨fun h => by rw [h.1, h.2]; exact Sum.elim_comp_inl_inr x, fun h => h ▸ ⟨rfl, rfl⟩⟩
/-- A Gaussian vector plus an integer vector is a Gaussian vector at that centre. -/
theorem indep_shift {s : ι → ℝ} (hs : ∀ i, s i ≠ 0) (t : ι → ℤ) :
    (indep fun i => gauss (s i) (t i)) = (gaussVec s).map (t + ·) := by
  ext x
  rw [PMF.map_apply, tsum_eq_single (x - t), if_pos (add_sub_cancel t x).symm, gaussVec, indep_apply, indep_apply]
  · exact prod_congr rfl fun i _ => (gauss_shift (hs i) _ _).symm
  · exact fun y hy => if_neg fun h => hy (by rw [h, add_sub_cancel_left])
/-- A Gaussian vector is nearly the sum of two narrower ones. -/
theorem gaussVec_split {a b c α : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h2 : c ^ 2 = a ^ 2 + b ^ 2) (hα : 1 ≤ α)
    (hw : α * c ≤ a * b) : RatioLe (.ofReal (loss fun _ : ι => α)) (gaussVec fun _ : ι => c)
      (conv (gaussVec fun _ => a) (gaussVec fun _ => b)) := by
  rw [gaussVec, gaussVec, gaussVec, conv_indep, loss,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (div_pos (one_add_delta_pos _) (one_sub_delta_pos hα)).le]
  exact ratioLe_indep fun _ => by simpa only [add_zero] using (conv_gauss ha hb hc h2 hα hw 0 0).2

/-! ## The precision given the hints -/
theorem form_precision {κ : Type} [Fintype κ] (σ : ι → ℝ) (τ : κ → ℝ) (B : Matrix κ ι ℝ) (x : ι → ℝ) :
    form (precision σ τ B) x = ∑ i, x i ^ 2 / σ i ^ 2 + ∑ k, (B *ᵥ x) k ^ 2 / τ k ^ 2 := by
  rw [← form_diagP, ← form_diagP, form_mulVec]
  exact form_sumP ..
/-- Rows that stretch by at most b under noise of width s, and rows of entries of size at most 1 under noise of width a. -/
theorem below {σ d : ι → ℝ} {s a b μ : ℝ} {B : Matrix (ρ ⊕ δ) ι ℝ}
    (stretch : ∀ x : ι → ℝ, ∑ r, (∑ i, B (.inl r) i * x i) ^ 2 ≤ b ^ 2 * ∑ i, x i ^ 2) (small : ∀ k i, B (.inr k) i ^ 2 ≤ 1)
    (hμ : b ^ 2 / s ^ 2 + Fintype.card δ * Fintype.card ι / a ^ 2 ≤ μ) (hd : ∀ i, 1 / σ i ^ 2 + μ ≤ 1 / d i ^ 2) :
    Lattice.Below (precision σ (Sum.elim (fun _ => s) fun _ => a) B) d := fun x => by
  have x0 : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have row (k : δ) : (B *ᵥ x) (.inr k) ^ 2 ≤ Fintype.card ι * ∑ i, x i ^ 2 := by
    refine (sum_mul_sq_le_sq_mul_sq univ (B (.inr k)) x).trans (mul_le_mul_of_nonneg_right ?_ x0)
    simpa using sum_le_card_nsmul univ _ 1 fun i _ => small k i
  have rows : ∑ k, (B *ᵥ x) (.inr k) ^ 2 ≤ Fintype.card δ * (Fintype.card ι * ∑ i, x i ^ 2) := by
    simpa using sum_le_card_nsmul univ _ _ fun k _ => row k
  have last : ∑ i, x i ^ 2 / σ i ^ 2 + μ * ∑ i, x i ^ 2 ≤ ∑ i, x i ^ 2 / d i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (hd i) (sq_nonneg (x i))
    rwa [mul_add, mul_one_div, mul_one_div, mul_comm _ μ] at this
  rw [form_precision, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ← sum_div]
  refine le_trans (add_le_add_right ?_ _) last
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hμ x0)
  rw [add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc]
  exact add_le_add (div_le_div_of_nonneg_right (stretch x) (sq_nonneg _)) (div_le_div_of_nonneg_right rows (sq_nonneg _))
/-- Fewer columns stretch no more. -/
theorem stretch_mono {bits : Bits} {m n : ℕ} {b : ℝ} (h : Stretch bits n b) (hm : m ≤ n) : Stretch bits m b := fun v => by
  have pad (f : ℕ → ℝ → ℝ) (hf : ∀ j, f j 0 = 0) :
      ∑ j : Fin m, f j (v j) = ∑ j : Fin n, f j (if h : j.val < m then v ⟨j, h⟩ else 0) :=
    Fintype.sum_of_injective (Fin.castLE hm) (Fin.castLE_injective hm) _ _
      (fun j hj => by rw [dif_neg fun h => hj ⟨⟨j, h⟩, rfl⟩, hf]) fun j => by simp
  rw [pad (fun _ y => y ^ 2) fun _ => by simp]
  refine le_of_eq_of_le (sum_congr rfl fun r _ => ?_) (h _)
  rw [pad (fun j y => entry bits r j * y) fun _ => mul_zero _]

/-! ## The step on any index types -/
theorem hintsFirst (hints : Hints) (splits : Splits) {σ d h w : ι → ℝ} {s a b c α : ℝ} {B : Matrix (ρ ⊕ δ) ι ℝ}
    (A : ρ → ι → ℤ) (V : δ → ι → ℤ) (hA : ∀ r i, B (.inl r) i = A r i) (hV : ∀ k i, B (.inr k) i = V k i)
    (hσ : ∀ i, 1 ≤ σ i) (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 0 < b) (hc : 0 < c) (h2 : c ^ 2 = a ^ 2 + b ^ 2) (hα : 1 ≤ α)
    (hw : α * c ≤ a * b) (hd : ∀ i, 1 ≤ d i) {τ : ρ ⊕ δ → ℝ} (hτ : τ = Sum.elim (fun _ => s) fun _ => a)
    (low : Lattice.Below (precision σ τ B) d)
    (room : ∀ i, 1 ≤ h i ∧ 1 ≤ w i ∧ 1 ≤ w i ∧ w i ^ 2 ≤ d i ^ 2 - h i ^ 2 ∧ w i ^ 2 * d i ^ 2 ≤ h i ^ 2 * (d i ^ 2 - h i ^ 2))
    (F : (ι → ℤ) → (ρ → ℤ) → (δ → ℤ) → PMF β) :
    RatioLe (.ofReal (loss fun _ : δ => α) * (.ofReal (loss σ * loss τ * loss d) * .ofReal (loss w * loss w)))
      (do let m ← gaussVec σ; let m₂ ← gaussVec fun _ : ρ => s; let n ← gaussVec fun _ : δ => c
          F m (fun r => ∑ i, A r i * m i + m₂ r) fun k => ∑ i, V k i * m i + n k)
      (do let y ← hinted σ τ B 0; let m' ← rest (precision σ τ B) h y.2
          let m ← gaussVec h; let n ← gaussVec fun _ : δ => b
          F (m + m') (fun r => y.1 (.inl r)) fun k => y.1 (.inr k) + n k) := by
  have τ1 (k) : 1 ≤ τ k := by subst hτ; cases k <;> assumption
  obtain ⟨pd, hint⟩ := hints ι (ρ ⊕ δ) σ d 0 τ 0 B hσ τ1 hd low
  let G (y : (ι → ℤ) × (ρ ⊕ δ → ℤ)) : PMF β :=
    (gaussVec fun _ : δ => b).bind fun n => F y.1 (fun r => y.2 (.inl r)) fun k => y.2 (.inr k) + n k
  have centre (z : ι → ℤ) : (indep fun k => gauss (τ k) ((B *ᵥ fun i => z i - (0 : ι → ℝ) i) k + (0 : ρ ⊕ δ → ℝ) k)) =
      (gaussVec τ).map (Sum.elim (fun r => ∑ i, A r i * z i) (fun k => ∑ i, V k i * z i) + ·) := by
    rw [← indep_shift fun k => (one_pos.trans_le (τ1 k)).ne']
    refine congrArg _ (funext fun k => congrArg _ ?_)
    cases k <;> simp [mulVec, dotProduct, hA, hV]
  have noise : gaussVec τ = (gaussVec fun _ : ρ => s).bind fun u => (gaussVec fun _ : δ => a).map (Sum.elim u) := by
    subst hτ; exact indep_sum _
  refine .trans (.bind_right _ fun m _ => .bind_right _ fun m₂ _ =>
    (gaussVec_split (one_pos.trans_le ha) hb hc h2 hα hw).bind_left _) ?_
  have second := hint.bind_left G
  simp only [centre, noise] at second
  refine .trans (fun x => le_of_eq_of_le (DFunLike.congr_fun (ext_mean fun g => ?_) x) (second x)) ?_
  · simp only [G, conv, gaussVec, mean_bind, mean_bind', mean_map, mean_pure', Pi.add_apply, Sum.elim_inl, Sum.elim_inr,
      add_assoc, Pi.zero_apply]
  · have third (y : (ρ ⊕ δ → ℤ) × (ι → ℝ)) :=
      (splits ι _ d h w w 0 y.2 ⟨pd, low, hd⟩ room).bind_left fun z => G (z, y.1)
    refine fun x => le_of_eq_of_le (DFunLike.congr_fun (ext_mean fun g => ?_) x)
      ((RatioLe.bind_right (hinted σ τ B 0) (fun y _ => third y) x).trans_eq
        (congrArg _ (DFunLike.congr_fun (ext_mean fun g => ?_) x)))
    · simp only [mean_bind, mean_bind', mean_pure']
    · simp only [G, conv, gaussVec, mean_bind, mean_bind', mean_pure', Pi.zero_apply]
      exact congrArg _ (funext fun y => mean_comm ..)

/-! ## The numbers -/
/-- Lower bounds on the widths of the masks given the hints. -/
def left (i : Fin 28672) : ℝ := let b := i.val / 512
  if b < 51 then 965.8 else if b < 54 then 60720 else if b = 54 then 180800 else 90670
theorem left_fits (i : Fin 28672) : 1 / maskWidth i ^ 2 + 5.228e-12 ≤ 1 / left i ^ 2 ∧ 10 ≤ left i ∧ 1 ≤ maskHard i ∧
    10 ^ 2 ≤ left i ^ 2 - maskHard i ^ 2 ∧ 10 ^ 2 * left i ^ 2 ≤ maskHard i ^ 2 * (left i ^ 2 - maskHard i ^ 2) := by
  rcases Widths.mask_cases i with ⟨c, w, h⟩ | ⟨c, c', w, h⟩ | ⟨c, w, h⟩ | ⟨c, w, h⟩
  · rw [w, h, Widths.rowMask_sq, left, if_pos c]; norm_num
  · rw [w, h, Widths.seedMask_sq, left, if_neg (by omega), if_pos c']; norm_num
  · rw [w, h, Widths.lowMask_sq, left, if_neg (by omega), if_neg (by omega), if_pos c]; norm_num
  · rw [w, h, Widths.highMask_sq, left, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
theorem below_left (P : Public) (hP : Narrow P.bits) : Lattice.Below (precision maskWidth maskNoise P.onMasks) left := by
  refine below (b := 208) (stretch_mono (m := 28672) hP.1 (by norm_num)) (fun k i => ?_) ?_ fun i => (left_fits i).1
  · have h : |P.digits k (.bare (.mask i))| ≤ 1 := Checks.digit_abs _ _
    exact (sq_le_one_iff_abs_le_one _).2 (show |(P.digits k (.bare (.mask i)) : ℝ)| ≤ 1 by exact_mod_cast h)
  · rw [Widths.card_digit, Fintype.card_fin, Widths.secondWidth_sq]; norm_num
theorem six_le {a b c d e f ε : ℝ} (a0 : 0 < a) (b0 : 0 < b) (c0 : 0 < c) (d0 : 0 < d) (e0 : 0 < e) (f0 : 0 < f)
    (ha : a ≤ Real.exp ε) (hb : b ≤ Real.exp ε) (hc : c ≤ Real.exp ε) (hd : d ≤ Real.exp ε) (he : e ≤ Real.exp ε)
    (hf : f ≤ Real.exp ε) :
    ENNReal.ofReal a * (.ofReal (b * c * d) * .ofReal (e * f)) ≤ .ofReal (Real.exp (6 * ε)) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul a0.le,
    show 6 * ε = ε + (ε + ε + ε + (ε + ε)) by ring]
  simp only [Real.exp_add]
  gcongr
end Masks
open Masks Widths

theorem onMasks (hints : Hints) (splits : Splits) : OnMasks := fun P hP => by
  have σ3 (i) : 3 ≤ maskWidth i := le_trans (by norm_num) (maskWidth_mem i).1
  have s3 : 3 ≤ secondWidth := le_trans (by norm_num) secondWidth_mem.1
  have τ3 (k) : 3 ≤ maskNoise k := by cases k; exacts [s3, show (3 : ℝ) ≤ 2 ^ 34 by norm_num]
  have d3 (i) : 3 ≤ left i := le_trans (by norm_num) (left_fits i).2.1
  have one {x : ℝ} (h : 3 ≤ x) : 1 ≤ x := le_trans (by norm_num) h
  have ten : (3 : ℝ) ≤ 10 := by norm_num
  have masks : Fintype.card (Fin 28672) ≤ 2 ^ 22 := by rw [Fintype.card_fin]; norm_num
  have main := hintsFirst hints splits (w := fun _ => 10) (a := 2 ^ 34) (b := √(wide ^ 2 - 2 ^ 68)) (c := wide) (α := 10)
    (fun r (i : Fin 28672) => entry P.bits r i) (fun k i => P.digits k (.bare (.mask i))) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun i => one (σ3 i)) (one s3) (by norm_num) (lt_of_lt_of_le (by norm_num) restWide_mem.1)
    (lt_of_lt_of_le (by norm_num) wide_mem.1) (by rw [restWide_sq]; norm_num) (one ten)
    (by linarith [wide_mem.2, restWide_mem.1]) (fun i => one (d3 i)) rfl (below_left P hP)
    (fun i => ⟨(left_fits i).2.2.1, one ten, one ten, (left_fits i).2.2.2⟩)
    fun m s t => errorsExact >>= fun e => pure (Masked.of P m s t e)
  refine RatioLe.mono main ((six_le (loss_pos fun _ => one ten) (loss_pos fun i => one (σ3 i)) (loss_pos fun k => one (τ3 k))
    (loss_pos fun i => one (d3 i)) (loss_pos fun _ => one ten) (loss_pos fun _ => one ten)
    (loss_three (fun _ => ten) (by rw [card_digit]; norm_num)) (loss_three σ3 masks)
    (loss_three τ3 (by rw [Fintype.card_sum, card_digit, Fintype.card_fin]; norm_num)) (loss_three d3 masks)
    (loss_three (fun _ => ten) masks) (loss_three (fun _ => ten) masks)).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
  rw [show (-200 : ℝ) = 31 + -231 by norm_num, Real.rpow_add two_pos]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
end Graupel.Keygen.Whole

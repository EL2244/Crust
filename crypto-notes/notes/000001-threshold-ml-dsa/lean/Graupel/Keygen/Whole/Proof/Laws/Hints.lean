import Graupel.Keygen.Whole.Proof.Laws.Plan
/-! # Key generation: a hint may be drawn first, on a stand-in

The joint weight of a value and its hint is a Gaussian weight of the value, at a centre that the hint fixes, times a factor
in the hint alone. The three normalising sums barely depend on their centres. -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Lattice Matrix
open scoped ENNReal
namespace Hint
variable {ι κ : Type} [Fintype ι] [Fintype κ] {σ : ι → ℝ} {τ : κ → ℝ} {B : Matrix κ ι ℝ}

theorem form_precision (u : ι → ℝ) : form (precision σ τ B) u = form (diagP σ) u + form (diagP τ) (B *ᵥ u) := by
  rw [form_mulVec]; exact form_sumP σ _ u
theorem pd (hσ : ∀ i, 1 ≤ σ i) : PD (precision σ τ B) :=
  ⟨(diagP_symm σ).add (postP_symm τ B), fun u hu => by
    rw [form_precision]
    exact add_pos_of_pos_of_nonneg (form_diagP_pos (fun i => (one_pos.trans_le (hσ i)).ne') hu) (form_diagP_nonneg ..)⟩
theorem form_sub {P : Matrix ι ι ℝ} (hP : P.IsSymm) (x y : ι → ℝ) :
    form P (x - y) = form P x - 2 * (x ⬝ᵥ P *ᵥ y) + form P y := by
  unfold form
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, dot_symm hP y x]
  ring

variable (σ τ B) in
/-- The centre of the value, given that its hint lies at v from the known part of the hint's centre. -/
def centre (v : κ → ℝ) : ι → ℝ := (precision σ τ B)⁻¹ *ᵥ (Bᵀ * diagP τ) *ᵥ v

theorem square (hQ : PD (precision σ τ B)) (u : ι → ℝ) (v : κ → ℝ) :
    form (diagP σ) u + form (diagP τ) (v - B *ᵥ u) = form (precision σ τ B) (u - centre σ τ B v) +
      (form (diagP τ) v - form (precision σ τ B) (centre σ τ B v)) := by
  have back : precision σ τ B *ᵥ centre σ τ B v = (Bᵀ * diagP τ) *ᵥ v := by
    rw [centre, mulVec_mulVec, mul_nonsing_inv _ hQ.isUnit_det, one_mulVec]
  have cross : v ⬝ᵥ diagP τ *ᵥ B *ᵥ u = u ⬝ᵥ (Bᵀ * diagP τ) *ᵥ v := by
    rw [dot_symm (diagP_symm τ), ← mulVec_mulVec, dotProduct_mulVec u Bᵀ, vecMul_transpose]
  rw [form_sub (diagP_symm τ), form_sub hQ.symm, back, cross, form_precision u]
  ring

theorem weights (hQ : PD (precision σ τ B)) (g : κ → ℝ) (y : κ → ℤ) : ∃ W : ℝ≥0∞, ∀ (μ : ι → ℝ) (z : ι → ℤ),
    wt (diagP σ) μ z * wt (diagP τ) (fun k => (B *ᵥ fun i => z i - μ i) k + g k) y =
      W * wt (precision σ τ B) (μ + centre σ τ B fun k => y k - g k) z := by
  refine ⟨.ofReal (Real.exp (-(form (diagP τ) (fun k => y k - g k) -
    form (precision σ τ B) (centre σ τ B fun k => y k - g k)) / 2)), fun μ z => ?_⟩
  have s := square hQ (fun i => z i - μ i) fun k => y k - g k
  have e1 : (fun k => (y k : ℝ) - ((B *ᵥ fun i => z i - μ i) k + g k)) = (fun k => (y k : ℝ) - g k) - B *ᵥ fun i => z i - μ i := by
    funext k; simp only [Pi.sub_apply]; ring
  have e2 : (fun i => (z i : ℝ) - (μ + centre σ τ B fun k => y k - g k) i) =
      (fun i => (z i : ℝ) - μ i) - centre σ τ B fun k => y k - g k := by
    funext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  simp only [wt]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add,
    e1, e2]
  congr 2
  linarith

theorem mass (hσ : ∀ i, 1 ≤ σ i) (c : ι → ℝ) (z : ι → ℤ) :
    indep (fun i => gauss (σ i) (c i)) z = wt (diagP σ) c z * (lattice (diagP σ) c)⁻¹ := by
  rw [← gaussMat_diagP hσ (indep_apply _), gaussMat_apply ((good_diagP hσ).finite c), div_eq_mul_inv]

theorem near {P : Matrix ι ι ℝ} {d : ι → ℝ} (hG : Good P d) (c c' : ι → ℝ) :
    (lattice P c)⁻¹ ≤ .ofReal (loss d) * (lattice P c')⁻¹ := by
  obtain ⟨lo, hi, -, -, -, band, h⟩ := lattice_band hG
  have le : lattice P c' ≤ .ofReal (loss d) * lattice P c := (h c').2.trans (band ▸ mul_le_mul_right (h c).1 _)
  calc (lattice P c)⁻¹ = (lattice P c)⁻¹ * (lattice P c' * (lattice P c')⁻¹) := by
        rw [ENNReal.mul_inv_cancel (lattice_ne_zero P c') (hG.finite c'), mul_one]
    _ ≤ (lattice P c)⁻¹ * (.ofReal (loss d) * lattice P c * (lattice P c')⁻¹) := by gcongr
    _ = lattice P c * (lattice P c)⁻¹ * (.ofReal (loss d) * (lattice P c')⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel (lattice_ne_zero P c) (hG.finite c), one_mul]

/-- Two ways to draw a pair, each part first. -/
theorem pair {α β : Type} {p : PMF α} {q : α → PMF β} {p' : PMF β} {q' : β → PMF α} {k : ℝ≥0∞}
    (h : ∀ a b, p a * q a b ≤ k * (p' b * q' b a)) : RatioLe k (p >>= fun a => q a >>= fun b => pure (a, b))
      (p' >>= fun b => q' b >>= fun a => pure (a, b)) := ratioLe_of_means fun φ _ => by
  simp only [mean_bind', mean_pure']
  simp only [mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun b => ENNReal.tsum_le_tsum fun a => ?_
  rw [← mul_assoc, ← mul_assoc (p' b), ← mul_assoc k]
  exact mul_le_mul_left (h a b) _
end Hint

open Hint in
theorem hints : Hints := by
  intro ι κ _ _ σ d μ τ g B hσ hτ hd hB
  have hQ := pd (τ := τ) (B := B) hσ
  have G : Good (precision σ τ B) d := ⟨hQ, hB, hd⟩
  refine ⟨hQ, ?_⟩
  let H : PMF (κ → ℤ) := (gaussVec σ).bind fun x => indep fun k => gauss (τ k) ((B *ᵥ fun i => (x i : ℝ)) k + g k)
  have first : hinted σ τ B g = H >>= fun y => pure (y, centre σ τ B fun k => y k - g k) := (PMF.bind_bind ..).symm
  simp only [first, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine pair fun z y => ?_
  obtain ⟨W, hW⟩ := weights hQ g y
  set c := centre σ τ B fun k => y k - g k
  set a := (lattice (diagP σ) μ)⁻¹ with ha
  set b := (lattice (diagP τ) fun k => (B *ᵥ fun i => z i - μ i) k + g k)⁻¹ with hb
  have hint : W * lattice (precision σ τ B) (0 + c) * a * b ≤ .ofReal (loss σ) * .ofReal (loss τ) * H y := by
    rw [lattice_eq, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, PMF.bind_apply,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    have e := hW 0 x
    simp only [Pi.zero_apply, sub_zero] at e
    have m : gaussVec σ x = _ := mass hσ 0 x
    rw [← e, m, mass hτ]
    calc _ ≤ _ * (.ofReal (loss σ) * (lattice (diagP σ) 0)⁻¹) * (.ofReal (loss τ) *
          (lattice (diagP τ) fun k => (B *ᵥ fun i => (x i : ℝ)) k + g k)⁻¹) :=
          mul_le_mul' (mul_le_mul_right (near (good_diagP hσ) ..) _) (near (good_diagP hτ) ..)
      _ = _ := by ring
  have one : 1 ≤ lattice (precision σ τ B) (0 + c) * (.ofReal (loss d) * (lattice (precision σ τ B) (μ + c))⁻¹) :=
    (ENNReal.mul_inv_cancel (lattice_ne_zero _ _) (G.finite _)).ge.trans (mul_le_mul_right (near G ..) _)
  rw [mass hσ, mass hτ, gaussMat_apply (G.finite _), div_eq_mul_inv, mul_mul_mul_comm, hW,
    ENNReal.ofReal_mul (mul_pos (loss_pos hσ) (loss_pos hτ)).le, ENNReal.ofReal_mul (loss_pos hσ).le, ← ha, ← hb]
  calc _ ≤ W * wt (precision σ τ B) (μ + c) z * (a * b) *
        (lattice (precision σ τ B) (0 + c) * (.ofReal (loss d) * (lattice (precision σ τ B) (μ + c))⁻¹)) :=
        le_mul_of_one_le_right' one
    _ = W * lattice (precision σ τ B) (0 + c) * a * b *
        (.ofReal (loss d) * (wt (precision σ τ B) (μ + c) z * (lattice (precision σ τ B) (μ + c))⁻¹)) := by ring
    _ ≤ _ := (mul_le_mul_left hint _).trans_eq (by ring)
end Graupel.Keygen.Whole

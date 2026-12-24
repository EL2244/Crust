import LatticeFold.ShortBound
/-! LWE for [A | I] from LWE for A in normal form. -/
open Finset Matrix
noncomputable section
namespace LatticeFold
open Classical
variable {p : ℕ} [NeZero p] {K ν μ : Type} [Fintype K] [Fintype ν] [Fintype μ] {σ : ℝ}

theorem mean_flat {α : Type} [Fintype α] (f : α → ℝ) : mean (flat α) f = unif f := by
  simp only [mean, flat, unif, ← mul_sum, div_eq_inv_mul]
theorem flat_one (α : Type) [Fintype α] [Nonempty α] : ∑ a, flat α a = 1 := by simp [flat]
theorem flat_nn {α : Type} [Fintype α] (a : α) : 0 ≤ flat α a := by unfold flat; positivity
theorem unif_shift {α : Type} [Fintype α] [AddCommGroup α] (f : α → ℝ) (a : α) : unif (fun x => f (x + a)) = unif f := by
  exact congrArg (· / _) (Equiv.sum_comp (Equiv.addRight a) f)
theorem chiMod_neg (r : ZMod p) : chiMod σ (-r) = chiMod σ r := by
  rw [chiMod, ← (Equiv.neg ℤ).tsum_eq]; simp [chiMod, chi]
theorem mean_neg (f : (ν → ZMod p) → ℝ) : mean (prodw (chiMod σ)) (fun t => f (-t)) = mean (prodw (chiMod σ)) f := by
  rw [mean, mean, ← Equiv.sum_comp (Equiv.neg _)]; simp [prodw, chiMod_neg]
theorem mean_split {_ : DecidableEq (μ ⊕ ν)} {α : Type} [Fintype α] (w : α → ℝ) (f : (μ ⊕ ν → α) → ℝ) :
    mean (prodw w) f = mean (prodw w) fun b => mean (prodw w) fun a => f (Sum.elim a b) := by
  rw [mean_comm, mean, ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow μ ν α).symm, Fintype.sum_prod_type]
  simp only [mean, mul_sum, prodw, Fintype.prod_sum_type, mul_assoc]; rfl
theorem unif_split {_ : DecidableEq (μ ⊕ ν)} {α : Type} [Fintype α] (f : (μ ⊕ ν → α) → ℝ) :
    unif f = unif fun b => unif fun a => f (Sum.elim a b) := by
  have e : ∀ ι : Type, ∀ [Fintype ι] [DecidableEq ι], prodw (ι := ι) (flat α) = flat (ι → α) := fun ι _ _ => by ext; simp [prodw, flat]
  simp only [← mean_flat]; rw [← e (μ ⊕ ν), ← e μ, ← e ν]; exact mean_split _ f

theorem normal_core (wK : K → ℝ) (A : K → Matrix ν μ (ZMod p)) (D : K → (μ ⊕ ν → ZMod p) → ℝ) :
    lweReal wK (fun κ => fromCols (A κ) 1) (flat _) σ D = lweReal wK A (prodw (chiMod σ)) σ (widen A D) ∧
      lweUnif wK D = lweUnif wK (widen A D) := by
  constructor <;> refine congrArg (mean wK) (funext fun κ => ?_)
  · rw [← mean_neg]
    refine (congrArg (mean _) (funext fun s => mean_split _ _)).trans ?_
    rw [mean_comm]; refine congrArg (mean _) (funext fun t => ?_)
    rw [mean_comm]; refine congrArg (mean _) (funext fun ε => ?_)
    rw [mean_flat, widen]; refine Eq.trans ?_ (unif_shift _ t); refine congrArg unif (funext fun s => congrArg (D κ) ?_)
    ext (i | i) <;> simp [transpose_fromCols, mulVec_add, mulVec_neg]
  · refine (unif_split _).trans ?_
    rw [show unif (widen A D κ) = _ by unfold widen; simp only [← mean_flat]; exact mean_comm _ _ _]
    simp only [mean_flat]; refine congrArg unif (funext fun u => ?_)
    rw [← unif_shift _ ((A κ)ᵀ *ᵥ u)]; simp only [add_comm]

/-- With B = I and a uniform secret, a sample is uniform. -/
theorem lweAdv_one (hσ : 0 < σ) (wK : K → ℝ) (D : K → (ν → ZMod p) → ℝ) : 
    lweAdv wK (fun _ => (1 : Matrix ν ν _)) (flat _) σ D = 0 := by
  rw [lweAdv, abs_eq_zero, sub_eq_zero]; refine congrArg (mean wK) (funext fun κ => ?_)
  rw [mean_comm]
  simp only [mean_flat, transpose_one, one_mulVec, unif_shift]
  exact mean_const (prodw_one (chiMod_one hσ)) _
end LatticeFold

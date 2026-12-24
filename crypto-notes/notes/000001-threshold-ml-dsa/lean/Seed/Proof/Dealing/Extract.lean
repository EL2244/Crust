import Seed.Proof.Dealing.Bind
/-! # Extraction: the Vandermonde sums of the honest dealers' values are uniform

The outputs are a fixed vector (the corrupt dealers' part) plus a linear map of the honest values, and that map is onto,
since any #D - f honest nodes give an invertible Vandermonde matrix. An onto linear map takes each value equally often. -/
noncomputable section
namespace Seed.Dealing
open Classical Finset Polynomial
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
set_option linter.unusedSectionVars false

/-- The honest part of the outputs, as a linear map of all values. -/
def honestSum (D cor : Finset F) (m : ℕ) : (D → F) →ₗ[F] (Fin m → F) where
  toFun y i := ∑ j : D, if (j : F) ∈ cor then 0 else (j : F) ^ i.val * y j
  map_add' y y' := by
    ext i
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split_ifs <;> ring
  map_smul' a y := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun j _ => by split_ifs <;> ring

theorem honestSum_surjective {D cor : Finset F} {m : ℕ} (hm : m ≤ #(D \ cor)) :
    Function.Surjective (honestSum D cor m) := by
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hm
  let e : Fin m ≃ T := (Finset.equivFinOfCardEq hTc).symm
  let v : Fin m → F := fun l => (e l : F)
  have hv : Function.Injective v := fun a b h => e.injective (Subtype.ext h)
  let M : Matrix (Fin m) (Fin m) F := (Matrix.vandermonde v).transpose
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact (Matrix.det_vandermonde_ne_zero_iff).2 hv
  intro w
  let x : Fin m → F := M⁻¹.mulVec w
  have hx : M.mulVec x = w := by
    simp only [x, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
  have hTD : ∀ t ∈ T, t ∈ D \ cor := fun t ht => hT ht
  let y : D → F := fun j => if h : (j : F) ∈ T then x (e.symm ⟨j, h⟩) else 0
  refine ⟨y, funext fun i => ?_⟩
  rw [← hx]
  simp only [honestSum, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, M, Matrix.transpose_apply,
    Matrix.vandermonde_apply, y]
  rw [← Finset.sum_subset (s₁ := univ.filter fun j : D => (j : F) ∈ T) (filter_subset _ _) (fun j _ hj => by
    have : (j : F) ∉ T := fun h => hj (mem_filter.2 ⟨mem_univ _, h⟩)
    simp [this])]
  refine Finset.sum_bij' (fun j hj => e.symm ⟨j, (mem_filter.1 hj).2⟩)
    (fun l _ => ⟨(e l : F), (mem_sdiff.1 (hTD _ (e l).2)).1⟩) (fun _ _ => mem_univ _)
    (fun l _ => mem_filter.2 ⟨mem_univ _, (e l).2⟩) (fun j _ => by simp) (fun l _ => by simp) fun j hj => ?_
  have hj := (mem_filter.1 hj).2
  have hjc : (j : F) ∉ cor := (mem_sdiff.1 (hTD _ hj)).2
  simp only [hjc, if_false, dif_pos hj, v]
  simp

theorem extraction : Extraction (F := F) := by
  intro f D cor yc hcor hcard E
  let L := honestSum D cor (#D - f)
  let c : Fin (#D - f) → F := fun i => ∑ j : D, if (j : F) ∈ cor then (j : F) ^ i.val * yc j else 0
  have hout : ∀ y : D → F, (fun i : Fin (#D - f) => ∑ j : D, (j : F) ^ i.val * (if (j : F) ∈ cor then yc j else y j)) =
      c + L y := fun y => by
    funext i
    simp only [Pi.add_apply, c, L, honestSum, LinearMap.coe_mk, AddHom.coe_mk, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split_ifs <;> ring
  have hm : #D - f ≤ #(D \ cor) := by rw [card_sdiff_of_subset hcor]; omega
  have hL := honestSum_surjective (F := F) hm
  have hE : (fun y : D → F => E fun i : Fin (#D - f) => ∑ j : D, (j : F) ^ i.val * (if (j : F) ∈ cor then yc j else y j)) =
      fun y => E (c + L y) := funext fun y => by rw [hout]
  rw [hE]
  have fib : ∀ w : Fin (#D - f) → F, share (fun y : D → F => c + L y = w) = 1 / Fintype.card (Fin (#D - f) → F) := fun w => by
    have := share_fibre L.toAddMonoidHom hL (w - c)
    convert this using 3
    simp only [LinearMap.toAddMonoidHom_coe]
    constructor <;> intro h <;> [rw [← h]; rw [h]] <;> abel
  have hcardpos : (0 : ℝ) < Fintype.card (D → F) := by exact_mod_cast Fintype.card_pos
  have hcardpos' : (0 : ℝ) < Fintype.card (Fin (#D - f) → F) := by exact_mod_cast Fintype.card_pos
  have fib' : ∀ w : Fin (#D - f) → F, (#{y : D → F | c + L y = w} : ℝ) =
      Fintype.card (D → F) / Fintype.card (Fin (#D - f) → F) := fun w => by
    have := fib w
    unfold share at this
    rw [div_eq_div_iff hcardpos.ne' hcardpos'.ne', one_mul] at this
    rw [eq_div_iff hcardpos'.ne', ← this]
    congr!
  unfold share
  rw [card_eq_sum_card_fiberwise (f := fun y : D → F => c + L y) (t := univ.filter E) (fun y hy =>
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2⟩)]
  push_cast
  have : ∀ w ∈ univ.filter E, (#{y ∈ univ.filter (fun y : D → F => E (c + L y)) | c + L y = w} : ℝ) =
      Fintype.card (D → F) / Fintype.card (Fin (#D - f) → F) := fun w hw => by
    rw [← fib' w]
    congr 2
    ext y
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ (mem_filter.1 hw).2, h⟩
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  field_simp
end Seed.Dealing

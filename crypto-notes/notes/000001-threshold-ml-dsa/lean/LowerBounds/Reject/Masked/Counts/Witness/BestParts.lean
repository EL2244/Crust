import LowerBounds.Reject.Masked.Counts.Statement
import LowerBounds.Reject.Masked.Witness.Cut
/-! # Parts for the signers from the even split -/
noncomputable section
namespace LowerBounds.Reject.Masked.Witness
namespace Even
open Finset Matrix
open LowerBounds.Reject.Masked.Counts

variable {N T M : ℕ}

/-- Prescribed products with given vectors can be met if they respect each linear relation among the vectors. -/
theorem solve {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ι → Fin M → ℝ) (x : ι → ℝ)
    (h : ∀ y : ι → ℝ, ∑ J, y J • ψ J = 0 → ∑ J, y J * x J = 0) : ∃ v : Fin M → ℝ, ∀ J, v ⬝ᵥ ψ J = x J := by
  have hm : WithLp.toLp 2 x ∈ LinearMap.range (Matrix.toEuclideanLin (Matrix.of ψ)) := by
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range _), LinearMap.orthogonal_range,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Submodule.mem_orthogonal]
    intro y hy
    have e : ∑ J, y J • ψ J = 0 := by
      funext k
      have := congrArg (fun w : EuclideanSpace ℝ (Fin M) => w k) (LinearMap.mem_ker.1 hy)
      simpa [Matrix.toLpLin_apply, mulVec, dotProduct, mul_comm] using this
    simpa [PiLp.inner_apply, mul_comm] using h y e
  obtain ⟨v, hv⟩ := hm
  refine ⟨v, fun J => ?_⟩
  have := congrArg (fun w : EuclideanSpace ℝ ι => w J) hv
  simpa [Matrix.toLpLin_apply, mulVec, dotProduct_comm] using this

theorem sdiff_nonempty (hT : 1 ≤ T) (S : Sets N T) (J : Sets N (T - 1)) : (S.1 \ J.1).Nonempty := by
  rw [← card_pos]
  have := le_card_sdiff J.1 S.1
  rw [S.2, J.2] at this
  omega

theorem sum_emb (S : Sets N T) (f : Fin N → ℝ) : ∑ h, f (S.1.orderEmbOfFin S.2 h) = ∑ i ∈ S.1, f i := by
  rw [← sum_coe_sort S.1]
  exact (S.1.orderIsoOfFin S.2).toEquiv.sum_comp fun i => f i

theorem miss_nonempty (hT : 1 ≤ T) (S : Sets N T) (J : Sets N (T - 1)) : (miss S J).Nonempty := by
  obtain ⟨i, hi⟩ := sdiff_nonempty hT S J
  rw [mem_sdiff] at hi
  obtain ⟨h, hh⟩ : i ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [range_orderEmbOfFin]; exact hi.1
  exact ⟨h, by simp [miss, hh, hi.2]⟩

theorem sum_even (hT : 1 ≤ T) (S : Sets N T) (J : Sets N (T - 1)) : ∑ h, even S (S.1.orderEmbOfFin S.2 h) J = 1 := by
  have hp : (0 : ℝ) < #(S.1 \ J.1) := by exact_mod_cast card_pos.2 (sdiff_nonempty hT S J)
  rw [sum_emb S fun i => even S i J]
  simp only [even]
  rw [sum_ite, sum_const_zero, zero_add, sum_const, ← sdiff_eq_filter, nsmul_eq_mul, mul_one_div_cancel hp.ne']

theorem even_zero {S : Sets N T} {J : Sets N (T - 1)} {h : Fin T} (hh : h ∉ miss S J) :
    even S (S.1.orderEmbOfFin S.2 h) J = 0 := if_pos (by simpa [miss] using hh)

/-- Vectors whose products with the `ψ_J` are those of the even split give parts that sum to the key. -/
theorem parts_of_products (hT : 1 ≤ T) {a : Fin M → ℝ} {ψ : Sets N (T - 1) → Fin M → ℝ} (ha : ∀ J, a ⬝ᵥ ψ J = 1)
    (S : Sets N T) {u : Fin T → Fin M → ℝ} (hu : ∀ h J, u h ⬝ᵥ ψ J = even S (S.1.orderEmbOfFin S.2 h) J) :
    ∃ v, Parts a (miss S) ψ v := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  refine ⟨fun h => u h + (T : ℝ)⁻¹ • (a - ∑ h, u h), ?_, fun J h hh => ?_⟩
  · rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hT', one_smul, add_sub_cancel]
  · rw [add_dotProduct, smul_dotProduct, sub_dotProduct, sum_dotProduct, ha, hu, even_zero hh]
    simp only [hu, sum_even hT, sub_self, smul_zero, add_zero]

/-- On a best sharing the products of the even split can be met. -/
theorem products_of_best {ψ : Sets N (T - 1) → Fin M → ℝ} (hb : Best ψ) (S : Sets N T) {i : Fin N} (hi : i ∈ S.1) :
    ∃ v : Fin M → ℝ, ∀ J, v ⬝ᵥ ψ J = even S i J := by
  obtain ⟨h1, c, hc⟩ := hb
  refine solve ψ _ fun y hy => ?_
  by_cases hy0 : y = 0
  · simp [hy0]
  obtain ⟨J₀, -⟩ := Function.ne_iff.1 hy0
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h := hc J₀ J₀
    rw [zero_mul] at h
    have h' := (sum_eq_zero_iff_of_nonneg fun J _ => by rw [dotProduct_comm (ψ J)]; exact mul_self_nonneg _).1 h J₀
      (mem_univ _)
    rw [h1] at h'; norm_num at h'
  have hz : ∀ J', ∑ J, y J * (ψ J ⬝ᵥ ψ J') = 0 := fun J' => by
    have := congrArg (· ⬝ᵥ ψ J') hy
    simpa only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] using this
  have e : c * ∑ S : Sets N T, ∑ i ∈ S.1, (∑ J, y J * even S i J) ^ 2 = 0 := by
    calc _ = ∑ J, ∑ J', y J * y J' * (c * ∑ S : Sets N T, ∑ i ∈ S.1, even S i J * even S i J') := by
          have one : ∀ S : Sets N T, ∑ i ∈ S.1, (∑ J, y J * even S i J) ^ 2 =
              ∑ J, ∑ J', y J * y J' * ∑ i ∈ S.1, even S i J * even S i J' := fun S => by
            simp only [sq, sum_mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun J _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun J' _ => by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
          simp only [one]
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun J _ => ?_
          rw [sum_comm, mul_sum]
          exact sum_congr rfl fun J' _ => by rw [← mul_sum]; ring
      _ = ∑ J', ∑ J'', y J' * (ψ J'' ⬝ᵥ ψ J') * ∑ J, y J * (ψ J ⬝ᵥ ψ J'') := by
          simp only [← hc, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun J' _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun J'' _ => sum_congr rfl fun J _ => by ring
      _ = 0 := by simp [hz]
  have e' := (mul_eq_zero.1 e).resolve_left hc0
  have e1 := (sum_eq_zero_iff_of_nonneg fun S _ => sum_nonneg fun i _ => sq_nonneg _).1 e' S (mem_univ _)
  exact pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 e1 i hi)

/-- The replicated sharing: one hidden vector for each coalition, which alone lacks it. -/
def unit (N T : ℕ) (J : Sets N (T - 1)) : Fin (Fintype.card (Sets N (T - 1))) → ℝ :=
  Pi.single (Fintype.equivFin _ J) 1

theorem sharing_unit : Sharing (fun _ => 1) (unit N T) := fun J => by simp [unit]

theorem parts_unit (hT : 1 ≤ T) (S : Sets N T) : ∃ v, Parts (fun _ => 1) (miss S) (unit N T) v :=
  parts_of_products hT (fun J => (sharing_unit J).1) S
    (u := fun h k => even S (S.1.orderEmbOfFin S.2 h) ((Fintype.equivFin _).symm k)) fun h J => by simp [unit]

end Even

/-- On a best sharing each signer set has parts. -/
theorem parts_of_best (N T M : ℕ) (hT : 1 ≤ T) (a : Fin M → ℝ) (ψ : Counts.Sets N (T - 1) → Fin M → ℝ)
    (ha : Counts.Sharing a ψ) (hb : Counts.Best ψ) (S : Counts.Sets N T) : ∃ v, Parts a (Counts.miss S) ψ v := by
  choose u hu using fun h => Even.products_of_best hb S (S.1.orderEmbOfFin_mem S.2 h)
  exact Even.parts_of_products hT (fun J => (ha J).1) S hu

end LowerBounds.Reject.Masked.Witness

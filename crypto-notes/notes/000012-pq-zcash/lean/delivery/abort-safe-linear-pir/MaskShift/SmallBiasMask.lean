import MaskShift.Laws
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Basis.VectorSpace
/-! Small-bias masking, in mean square, by characters of the group G. -/
open Finset
noncomputable section
namespace MaskShift
open Law
variable {G G' Ω : Type} [AddCommGroup G] [Fintype G] [Fintype G'] [Fintype Ω]
def hat (f : G → ℝ) (ψ : AddChar G ℂ) : ℂ := ∑ x, f x * ψ x
theorem parseval (f : G → ℝ) : ∑ ψ, ‖hat f ψ‖ ^ 2 = Fintype.card G * ∑ x, f x ^ 2 := by
  classical
  apply Complex.ofReal_injective
  have : ∀ ψ, ((‖hat f ψ‖ : ℝ) : ℂ) ^ 2 = ∑ x, ∑ y, f x * f y * ψ (x - y) := fun ψ => by
    rw [← Complex.mul_conj', hat, map_sum, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
  push_cast; simp only [this]; rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]; simp only [← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]; ring
theorem hat_shift (f : G → ℝ) (ψ : AddChar G ℂ) (a : G) : ∑ r, (f (a + r) : ℂ) * ψ r = ψ (-a) * hat f ψ := by
  rw [hat, ← Equiv.sum_comp (Equiv.addLeft a) fun x => (f x : ℂ) * ψ x, mul_sum]
  exact sum_congr rfl fun x _ => by rw [Equiv.coe_addLeft, mul_left_comm, ← AddChar.map_add_eq_mul]; simp
/-- any noise xi: if every nontrivial character sum of xi has mean square at most l2, the mean-square bias is at most l2 times the mean square of phi -/
theorem msq (ρ : Law G') (ω : Law Ω) (ξ : G' → Ω → G) {l2 : ℝ} (l0 : 0 ≤ l2) (h : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ρ.E (fun s => ‖∑ o, (ω.w o : ℂ) * ψ (-ξ s o)‖ ^ 2) ≤ l2) (φ : G' → G → ℝ) :
    (unif G).E (fun r => (ρ.E fun s => ω.E (fun o => φ s (ξ s o + r)) - (unif G).E (φ s)) ^ 2) ≤ l2 * ρ.E fun s => (unif G).E fun x => φ s x ^ 2 := by
  have c0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have key : ∀ ψ, ‖hat (fun r => ρ.E fun s => ω.E (fun o => φ s (ξ s o + r)) - (unif G).E (φ s)) ψ‖ ^ 2 ≤ l2 * ρ.E fun s => ‖hat (φ s) ψ‖ ^ 2 := fun ψ => by
    have e : hat (fun r => ρ.E fun s => ω.E (fun o => φ s (ξ s o + r)) - (unif G).E (φ s)) ψ =
        ∑ s, (ρ.w s : ℂ) * ((∑ o, (ω.w o : ℂ) * ψ (-ξ s o)) * hat (φ s) ψ - ((unif G).E (φ s) : ℝ) * ∑ r, ψ r) := by
      simp only [sum_mul, mul_assoc, ← hat_shift]
      generalize (unif G).E = u
      simp only [hat, E]; push_cast; simp only [sum_mul, mul_sum, sub_mul, mul_sub, mul_assoc]
      rw [sum_comm]; refine sum_congr rfl fun s _ => ?_
      rw [sum_sub_distrib, sum_comm]
    rw [e]
    by_cases z : ψ = 0
    · have : ∀ s, (∑ o, (ω.w o : ℂ) * ψ (-ξ s o)) * hat (φ s) ψ - ((unif G).E (φ s) : ℝ) * ∑ r, ψ r = 0 := fun s => by
        have : (∑ o, (ω.w o : ℂ)) = 1 := by exact_mod_cast ω.one
        simp [z, this, hat, E_unif]
      simp only [this, mul_zero, sum_const_zero, norm_zero, sq]; exact mul_nonneg l0 (le_E _ fun _ => by positivity)
    · rw [AddChar.sum_eq_zero_iff_ne_zero.2 z]
      refine le_trans ?_ ((E_cs ρ _ _).trans (mul_le_mul_of_nonneg_right (h ψ z) (le_E _ fun _ => sq_nonneg _)))
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (sum_le_sum fun s _ => le_of_eq ?_)) 2
      rw [mul_zero, sub_zero, norm_mul, norm_mul, Complex.norm_of_nonneg (ρ.nn s)]
  have := sum_le_sum fun ψ (_ : ψ ∈ univ) => key ψ
  rw [parseval, ← mul_sum, ← E_sum] at this; simp only [parseval] at this
  rw [E_mul, mul_left_comm] at this
  simp only [E_unif (α := G) (fun x => _ ^ 2), div_eq_mul_inv, E_mul', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_mul_le_mul_left this c0) (by positivity)
theorem E_prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (f : α × β → ℝ) :
    (unif (α × β)).E f = (unif α).E fun a => (unif β).E fun b => f (a, b) := by
  simp only [E_unif, Fintype.sum_prod_type, Fintype.card_prod, ← sum_div]; push_cast; ring
variable {F M : Type} [Field F] [Module F G] [AddCommGroup M] [Module F M] [Fintype M]
omit [Fintype G] in
/-- a character other than 1 has a functional that kills every subspace on which it is 1 -/
theorem dual_of {ψ : AddChar G ℂ} (h : ψ ≠ 0) : ∃ z : Module.Dual F G, z ≠ 0 ∧ ∀ g, (∀ a : F, ψ (a • g) = 1) → z g = 0 := by
  let K : Submodule F G := ⟨⟨⟨{g | ∀ a : F, ψ (a • g) = 1}, fun x y a => by rw [smul_add, AddChar.map_add_eq_mul, x a, y a, one_mul]⟩, fun a => by simp⟩,
    fun c g x a => by rw [smul_smul]; exact x _⟩
  obtain ⟨z, a, b⟩ := K.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 fun e => h (AddChar.ext _ _ fun g => by simpa using (e ▸ Submodule.mem_top : g ∈ K) 1))
  exact ⟨z, a, fun g m => b m⟩
/-- Small-bias masking: bias at most lambda gives Masks -/
theorem mask {n : Need F G} {ρ : Law G'} {Lm : G' → M →ₗ[F] G} {l2 : ℝ} (l0 : 0 ≤ l2) (b : Bias n ρ Lm l2) : Masks n ρ Lm l2 := fun φ => by
  have := msq ρ (unif (n.G0 × M)) (fun s o => n.f0 + o.1 - Lm s o.2) l0 (fun ψ h => ?_) fun s x => φ (s, x)
  · rw [← unif_equiv _ (Equiv.neg G)]
    simpa only [real, ideal, E_bind, E_map, E_prod, E_sub, Equiv.neg_apply, sub_neg_eq_add, sub_add_eq_add_sub] using this
  obtain ⟨z, z0, k⟩ := dual_of (F := F) h
  have e : ∀ s, ‖∑ o : n.G0 × M, ((unif (n.G0 × M)).w o : ℂ) * ψ (-(n.f0 + o.1 - Lm s o.2))‖ ^ 2 ≤ ind ((∀ g ∈ n.G0, z g = 0) ∧ ∀ μ, z (Lm s μ) = 0) := fun s => by
    let A : n.G0 × M →ₗ[F] G := (-n.G0.subtype).coprod (Lm s)
    by_cases t : ψ.compAddMonoidHom A.toAddMonoidHom = 0
    · have q : ∀ o, z (A o) = 0 := fun o => k _ fun a => by rw [← map_smul]; exact DFunLike.congr_fun t (a • o)
      rw [ind_pos ⟨fun g m => by simpa [A] using q (⟨g, m⟩, 0), fun μ => by simpa [A] using q (0, μ)⟩]
      refine pow_le_one₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ((sum_congr rfl fun o _ => ?_).trans (unif _).one)))
      rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_of_nonneg ((unif _).nn o)]
    · have : ∀ o : n.G0 × M, ψ (-(n.f0 + o.1 - Lm s o.2)) = ψ (-n.f0) * ψ.compAddMonoidHom A.toAddMonoidHom o := fun o => by
        rw [AddChar.compAddMonoidHom_apply, ← AddChar.map_add_eq_mul]; congr 1; simp [A]; abel
      simp only [this, unif, ← mul_sum, AddChar.sum_eq_zero_iff_ne_zero.2 t]; simpa using ind_nn _
  refine (E_mono _ e).trans ?_
  by_cases g : ∀ g ∈ n.G0, z g = 0
  · simp only [eq_true g, true_and]; exact b z z0 g
  · exact E_le _ fun s => (ind_neg fun a => g a.1).trans_le l0
end MaskShift
#print axioms MaskShift.mask

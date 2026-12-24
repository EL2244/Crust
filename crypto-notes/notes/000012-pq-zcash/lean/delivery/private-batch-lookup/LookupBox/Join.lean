import LookupBox.PackingVerdict
import LookupBox.Hiding
/-! Joins: the norm of the build is the hypothesis of hint_hiding, and the upload has its layers. -/
open Finset Matrix
set_option linter.unusedSectionVars false
namespace LookupBox
noncomputable section
open Gauss in
/-- A bound on integer vectors is a bound on real vectors. -/
theorem ok_of_int {r n : ℕ} {β : ℝ} {N : Matrix (Fin r) (Fin n) ℤ} (h : ∀ x : V n, ∑ z, ((N *ᵥ x) z : ℝ) ^ 2 ≤ β ^ 2 * ∑ j, (x j : ℝ) ^ 2) :
    Ok β N := fun w => by
  refine (DenseRange.piMap fun _ : Fin n => Rat.denseRange_cast (𝕜 := ℝ)).induction_on w (isClosed_le (by fun_prop) (by fun_prop)) fun y => ?_
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) y
  choose x hx using hd
  have d0 : ((d : ℤ) : ℝ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero d
  have e : Pi.map (fun _ => ((↑) : ℚ → ℝ)) y = ((d : ℤ) : ℝ)⁻¹ • re x := funext fun j => by
    have : (x j : ℝ) = (d : ℤ) * (y j : ℝ) := by have := hx j; simp at this; exact_mod_cast this
    simp [re, this, d0]
  have e2 : NR N *ᵥ re x = re (N *ᵥ x) := by funext i; simp [re, NR, mulVec, dotProduct]
  have := mul_le_mul_of_nonneg_left (h x) (mul_self_nonneg ((d : ℤ) : ℝ)⁻¹)
  simp only [e, mulVec_smul, e2, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, re, ← pow_two]
  linarith

/-- An additive map on Z^n is an integer matrix. -/
theorem matrix_of {r n : ℕ} (F : Gauss.V n → Gauss.V r) (h : ∀ x y, F (x + y) = F x + F y) : ∃ Nm : Matrix (Fin r) (Fin n) ℤ, ∀ x, Nm *ᵥ x = F x :=
  ⟨LinearMap.toMatrix' (AddMonoidHom.mk' F h).toIntLinearMap, fun x => by rw [← toLin'_apply, toLin'_toMatrix']; rfl⟩

namespace BuildRelation
variable {m r n : ℕ} {ρ ι I Θ : Type*} [Fintype ρ] [Fintype ι] [Fintype I] [Fintype Θ] [DecidableEq Θ]
  {B : I → ℕ → Blk (Rg m ℤ) ρ ι (Fin 2)} {i : I → ℕ} {rM : I → Rg m ℤ} {tb : ρ → Θ} {tI : I → Θ} {us : I → ℝ} {K Kw z z0 zr zd zm bD : ℝ}
  (H : Ranges (fun b v => (B b v).map toR) i (fun b => toR (rM b)) tb tI us K Kw z z0 zr zd zm bD) {T : ℕ} (hT : T ≤ 2 ^ m)
theorem sq_mk (v : Fin (N m) → ℤ) : sq (toR (mk v)) = ∑ c, (v c : ℝ) ^ 2 := by simp [sq, co_red, co_mk]
theorem cols (col : Fin r ↪ I × Fin (N m)) (y : I → Rg m ℤ) : ∑ c, ((co (y (col c).1) (col c).2 : ℤ) : ℝ) ^ 2 ≤ ∑ b, sq (toR (y b)) := by
  simp only [sq, co_red, eq_intCast, ← Fintype.sum_prod_type']
  rw [← sum_map univ col fun p => ((co (y p.1) p.2 : ℤ) : ℝ) ^ 2]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
theorem mk_add {K : Type*} [CommRing K] (v w : Fin (N m) → K) : mk (fun a => v a + w a) = mk v + mk w := by simp [mk, add_mul, sum_add_distrib]
/-- The matrices of ok_s and ok_S exist: N read through any additive packing of x is an integer matrix. -/
theorem matrix_N (a : Aut (Rg m ℤ)) (u : I → ℕ) (col : Fin r → I × Fin (N m)) (pe : Gauss.V n → Up (Rg m ℤ) ρ ι (Fin 2)) (pS : Gauss.V n → ℕ → Rg m ℤ)
    (he : ∀ x y, pe (x + y) = pe x + pe y) (hS : ∀ x y, pS (x + y) = pS x + pS y) : ∃ Nm : Matrix (Fin r) (Fin n) ℤ, ∀ x c, (Nm *ᵥ x) c =
      co (M a (B (col c).1) (i (col c).1) (u (col c).1) (pe x) + E a (B (col c).1) (rM (col c).1) (i (col c).1) (u (col c).1) (pS x)) (col c).2 := by
  obtain ⟨Nm, h⟩ := matrix_of (fun x c => co (M a (B (col c).1) (i (col c).1) (u (col c).1) (pe x)
    + E a (B (col c).1) (rM (col c).1) (i (col c).1) (u (col c).1) (pS x)) (col c).2) fun x y => funext fun c => by
      simp only [he, hS, M_add, E_add, co_add, Pi.add_apply]; ring
  exact ⟨Nm, fun x c => congrFun (h x) c⟩
/-- The upload has the layers of hint_hiding: rows and own keys read s alone; level j + 1 is samples under S_(j+1) plus the word g S_j. -/
theorem w_layers {Q κ : Type*} [CommRing Q] (a : Aut Q) (P : Par Q ρ ι κ) (S : ℕ → Q) (e : Up Q ρ ι κ) (μ : ρ → Q) :
    let w := -Wm a P S + e + (μ, 0)
    let w0 := -Wm a P (Pi.single 0 (S 0)) + e
    (w.1, w.2.1, w.2.2.1) = (w0.1, w0.2.1, w0.2.2.1) + (μ, 0) ∧ ∀ j, (w.2.2.2.1 (j+1), w.2.2.2.2 (j+1)) =
      (fun d => e.2.2.2.1 (j+1) d - P.mu d * S (j+1), fun d => e.2.2.2.2 (j+1) d - P.la d * S (j+1)) + (fun d => P.g2 d * S j, 0) := by
  refine ⟨by simp [Wm], fun j => Prod.ext (funext fun d => ?_) (funext fun d => ?_)⟩ <;> simp [Wm] <;> ring
/-- N x is the sum of the parts of the k secrets. -/
theorem N_split {A κ : Type*} [CommRing A] [Fintype κ] (a : Aut A) (B : ℕ → Blk A ρ ι κ) (rM : A) (i : ℕ) {u k : ℕ} (hu : u ≤ k) (S : ℕ → A)
    (e : Up A ρ ι κ) : M a B i u e + E a B rM i u S = (M a B i u (e.1, e.2.1, e.2.2.1, 0, 0) + E a B rM i u (Pi.single 0 (S 0))) +
      ∑ j ∈ range k, (M a B i u (0, 0, 0, Pi.single (j+1) (e.2.2.2.1 (j+1)), Pi.single (j+1) (e.2.2.2.2 (j+1)))
        + E a B rM i u (Pi.single (j+1) (S (j+1)))) := by
  have s1 (v) (hv : v ≤ k) : (Pi.single 0 (S 0) : ℕ → A) v + ∑ j ∈ range k, (Pi.single (j+1) (S (j+1)) : ℕ → A) v = S v := by
    cases v with
    | zero => simp
    | succ v => simp [Pi.single_apply, show v < k from hv]
  have s2 (d y : ℕ → κ → A) : ∑ j ∈ range k, ∑ v ∈ range u, d v ⬝ᵥ (Pi.single (j+1) (y (j+1)) : ℕ → κ → A) (v+1) = ∑ v ∈ range u, d v ⬝ᵥ y (v+1) := by
    rw [sum_comm]
    exact sum_congr rfl fun v hv => by simp [Pi.single_apply, apply_ite (dotProduct _), (mem_range.1 hv).trans_le hu]
  have s3 : ∑ v ∈ range u, (B (i+v+1)).rS * (Pi.single 0 (S 0) : ℕ → A) v + ∑ j ∈ range k, ∑ v ∈ range u,
      (B (i+v+1)).rS * (Pi.single (j+1) (S (j+1)) : ℕ → A) v = ∑ v ∈ range u, (B (i+v+1)).rS * S v := by
    rw [sum_comm, ← sum_add_distrib]
    exact sum_congr rfl fun v hv => by rw [← mul_sum, ← mul_add, s1 v ((mem_range.1 hv).le.trans hu)]
  have z (d : ι → A) : d ⬝ᵥ (fun _ => (0 : A)) = 0 := by simp [dotProduct]
  have z' (d : κ → A) : d ⬝ᵥ (fun _ => (0 : A)) = 0 := by simp [dotProduct]
  simp only [M, E, sum_add_distrib, sum_sub_distrib, s2, Pi.zero_apply, dotProduct_zero, map_zero, z, z', sum_const_zero, Pi.single_eq_same,
    Pi.single_eq_of_ne (Nat.succ_ne_zero _).symm, mul_zero, ← mul_sum, neg_zero]
  linear_combination s3 - rM * s1 u hu
include H hT
/-- The integer matrix of N on (row errors, key-1, key-2 errors, s), at the columns sent, has norm <= beta. -/
theorem ok_s (u : I → ℕ) {G β : ℝ} (hG : #{b | u b = 0} ≤ G) (hβ : beta2 (N m) (Fintype.card ι) K Kw G z z0 zr zd zm bD ≤ β ^ 2)
    (σ : ((ρ ⊕ ι × Fin (N m)) ⊕ Fin 2 × Fin (N m)) ⊕ Fin (N m) ≃ Fin n) (col : Fin r ↪ I × Fin (N m)) (Nm : Matrix (Fin r) (Fin n) ℤ)
    (h : ∀ x c, (Nm *ᵥ x) c = co (M (auT m ℤ T) (B (col c).1) (i (col c).1) (u (col c).1) (fun j => cst (x (σ (.inl (.inl (.inl j))))),
        fun j => mk fun a => x (σ (.inl (.inl (.inr (j, a))))), fun j => mk fun a => x (σ (.inl (.inr (j, a)))), 0, 0)
      + E (auT m ℤ T) (B (col c).1) (rM (col c).1) (i (col c).1) (u (col c).1) (Pi.single 0 (mk fun a => x (σ (.inr a))))) (col c).2) :
    Gauss.Ok β Nm := ok_of_int fun x => by
  have o : Over toR (auT m ℤ T) (auT m ℝ T) := ⟨(red_over _).σ, (red_over _).τ, rfl⟩
  have := H.norm_s hT u hG (toR (mk fun a => x (σ (.inr a)))) (fun j => x (σ (.inl (.inl (.inl j)))))
    (fun j => toR (mk fun a => x (σ (.inl (.inl (.inr (j, a))))))) fun j => toR (mk fun a => x (σ (.inl (.inr (j, a)))))
  simp only [h]
  refine (cols col fun b => M _ (B b) (i b) (u b) _ + E _ (B b) (rM b) (i b) (u b) _).trans ((le_of_eq (sum_congr rfl fun b _ => ?_)).trans
    (this.trans ?_))
  · rw [map_N o]; congr 3
    · simp [Up.map, red]; rfl
    · funext v; simp [Pi.single_apply, apply_ite toR]
  · simp only [sq_mk, ← σ.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    exact mul_le_mul_of_nonneg_right hβ (by positivity)
/-- The same for (errors of ys_j, yz_j, S_j), j >= 1. -/
theorem ok_S (u : I → ℕ) (j : ℕ) {G β : ℝ} (hG : #{b | u b = j + 1} ≤ G) (hβ : beta2 (N m) (Fintype.card ι) K Kw G z z0 zr zd zm bD ≤ β ^ 2)
    (σ : (Fin 2 × Fin (N m) ⊕ Fin 2 × Fin (N m)) ⊕ Fin (N m) ≃ Fin n) (col : Fin r ↪ I × Fin (N m)) (Nm : Matrix (Fin r) (Fin n) ℤ)
    (h : ∀ x c, (Nm *ᵥ x) c = co (M (auT m ℤ T) (B (col c).1) (i (col c).1) (u (col c).1) (0, 0, 0,
        Pi.single (j+1) fun d => mk fun a => x (σ (.inl (.inl (d, a)))), Pi.single (j+1) fun d => mk fun a => x (σ (.inl (.inr (d, a)))))
      + E (auT m ℤ T) (B (col c).1) (rM (col c).1) (i (col c).1) (u (col c).1) (Pi.single (j+1) (mk fun a => x (σ (.inr a))))) (col c).2) :
    Gauss.Ok β Nm := ok_of_int fun x => by
  have o : Over toR (auT m ℤ T) (auT m ℝ T) := ⟨(red_over _).σ, (red_over _).τ, rfl⟩
  have := H.norm_S hT u j hG (toR (mk fun a => x (σ (.inr a)))) (fun d => toR (mk fun a => x (σ (.inl (.inl (d, a))))))
    fun d => toR (mk fun a => x (σ (.inl (.inr (d, a)))))
  simp only [h]
  refine (cols col fun b => M _ (B b) (i b) (u b) _ + E _ (B b) (rM b) (i b) (u b) _).trans ((le_of_eq (sum_congr rfl fun b _ => ?_)).trans
    (this.trans ?_))
  · rw [map_N o]; congr 3
    · simp only [Up.map, Pi.zero_apply, map_zero, Prod.mk.injEq]
      refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> funext v d <;> by_cases c : v = j + 1 <;> simp [c]
    · funext v; simp [Pi.single_apply, apply_ite toR]
  · simp only [sq_mk, ← σ.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    exact mul_le_mul_of_nonneg_right hβ (by positivity)
end BuildRelation
end
end LookupBox

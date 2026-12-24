import LowerBounds.Reject.Masked.Counts.Proof.BestSums
import LowerBounds.Reject.Masked.Counts.Proof.Defs
/-! # The products of the best sharing -/
namespace LowerBounds.Reject.Masked.Counts
open Finset Matrix
open scoped MatrixOrder

namespace BestPart

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {M : ℕ} (ψ : κ → Fin M → ℝ)

omit [DecidableEq κ] in
theorem gram_psd : (Matrix.of ψ * (Matrix.of ψ)ᵀ).PosSemidef := by
  simpa using posSemidef_self_mul_conjTranspose (Matrix.of ψ)

/-- A relabelling that keeps the square of a Gram matrix keeps the matrix, since its positive root is unique. -/
theorem gram_perm (e : κ ≃ κ) (h : ∀ J J', ∑ K, (ψ (e J) ⬝ᵥ ψ K) * (ψ K ⬝ᵥ ψ (e J')) = ∑ K, (ψ J ⬝ᵥ ψ K) * (ψ K ⬝ᵥ ψ J'))
    (J J' : κ) : ψ (e J) ⬝ᵥ ψ (e J') = ψ J ⬝ᵥ ψ J' := by
  have hG := gram_psd ψ
  have := (CFC.mul_self_eq_mul_self_iff _ _ (hG.submatrix e).nonneg hG.nonneg).1 (by
    rw [submatrix_mul_equiv]
    ext J J'
    exact h J J')
  exact congrFun (congrFun this J) J'

omit [DecidableEq κ] in
/-- An eigenvalue of a Gram matrix is the root of that of its square. -/
theorem eigen_root {v : κ → ℝ} {g s : ℝ} {J₀ : κ} (h0 : v J₀ ≠ 0) (hg : ∀ J, ∑ K, (ψ J ⬝ᵥ ψ K) * v K = g * v J)
    (hs : ∑ K', (∑ K, (ψ J₀ ⬝ᵥ ψ K) * (ψ K ⬝ᵥ ψ K')) * v K' = s * v J₀) : g = √s := by
  have h1 : g * g = s := by
    refine mul_right_cancel₀ h0 ?_
    rw [← hs]
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, hg, mul_left_comm _ g, ← mul_sum, hg]
  have h2 : 0 ≤ g * (v ⬝ᵥ v) := by
    have := (gram_psd ψ).dotProduct_mulVec_nonneg v
    rwa [show (Matrix.of ψ * (Matrix.of ψ)ᵀ) *ᵥ v = g • v from funext hg, star_trivial, dotProduct_smul] at this
  have h3 : 0 < v ⬝ᵥ v := sum_pos' (fun J _ => mul_self_nonneg _) ⟨J₀, mem_univ _, mul_self_pos.2 h0⟩
  rw [← h1, Real.sqrt_mul_self (nonneg_of_mul_nonneg_left h2 h3)]

end

/-- A permutation of the parties acts on the sets. -/
def act {N k : ℕ} (σ : Equiv.Perm (Fin N)) : Sets N k ≃ Sets N k :=
  σ.finsetCongr.subtypeEquiv fun J => by simp

theorem card_act {N k : ℕ} (σ : Equiv.Perm (Fin N)) (J J' : Sets N k) :
    #((act σ J).1 ∩ (act σ J').1) = #(J.1 ∩ J'.1) := by
  show #(J.1.map σ.toEmbedding ∩ J'.1.map σ.toEmbedding) = _
  rw [← map_inter, card_map]

variable {M : ℕ} {ψ : Sets 25 (17 - 1) → Fin M → ℝ}

/-- The products read only the overlap. -/
theorem exists_overlap (h : Best ψ) : ∃ γ : ℕ → ℝ, ∀ J J', ψ J ⬝ᵥ ψ J' = γ #(J.1 ∩ J'.1) := by
  obtain ⟨-, c, hc⟩ := h
  have same : ∀ J J' K K' : Sets 25 (17 - 1), #(J.1 ∩ J'.1) = #(K.1 ∩ K'.1) → ψ J ⬝ᵥ ψ J' = ψ K ⬝ᵥ ψ K' := by
    intro J J' K K' hk
    obtain ⟨σ, h1, h2⟩ := exists_perm (J.2.trans K.2.symm) (J'.2.trans K'.2.symm) hk
    rw [← gram_perm ψ (act σ) (fun A A' => by rw [hc, hc, even_sum, even_sum, card_act]) J J',
      show act σ J = K from Subtype.ext h1, show act σ J' = K' from Subtype.ext h2]
  classical
  refine ⟨fun k => if h : ∃ p : Sets 25 (17 - 1) × Sets 25 (17 - 1), #(p.1.1 ∩ p.2.1) = k then
    ψ h.choose.1 ⬝ᵥ ψ h.choose.2 else 0, fun J J' => ?_⟩
  have h : ∃ p : Sets 25 (17 - 1) × Sets 25 (17 - 1), #(p.1.1 ∩ p.2.1) = #(J.1 ∩ J'.1) := ⟨(J, J'), rfl⟩
  simp only [dif_pos h]
  exact same _ _ _ _ h.choose_spec.symm

/-- The eigenvalues of the Gram matrix are in proportion to the roots of those of the even split. -/
theorem eigen_eq (h : Best ψ) {γ : ℕ → ℝ} (hγ : ∀ J J', ψ J ⬝ᵥ ψ J' = γ #(J.1 ∩ J'.1)) (J₀ : Sets 25 (17 - 1)) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ m < 10, ∑ k ∈ range 17, eigen m k * γ k = r * √(power m) := by
  obtain ⟨-, c, hc⟩ := h
  obtain ⟨P, hP, hP'⟩ := exists_subset_card_eq (s := J₀.1) (n := 12) (by rw [J₀.2]; norm_num)
  have h12 : #(J₀.1 ∩ P) = 12 := by rw [inter_eq_right.2 hP, hP']
  refine ⟨√c, Real.sqrt_nonneg _, fun m hm => ?_⟩
  have hp : (0 : ℝ) ≤ power m := by
    have : ∀ m < 10, 0 ≤ power m := by decide +kernel
    exact_mod_cast this m hm
  rw [← Real.sqrt_mul' _ hp]
  refine eigen_root ψ (v := fun J => zonal m #(J.1 ∩ P)) (J₀ := J₀) (by rw [h12]; exact_mod_cast zonal_ne m hm)
    (fun J => ?_) ?_
  · simp_rw [hγ, inter_comm J.1]
    rw [eigen_sum hP' J hm, inter_comm J.1]
  · simp_rw [hc, even_sum, mul_assoc, ← mul_sum, inter_comm J₀.1]
    rw [eigen_sum hP' J₀ hm fun k => (entry k : ℝ), ← power_eq m hm, inter_comm J₀.1]
    push_cast; rfl

theorem root_mem {a lo hi : ℝ} (h0 : 0 ≤ hi) (h1 : lo ^ 2 ≤ a) (h2 : a ≤ hi ^ 2) : lo ≤ √a ∧ √a ≤ hi :=
  ⟨Real.le_sqrt_of_sq_le h1, Real.sqrt_le_iff.2 ⟨h0, h2⟩⟩

end BestPart
open BestPart

theorem bestGram_holds : BestGram := by
  intro M ψ h J J' _
  obtain ⟨γ, hγ⟩ := exists_overlap h
  obtain ⟨r, hr, he⟩ := eigen_eq h hγ J
  have pick : ∀ (u : ℕ → ℤ) (k₀ : ℕ) (n : ℤ), k₀ < 17 → (∀ k < 17, ∑ m ∈ range 10, u m * eigen m k = if k = k₀ then n else 0) →
      n * γ k₀ = r * ∑ m ∈ range 10, u m * √(power m) := fun u k₀ n hk hu => by
    calc n * γ k₀ = ∑ k ∈ range 17, ((∑ m ∈ range 10, u m * eigen m k : ℤ) : ℝ) * γ k := by
          rw [sum_eq_single k₀ (fun k hk' hne => by rw [hu k (mem_range.1 hk'), if_neg hne]; simp)
            fun hk' => absurd (mem_range.2 hk) hk', hu k₀ hk, if_pos rfl]
      _ = ∑ m ∈ range 10, u m * ∑ k ∈ range 17, eigen m k * γ k := by
          push_cast
          simp_rw [sum_mul, mul_sum, mul_assoc]
          exact sum_comm
      _ = _ := by
          rw [mul_sum]
          exact sum_congr rfl fun m hm => by rw [he m (mem_range.1 hm)]; ring
  have p16 := pick dim 16 _ (by norm_num) fun k hk => (dim_sum k hk).1
  have p15 := pick (fun m => dim m * eigen m 15) 15 _ (by norm_num) fun k hk => (dim_sum k hk).2
  have h16 : γ 16 = 1 := by
    have := hγ J J
    rw [inter_self, h.1 J, J.2] at this
    exact this.symm
  simp only [sum_range_succ, range_zero, sum_empty, dim, eigen, power, List.getD_cons_succ, List.getD_cons_zero, h16] at p15 p16
  push_cast at p15 p16
  obtain ⟨a0, b0⟩ := root_mem (a := 129978275625) (lo := 360525) (hi := 360525) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a1, b1⟩ := root_mem (a := 9820580825) (lo := 99098.8) (hi := 99098.9) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a2, b2⟩ := root_mem (a := 392823233 / 12) (lo := 5721.47) (hi := 5721.48) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a3, b3⟩ := root_mem (a := 17079271 / 48) (lo := 596.504) (hi := 596.505) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a4, b4⟩ := root_mem (a := 67507 / 8) (lo := 91.8606) (hi := 91.8607) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a5, b5⟩ := root_mem (a := 30685 / 84) (lo := 19.1127) (hi := 19.1128) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a6, b6⟩ := root_mem (a := 30685 / 1176) (lo := 5.1081) (hi := 5.10811) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a7, b7⟩ := root_mem (a := 323 / 112) (lo := 1.69821) (hi := 1.69822) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a8, b8⟩ := root_mem (a := 17 / 36) (lo := 0.68718) (hi := 0.68719) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a9, b9⟩ := root_mem (a := 1 / 9) (lo := 1 / 3) (hi := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have fin : ∀ s t : ℝ, 2042975 * 1 = r * s → 2042975 * 144 * γ 15 = r * t → 0.5157 * 144 * s ≤ t → t ≤ 0.516 * 144 * s →
      0.5157 ≤ γ 15 ∧ γ 15 ≤ 0.516 := fun s t e1 e2 l1 l2 =>
    ⟨by nlinarith [mul_le_mul_of_nonneg_left l1 hr], by nlinarith [mul_le_mul_of_nonneg_left l2 hr]⟩
  obtain ⟨g1, g2⟩ := fin _ _ p16 (by rw [← p15]; norm_num) (by linarith) (by linarith)
  exact ⟨γ 15, g1, g2, fun K K' hK => by rw [hγ, hK]⟩

end LowerBounds.Reject.Masked.Counts

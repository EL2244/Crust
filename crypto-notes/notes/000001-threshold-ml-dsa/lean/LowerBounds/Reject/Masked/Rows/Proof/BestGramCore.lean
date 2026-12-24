import LowerBounds.Reject.Masked.Rows.Proof.BestGramSums
/-! # The products of the best sharing, from tables that are checked by computing -/
namespace LowerBounds.Reject.Masked.Rows.Gram
open Finset
open LowerBounds.Reject.Masked.Counts
open LowerBounds.Reject.Masked.Counts.BestPart (exists_perm gram_perm eigen_root act card_act)

/-- Tables for sets of `T - 1` among `N`: for each of `n` eigenspaces a function of the overlap with a fixed set of size `p`,
the eigenvalues by overlap, the eigenvalue of the even split, the dimension, and `10^9` times the root, rounded down. -/
structure Table where
  (N T p n : ℕ)
  (zonal eigen : List (List ℤ))
  power : List ℚ
  (dim root : List ℤ)

namespace Table
variable (A : Table)

/-- Row `m` at the overlap `i`. -/
def z (m i : ℕ) : ℤ := (A.zonal.getD m []).getD i 0

/-- The eigenvalue on row `m` of the matrix that joins two sets with overlap `k`. -/
def e (m k : ℕ) : ℤ := (A.eigen.getD m []).getD k 0

/-- The eigenvalue of the even split on row `m`. -/
def w (m : ℕ) : ℚ := A.power.getD m 0

/-- The dimension of eigenspace `m`. -/
def d (m : ℕ) : ℤ := A.dim.getD m 0

/-- A lower bound on the root of `w m`, within `10^-9`. -/
def r (m : ℕ) : ℚ := A.root.getD m 0 / 10 ^ 9

/-- The rows are eigenvectors, and the roots are right. -/
def Ok : Prop :=
  A.p ≤ A.T - 1 ∧ A.T - 1 ≤ A.N ∧ ∀ m < A.n, (∀ i < A.p + 1, A.T - 1 + A.p ≤ A.N + i → ∀ k < A.T - 1 + 1,
    around A.N (A.T - 1) A.p (A.z m) i k = A.e m k * A.z m i) ∧ A.z m A.p ≠ 0 ∧
    ∑ k ∈ range (A.T - 1 + 1), A.e m k * entry A.N A.T k = A.w m ∧ 0 ≤ A.r m ∧ A.r m ^ 2 ≤ A.w m ∧
    A.w m ≤ (A.r m + 1 / 10 ^ 9) ^ 2

instance : Decidable A.Ok := by unfold Ok; infer_instance

/-- The least value of `∑ a m x m` over numbers `x m` within the bounds on the roots. -/
def least (a : ℕ → ℚ) : ℚ := ∑ m ∈ range A.n, min (a m * A.r m) (a m * (A.r m + 1 / 10 ^ 9))

/-- The check that the product at overlap `k₀` lies between `lo` and `hi`. -/
def Between (k₀ : ℕ) (lo hi : ℚ) : Prop :=
  k₀ < A.T - 1 + 1 ∧ 0 < ∑ m ∈ range A.n, A.d m ∧ 0 < A.e 0 k₀ ∧ (∀ k < A.T - 1 + 1,
    (∑ m ∈ range A.n, A.d m * A.e m k = if k = A.T - 1 then ∑ m ∈ range A.n, A.d m else 0) ∧
    ∑ m ∈ range A.n, A.d m * A.e m k₀ * A.e m k = if k = k₀ then (∑ m ∈ range A.n, A.d m) * A.e 0 k₀ else 0) ∧
    0 ≤ A.least (fun m => A.d m * A.e m k₀ - lo * A.e 0 k₀ * A.d m) ∧
    0 ≤ A.least fun m => hi * A.e 0 k₀ * A.d m - A.d m * A.e m k₀

instance (k₀ : ℕ) (lo hi : ℚ) : Decidable (A.Between k₀ lo hi) := by unfold Between; infer_instance

end Table

/-- The products read only the overlap. -/
theorem exists_overlap {N T M : ℕ} {ψ : Sets N (T - 1) → Fin M → ℝ} (h : Best ψ) :
    ∃ γ : ℕ → ℝ, ∀ J J', ψ J ⬝ᵥ ψ J' = γ #(J.1 ∩ J'.1) := by
  obtain ⟨-, c, hc⟩ := h
  have same : ∀ J J' K K' : Sets N (T - 1), #(J.1 ∩ J'.1) = #(K.1 ∩ K'.1) → ψ J ⬝ᵥ ψ J' = ψ K ⬝ᵥ ψ K' := by
    intro J J' K K' hk
    obtain ⟨σ, h1, h2⟩ := exists_perm (J.2.trans K.2.symm) (J'.2.trans K'.2.symm) hk
    rw [← gram_perm ψ (act σ) (fun A A' => by rw [hc, hc, even_sum, even_sum, card_act]) J J',
      show act σ J = K from Subtype.ext h1, show act σ J' = K' from Subtype.ext h2]
  classical
  refine ⟨fun k => if h : ∃ p : Sets N (T - 1) × Sets N (T - 1), #(p.1.1 ∩ p.2.1) = k then
    ψ h.choose.1 ⬝ᵥ ψ h.choose.2 else 0, fun J J' => ?_⟩
  have h : ∃ p : Sets N (T - 1) × Sets N (T - 1), #(p.1.1 ∩ p.2.1) = #(J.1 ∩ J'.1) := ⟨(J, J'), rfl⟩
  simp only [dif_pos h]
  exact same _ _ _ _ h.choose_spec.symm

variable {A : Table} {M : ℕ} {ψ : Sets A.N (A.T - 1) → Fin M → ℝ} {γ : ℕ → ℝ}

/-- The eigenvalues of the Gram matrix are in proportion to the roots of those of the even split. -/
theorem eigen_eq (hA : A.Ok) (h : Best ψ) (hγ : ∀ J J', ψ J ⬝ᵥ ψ J' = γ #(J.1 ∩ J'.1)) :
    γ (A.T - 1) = 1 ∧ ∃ s : ℝ, 0 ≤ s ∧ ∀ m < A.n, ∑ k ∈ range (A.T - 1 + 1), A.e m k * γ k = s * √(A.w m) := by
  obtain ⟨h1, c, hc⟩ := h
  obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin A.N))) (n := A.T - 1) (by simpa using hA.2.1)
  let J₀ : Sets A.N (A.T - 1) := ⟨J, hJ⟩
  obtain ⟨P, hP, hP'⟩ := exists_subset_card_eq (s := J₀.1) (n := A.p) (by rw [J₀.2]; exact hA.1)
  have hp : #(J₀.1 ∩ P) = A.p := by rw [inter_eq_right.2 hP, hP']
  refine ⟨by rw [← h1 J₀, hγ, inter_self, J₀.2], √c, Real.sqrt_nonneg _, fun m hm => ?_⟩
  obtain ⟨a1, a2, a3, -, a5, -⟩ := hA.2.2 m hm
  have hw : (0 : ℝ) ≤ A.w m := by exact_mod_cast (sq_nonneg _).trans a5
  rw [← hP'] at a1
  rw [← Real.sqrt_mul' _ hw]
  refine eigen_root ψ (v := fun J => A.z m #(J.1 ∩ P)) (J₀ := J₀) (by rw [hp]; exact_mod_cast a2) (fun J => ?_) ?_
  · simp_rw [hγ, inter_comm J.1]
    rw [eigen_sum P J a1, inter_comm J.1]
  · simp_rw [hc, even_sum, mul_assoc, ← mul_sum, inter_comm J₀.1]
    rw [eigen_sum P J₀ a1 fun k => (entry A.N A.T k : ℝ), ← a3, inter_comm J₀.1]
    push_cast; rfl

theorem least_le (hA : A.Ok) (a : ℕ → ℚ) : (A.least a : ℝ) ≤ ∑ m ∈ range A.n, a m * √(A.w m) := by
  rw [Table.least, Rat.cast_sum]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨-, -, -, a4, a5, a6⟩ := hA.2.2 m (mem_range.1 hm)
  have b4 : (0 : ℝ) ≤ A.r m := by exact_mod_cast a4
  have l : (A.r m : ℝ) ≤ √(A.w m) := Real.le_sqrt_of_sq_le (by exact_mod_cast a5)
  have u : √(A.w m) ≤ (A.r m : ℝ) + 1 / 10 ^ 9 := Real.sqrt_le_iff.2 ⟨by positivity, by
    have := (Rat.cast_le (K := ℝ)).2 a6
    push_cast at this
    exact this⟩
  push_cast
  rcases le_total 0 (a m : ℝ) with h | h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left l h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left u h)

/-- The product at an overlap lies between the checked bounds. -/
theorem between (hA : A.Ok) (h : Best ψ) (hγ : ∀ J J', ψ J ⬝ᵥ ψ J' = γ #(J.1 ∩ J'.1)) {k₀ : ℕ} {lo hi : ℚ}
    (hB : A.Between k₀ lo hi) : lo ≤ γ k₀ ∧ γ k₀ ≤ hi := by
  obtain ⟨h1, s, hs, he⟩ := eigen_eq hA h hγ
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hB
  have pick : ∀ (u : ℕ → ℤ) (k₁ : ℕ) (c : ℤ), k₁ < A.T - 1 + 1 →
      (∀ k < A.T - 1 + 1, ∑ m ∈ range A.n, u m * A.e m k = if k = k₁ then c else 0) →
      c * γ k₁ = s * ∑ m ∈ range A.n, u m * √(A.w m) := fun u k₁ c hk hu => by
    calc c * γ k₁ = ∑ k ∈ range (A.T - 1 + 1), ((∑ m ∈ range A.n, u m * A.e m k : ℤ) : ℝ) * γ k := by
          rw [sum_eq_single k₁ (fun k hk' hne => by rw [hu k (mem_range.1 hk'), if_neg hne]; simp)
            fun hk' => absurd (mem_range.2 hk) hk', hu k₁ hk, if_pos rfl]
      _ = ∑ m ∈ range A.n, u m * ∑ k ∈ range (A.T - 1 + 1), A.e m k * γ k := by
          push_cast
          simp_rw [sum_mul, mul_sum, mul_assoc]
          exact sum_comm
      _ = _ := by
          rw [mul_sum]
          exact sum_congr rfl fun m hm => by rw [he m (mem_range.1 hm)]; ring
  have p0 := pick A.d _ _ (Nat.lt_succ_self _) fun k hk => (b3 k hk).1
  have p1 := pick (fun m => A.d m * A.e m k₀) k₀ _ b0 fun k hk => (b3 k hk).2
  have l4 := ((Rat.cast_nonneg (K := ℝ)).2 b4).trans (least_le hA _)
  have l5 := ((Rat.cast_nonneg (K := ℝ)).2 b5).trans (least_le hA _)
  have c1 : (0 : ℝ) < (∑ m ∈ range A.n, A.d m : ℤ) := by exact_mod_cast b1
  have c2 : (0 : ℝ) < A.e 0 k₀ := by exact_mod_cast b2
  rw [h1, mul_one] at p0
  rw [Int.cast_mul] at p1
  push_cast at l4 l5
  simp only [sub_mul, sum_sub_distrib, mul_assoc _ (A.d _ : ℝ), ← mul_sum] at l4 l5
  simp only [Int.cast_mul] at p1
  generalize ((∑ m ∈ range A.n, A.d m : ℤ) : ℝ) = c at *
  have c3 := mul_pos c1 c2
  have m4 := mul_nonneg hs l4
  have m5 := mul_nonneg hs l5
  rw [mul_sub, ← p1, mul_left_comm, ← p0] at m4 m5
  exact ⟨le_of_mul_le_mul_left (by linarith) c3, le_of_mul_le_mul_left (by linarith) c3⟩

end LowerBounds.Reject.Masked.Rows.Gram

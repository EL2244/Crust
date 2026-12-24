import Sylvanite.Spec.Lemmas.Math.PkCert.Embed
/-!
Bounds `frobSq` at a root of w^N = -1 by h·`nsqV` when N = 2h, reducing to the first h roots by conjugation;
`CosTable` rounds 2^(κ+1)cos(πu/N) to integers.
-/
namespace Sylvanite.Math.PkCert
open Sylvanite.Neg Finset
open scoped Real
variable {N h : ℕ} [NeZero N] {ι : Type} [Fintype ι]

theorem sum_symm (f : ℕ → ℝ) (hh : 0 < h) (hs : ∀ i, 0 < i → i < h → f (2 * h - i) = f i) :
    ∑ i ∈ range (2 * h), f i = f 0 + f h + 2 * ∑ i ∈ Ico 1 h, f i := by
  have h1 : ∑ i ∈ Ico (h + 1) (2 * h), f i = ∑ i ∈ Ico 1 h, f i := by
    have := sum_Ico_reflect f 1 (m := h) (n := 2 * h) (by omega)
    rw [show 2 * h + 1 - h = h + 1 by omega, show 2 * h + 1 - 1 = 2 * h by omega] at this
    rw [← this]
    exact sum_congr rfl fun i hi => hs i (mem_Ico.1 hi).1 (mem_Ico.1 hi).2
  rw [range_eq_Ico, ← sum_Ico_consecutive f (Nat.zero_le h) (by omega : h ≤ 2 * h),
    sum_eq_sum_Ico_succ_bot hh, sum_eq_sum_Ico_succ_bot (by omega : h < 2 * h), h1]
  ring

theorem nsqV_nonneg (P : ι → Neg ℤ N) : 0 ≤ nsqV P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- Conjugate embeddings give the same value, so each value is at most half the total. -/
theorem frobSq_le_half (hN : N = 2 * h) (P : ι → Neg ℤ N) {w : ℂ} (hw : w ^ N = -1) :
    frobSq P w hw ≤ h * (nsqV P : ℝ) := by
  obtain ⟨k, hk, rfl⟩ := exists_root hw
  have h1 : frobSq P _ (root_pow (N - 1 - k)) = frobSq P _ (root_pow k) := by
    rw [← frobSq_conj P (root_pow k)]; congr 1; exact (conj_root hk).symm
  have h2 : ∑ i ∈ {k, N - 1 - k}, frobSq P _ (root_pow i) ≤ ∑ i ∈ range N, frobSq P _ (root_pow i) :=
    sum_le_sum_of_subset_of_nonneg
      (fun i hi => by simp only [mem_insert, mem_singleton] at hi; simp only [mem_range]; omega)
      fun _ _ _ => frobSq_nonneg _ _ _
  rw [sum_pair (by omega), h1, sum_frobSq] at h2
  have : (N : ℝ) = 2 * h := by exact_mod_cast hN
  rw [this] at h2
  linarith

/-- It is enough to bound the first `h` embeddings. -/
theorem frobSq_le_of_half (hN : N = 2 * h) (P : ι → Neg ℤ N) {w : ℂ} (hw : w ^ N = -1) :
    ∃ k < h, (w = root N k ∨ w = starRingEnd ℂ (root N k)) ∧
      frobSq P w hw = frobSq P _ (root_pow k) := by
  obtain ⟨k, hk, rfl⟩ := exists_root hw
  by_cases hkh : k < h
  · exact ⟨k, hkh, .inl rfl, rfl⟩
  · have e : root N k = starRingEnd ℂ (root N (N - 1 - k)) := by
      rw [conj_root (by omega)]; congr 1; omega
    refine ⟨N - 1 - k, by omega, .inr e, ?_⟩
    rw [← frobSq_conj P (root_pow (N - 1 - k))]; congr 1

/-- `T u` is `2^(κ+1) cos (π u / N)` rounded to a nearest integer. -/
def CosTable (N κ : ℕ) (T : ℕ → ℤ) : Prop :=
  ∀ u < 2 * N, |(T u : ℝ) - 2 ^ (κ + 1) * Real.cos (π * u / N)| ≤ 1 / 2

theorem cos_mod (u : ℕ) : Real.cos (π * (u % (2 * N) : ℕ) / N) = Real.cos (π * u / N) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have e : (u : ℝ) = (u % (2 * N) : ℕ) + 2 * N * (u / (2 * N) : ℕ) := by
    exact_mod_cast (Nat.mod_add_div u (2 * N)).symm
  have : π * u / N = π * (u % (2 * N) : ℕ) / N + (u / (2 * N) : ℕ) * (2 * π) := by
    conv_lhs => rw [e]
    field_simp
  rw [this, Real.cos_add_nat_mul_two_pi]

end Sylvanite.Math.PkCert

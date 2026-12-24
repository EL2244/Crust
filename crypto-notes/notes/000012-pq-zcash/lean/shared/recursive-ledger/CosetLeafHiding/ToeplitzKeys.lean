import CosetLeafHiding.LeafHidingBound
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Pi
/-! The hypothesis of the leaf hiding bound holds for Toeplitz keys and for uniform matrices. -/
set_option linter.unusedSectionVars false
namespace HashProofs
open Finset

theorem fiber_card {K M : Type*} [AddCommGroup K] [AddCommGroup M] [Fintype K] [Fintype M]
    [DecidableEq M] (φ : K → M) (hadd : ∀ a b, φ (a + b) = φ a + φ b)
    (hs : Function.Surjective φ) (δ : M) :
    (univ.filter (fun k => φ k = δ)).card * Fintype.card M = Fintype.card K := by
  have hle : ∀ a b : M, (univ.filter (fun k => φ k = a)).card
      ≤ (univ.filter (fun k => φ k = b)).card := by
    intro a b
    obtain ⟨c, hc⟩ := hs (b - a)
    refine Finset.card_le_card_of_injOn (fun k => k + c) ?_ ?_
    · intro k hk
      have hk' : φ k = a := by simpa using hk
      simp [hadd, hk', hc]
    · intro x _ y _ hxy
      exact add_right_cancel hxy
  rw [← Finset.card_univ (α := K),
    Finset.card_eq_sum_card_fiberwise (f := φ) (t := univ) (s := univ) (by simp)]
  rw [Finset.sum_congr rfl (fun b _ => le_antisymm (hle b δ) (hle δ b))]
  simp [mul_comm]

variable {F : Type*} [Field F] {w e : ℕ}

/-- w × e Toeplitz matrix with entry (i,j) = k (i - j + (e-1)), applied to x -/
def toep (k : Fin (w + e - 1) → F) (x : Fin e → F) : Fin w → F :=
  fun i => ∑ j : Fin e, k ⟨i + (e - 1 - j), by have := i.2; have := j.2; omega⟩ * x j

theorem toep_nat (x : Fin e → F) (hx : x ≠ 0) (y : ℕ → F) (n : ℕ) :
    ∃ k : ℕ → F, ∀ i < n, ∑ j : Fin e, k (i + (e - 1 - j)) * x j = y i := by
  classical
  have hne : (univ.filter (fun j => x j ≠ 0)).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact ⟨j, by simpa using hj⟩
  obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image _ (fun j : Fin e => (j : ℕ)) hne
  have hx0 : x j0 ≠ 0 := by simpa using hj0
  have hz : ∀ j : Fin e, (j : ℕ) < j0 → x j = 0 := by
    intro j hj
    by_contra hc
    have := hmin j (by simpa using hc)
    omega
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    set c := (y n - ∑ j : Fin e, k (n + (e - 1 - j)) * x j) / x j0 with hc
    refine ⟨fun t => k t + if t = n + (e - 1 - j0) then c else 0, fun i hi => ?_⟩
    simp only [add_mul, Finset.sum_add_distrib]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · rw [hk i h, Finset.sum_eq_zero, add_zero]
      intro j _
      split_ifs with h1
      · rw [hz j (by have := j.2; have := j0.2; omega), mul_zero]
      · simp
    · subst h
      rw [Finset.sum_eq_single j0 (f := fun j : Fin e =>
        (if i + (e - 1 - j) = i + (e - 1 - j0) then c else 0) * x j)]
      · simp only [ite_true, hc]
        rw [div_mul_cancel₀ _ hx0]; ring
      · intro j _ hj
        split_ifs with h1
        · exact absurd (Fin.ext (by have := j.2; have := j0.2; omega)) hj
        · simp
      · simp

theorem toep_surj (x : Fin e → F) (hx : x ≠ 0) :
    Function.Surjective (fun k : Fin (w + e - 1) → F => toep k x) := by
  intro y
  obtain ⟨k, hk⟩ := toep_nat x hx (fun i => if h : i < w then y ⟨i, h⟩ else 0) w
  refine ⟨fun t => k t, funext fun i => ?_⟩
  have := hk i i.2
  simpa [toep] using this

variable [Fintype F] [DecidableEq F] {V Z : Type*} [Fintype V] [Fintype Z] [DecidableEq Z]

theorem toep_diffUniform (ι : V → Fin e → F) (hι : Function.Injective ι) :
    DiffUniform (fun (k : Fin (w + e - 1) → F) (s : V) => toep k (ι s)) := by
  intro s s' hs δ
  have h1 : ∀ k : Fin (w + e - 1) → F, toep k (ι s) - toep k (ι s') = toep k (ι s - ι s') := by
    intro k; funext i; simp [toep, mul_sub, Finset.sum_sub_distrib]
  simp only [h1]
  refine fiber_card _ ?_ (toep_surj _ (sub_ne_zero.mpr (hι.ne hs))) δ
  intro a b; funext i; simp [toep, add_mul, Finset.sum_add_distrib]

/-- uniform w × e matrix applied to x -/
def matv (A : Fin w → Fin e → F) (x : Fin e → F) : Fin w → F := fun i => ∑ j, A i j * x j

theorem matv_diffUniform (ι : V → Fin e → F) (hι : Function.Injective ι) :
    DiffUniform (fun (A : Fin w → Fin e → F) (s : V) => matv A (ι s)) := by
  intro s s' hs δ
  have h1 : ∀ A : Fin w → Fin e → F, matv A (ι s) - matv A (ι s') = matv A (ι s - ι s') := by
    intro k; funext i; simp [matv, mul_sub, Finset.sum_sub_distrib]
  simp only [h1]
  refine fiber_card _ ?_ ?_ δ
  · intro a b; funext i; simp [matv, add_mul, Finset.sum_add_distrib]
  · intro y
    obtain ⟨k, hk⟩ := toep_surj (w := w) _ (sub_ne_zero.mpr (hι.ne hs)) y
    exact ⟨fun i j => k ⟨i + (e - 1 - j), by have := i.2; have := j.2; omega⟩, hk⟩

/-- leaf hiding bound, Toeplitz key, salts from any nonempty injective family in F^e, any h -/
theorem leaf_hiding_toeplitz [Nonempty V] (ι : V → Fin e → F) (hι : Function.Injective ι)
    (h : (Fin w → F) × V → Z) :
    avgChi2 (fun (k : Fin (w + e - 1) → F) (s : V) => toep k (ι s)) h
      ≤ ((Fintype.card Z : ℝ) - 1) / Fintype.card V :=
  leaf_hiding_sharp _ (toep_diffUniform ι hι) h

theorem leaf_hiding_matrix [Nonempty V] (ι : V → Fin e → F) (hι : Function.Injective ι)
    (h : (Fin w → F) × V → Z) :
    avgChi2 (fun (A : Fin w → Fin e → F) (s : V) => matv A (ι s)) h
      ≤ ((Fintype.card Z : ℝ) - 1) / Fintype.card V :=
  leaf_hiding_sharp _ (matv_diffUniform ι hι) h

/-- U an additive subgroup of F^e with 2^l elements, sigma-bit digests -/
theorem subgroup_digests (U : AddSubgroup (Fin e → F)) [Fintype U] (σ l : ℕ)
    (hl : Fintype.card U = 2 ^ l) (h : (Fin w → F) × U → (Fin σ → Bool)) :
    avgChi2 (fun (k : Fin (w + e - 1) → F) (s : U) => toep k s) h
      ≤ (2 : ℝ) ^ ((σ : ℤ) - l) := by
  have := leaf_hiding_primal _ (toep_diffUniform (w := w) (fun s : U => (s : Fin e → F))
    Subtype.val_injective) h
  rw [hl] at this
  rw [zpow_sub₀ (by norm_num)]
  simpa using this

/-- any additive subgroup (any characteristic), bound 2^sigma / |U| -/
theorem leaf_hiding_subgroup (U : AddSubgroup (Fin e → F)) [Fintype U] (σ : ℕ)
    (h : (Fin w → F) × U → (Fin σ → Bool)) :
    avgChi2 (fun (k : Fin (w + e - 1) → F) (s : U) => toep k s) h
      ≤ (2 : ℝ) ^ σ / Fintype.card U := by
  simpa using leaf_hiding_primal _ (toep_diffUniform (w := w) (fun s : U => (s : Fin e → F))
    Subtype.val_injective) h

/-- worst-case data m0, fresh public shift k0, Toeplitz key -/
theorem leaf_hiding_toep_shift [Nonempty V] (ι : V → Fin e → F) (hι : Function.Injective ι)
    (h : (Fin w → F) × V → Z) (m0 : Fin w → F) :
    (∑ k : Fin (w + e - 1) → F, ∑ k0 : Fin w → F,
        chi2 (Pk (fun k s => toep k (ι s)) h k (m0 + k0)) (P0 h))
      / ((Fintype.card (Fin (w + e - 1) → F) : ℝ) * (Fintype.card (Fin w → F) : ℝ))
      ≤ (Fintype.card Z : ℝ) / Fintype.card V := by
  rw [avgChi2_shift]
  exact leaf_hiding_primal _ (toep_diffUniform ι hι) h

theorem leaf_hiding_toeplitz_tv [Nonempty V] (ι : V → Fin e → F) (hι : Function.Injective ι)
    (h : (Fin w → F) × V → Z) :
    (∑ k : Fin (w + e - 1) → F, ∑ m : Fin w → F,
        tvZ (Pk (fun k s => toep k (ι s)) h k m) (P0 h))
      / ((Fintype.card (Fin (w + e - 1) → F) : ℝ) * (Fintype.card (Fin w → F) : ℝ))
      ≤ Real.sqrt ((Fintype.card Z : ℝ) / Fintype.card V) / 2 :=
  leaf_hiding_tv _ (toep_diffUniform ι hι) h
end HashProofs
#print axioms HashProofs.toep_diffUniform
#print axioms HashProofs.matv_diffUniform
#print axioms HashProofs.leaf_hiding_toeplitz
#print axioms HashProofs.leaf_hiding_matrix
#print axioms HashProofs.subgroup_digests
#print axioms HashProofs.leaf_hiding_subgroup
#print axioms HashProofs.leaf_hiding_toep_shift
#print axioms HashProofs.leaf_hiding_toeplitz_tv

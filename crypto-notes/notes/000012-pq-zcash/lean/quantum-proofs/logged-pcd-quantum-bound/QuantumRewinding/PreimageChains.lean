import QuantumRewinding.OperatorTools
/-! Chains of preimages: collisions at the first differing link, and the telescoping sum of games over links. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section chains
variable {Str Dg : Type} {k : ℕ}
/-- A chain of k links under hashes h 0, h 1, …: the first digest is d0, each next one is selected
from the link before. -/
def IsChain (h sel : ℕ → Str → Dg) (d0 : Dg) (v : Fin k → Str) : Prop :=
  ∀ j : Fin k, h j (v j) = if e : j.1 = 0 then d0 else sel j (v ⟨j.1 - 1, by omega⟩)
/-- Validity of the game for link j: the links before j fix its digest. -/
theorem chain_digest {h sel : ℕ → Str → Dg} {d0 : Dg} {v v' : Fin k → Str} (a : IsChain h sel d0 v)
    (b : IsChain h sel d0 v') (j : Fin k) (pre : ∀ i : Fin k, i.1 < j.1 → v i = v' i) : h j (v j) = h j (v' j) := by
  rw [a j, b j]
  split_ifs with e
  · rfl
  · rw [pre _ (by simp only; omega)]
/-- Two different chains for one digest and place collide at their first differing link. -/
theorem chain_collide {h sel : ℕ → Str → Dg} {d0 : Dg} {v v' : Fin k → Str} (a : IsChain h sel d0 v)
    (b : IsChain h sel d0 v') (ne : v ≠ v') : ∃ j : Fin k, v j ≠ v' j ∧ h j (v j) = h j (v' j) := by
  classical
  obtain ⟨j, hj, min⟩ := (univ.filter fun j => v j ≠ v' j).exists_min_image (fun j => j.1)
    (by obtain ⟨j, hj⟩ := Function.ne_iff.1 ne; exact ⟨j, by simpa using hj⟩)
  refine ⟨j, (mem_filter.1 hj).2, chain_digest a b j fun i hi => ?_⟩
  by_contra c
  exact absurd (min i (by simpa using c)) (by omega)

variable [Fintype Str] [DecidableEq Str]
/-- The first j links. -/
def pfx (j : ℕ) (v : Fin k → Str) : Fin k → Option Str := fun i => if i.1 < j then some (v i) else none
theorem pfx_eq {j : ℕ} {v v' : Fin k → Str} : pfx j v = pfx j v' ↔ ∀ i : Fin k, i.1 < j → v i = v' i := by
  simp only [funext_iff, pfx]
  exact forall_congr' fun i => by split_ifs with h <;> simp [h]
variable {M : Type} [AddCommMonoid M]
/-- Acceptance T of the second stage when the first j links of the value are measured; x m is the
part of the state with value m. -/
def hyb (T : M → ℝ) (x : (Fin k → Str) → M) (j : ℕ) : ℝ :=
  ∑ w : Fin k → Option Str, T (∑ m ∈ univ.filter fun m => pfx j m = w, x m)
variable {T : M → ℝ} (T0 : T 0 = 0) (x : (Fin k → Str) → M)
include T0
/-- Two labellings of the same partition give the same sum. -/
theorem part_sum {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (y : ι → M)
    (f : ι → α) (g : ι → β) (h : ∀ m m', f m = f m' ↔ g m = g m') :
    ∑ a, T (∑ m ∈ univ.filter fun m => f m = a, y m) = ∑ b, T (∑ m ∈ univ.filter fun m => g m = b, y m) := by
  have z : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (f : ι → γ), ∑ a, T (∑ m ∈ univ.filter fun m => f m = a, y m)
      = ∑ a ∈ univ.image f, T (∑ m ∈ univ.filter fun m => f m = a, y m) := fun f =>
    (Finset.sum_subset (subset_univ _) fun a _ n => by
      rw [Finset.filter_eq_empty_iff.2 fun m _ e => n (mem_image.2 ⟨m, mem_univ _, e⟩), Finset.sum_empty, T0]).symm
  rw [z f, z g]
  refine Finset.sum_bij (fun a ha => g (mem_image.1 ha).choose) (fun a ha => mem_image_of_mem _ (mem_univ _))
    (fun a ha a' ha' e => ?_) (fun b hb => ?_) fun a ha => ?_
  · rw [← (mem_image.1 ha).choose_spec.2, ← (mem_image.1 ha').choose_spec.2]; exact (h _ _).2 e
  · obtain ⟨m, -, rfl⟩ := mem_image.1 hb
    have hm : f m ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
    exact ⟨f m, hm, (h _ _).1 (mem_image.1 hm).choose_spec.2⟩
  · congr 2; ext m
    rw [mem_filter, mem_filter, ← h, (mem_image.1 ha).choose_spec.2]
theorem hyb_zero : hyb T x 0 = T (∑ m, x m) := by
  rw [hyb, part_sum T0 x _ (fun _ => ()) fun m m' => by simp [pfx_eq]]; simp
theorem hyb_top : hyb T x k = ∑ m, T (x m) := by
  rw [hyb, part_sum T0 x _ (fun m => m) fun m m' => by rw [pfx_eq, funext_iff]; simp]
  simp [Finset.filter_eq']
/-- The game for link j: on each branch w of the earlier links, also measure link j. -/
theorem hyb_succ (j : Fin k) : hyb T x (j + 1) = ∑ w : Fin k → Option Str, ∑ a : Str,
    T (∑ m ∈ univ.filter fun m => pfx j m = w ∧ m j = a, x m) := by
  rw [hyb, part_sum T0 x _ (fun m => (pfx j m, m j)) fun m m' => ?_, Fintype.sum_prod_type]
  · simp only [Prod.mk.injEq]
  · simp only [Prod.mk.injEq, pfx_eq]
    refine ⟨fun h => ⟨fun i hi => h i (by omega), h j (by omega)⟩, fun h i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with l | l
    · exact h.1 i l
    · rw [Fin.ext l]; exact h.2
/-- The gap between no measurement and a full measurement is the sum of one game for each link. -/
theorem hyb_tele : T (∑ m, x m) - ∑ m, T (x m) = ∑ j ∈ range k, (hyb T x j - hyb T x (j + 1)) := by
  rw [Finset.sum_range_sub', hyb_zero T0, hyb_top T0]
end chains

end QuantumRewinding

import QuorumLock.Proof.Hiding.Tensors
/-! # Functionals in the span of the shown rows -/
open Finset
open scoped BigOperators

namespace QuorumLock

variable {F : Type} [Field F] {ι Msg : Type} {K D E : ℕ} (x : ι → F) (vote : ι → Option Msg) (H : Msg → Fin K → F)

abbrev Voters (vote : ι → Option Msg) := {i : ι // (vote i).isSome}

def bv (j : Voters vote) : Fin (K + 1) → Fin D → F := rowAt H ((vote j.1).get j.2) (x j.1)

theorem inSpan_iff (a : Fin (K + 1) → Fin D → F) :
    InSpan x vote H a ↔ a ∈ Submodule.span F (Set.range (bv (D := D) x vote H)) := by
  unfold InSpan
  have : {v | ∃ i g, vote i = some g ∧ v = rowAt (D := D) H g (x i)} = Set.range (bv (D := D) x vote H) := by
    ext v
    constructor
    · rintro ⟨i, g, hi, rfl⟩
      exact ⟨⟨i, by simp [hi]⟩, by simp [bv, hi]⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i, (vote i).get hi, by simp, rfl⟩
  rw [this]

theorem row_voter (φ : Fin (K + 1) → Fin D → Fin E → F) (j : Voters vote) (τ : Fin E) :
    shownRow x vote H φ j.1 τ = value (bv x vote H j) (eT E τ) φ := by
  rw [value_eT]
  obtain ⟨i, hi⟩ := j
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 hi
  simp [shownRow, bv, hg]

theorem det_value [Fintype ι] (a : Fin (K + 1) → Fin D → F) (ha : InSpan x vote H a) (w : Fin E → F) :
    ∃ G : (ι → Fin E → F) → F, ∀ φ, value a w φ = G (shownRow x vote H φ) := by
  classical
  rw [inSpan_iff] at ha
  obtain ⟨C, hC⟩ := tensor_mem (bv x vote H) a ha w
  exact ⟨fun r => ∑ p : Voters vote × Fin E, C p * r p.1.1 p.2, fun φ => by
    rw [hC φ]; exact Finset.sum_congr rfl fun p _ => by rw [row_voter]⟩

end QuorumLock

open Finset
open scoped BigOperators ENNReal

namespace QuorumLock
open Shared.QueryTrees

variable {F : Type} [Field F] {ι Msg Payload : Type}

section local_
variable {K D E : ℕ} (x : ι → F)

theorem inSpan_local (H ρ : Msg → Fin K → F) (vote : ι → Option Msg) (hv : ∀ i g, vote i = some g → ρ g = H g)
    (a : Fin (K + 1) → Fin D → F) : InSpan x vote ρ a ↔ InSpan x vote H a := by
  unfold InSpan
  have : {v | ∃ i g, vote i = some g ∧ v = rowAt (D := D) ρ g (x i)} =
      {v | ∃ i g, vote i = some g ∧ v = rowAt (D := D) H g (x i)} := by
    ext v; constructor
    · rintro ⟨i, g, hi, rfl⟩; exact ⟨i, g, hi, by simp [rowAt, hv i g hi]⟩
    · rintro ⟨i, g, hi, rfl⟩; exact ⟨i, g, hi, by simp [rowAt, hv i g hi]⟩
  rw [this]

end local_

end QuorumLock

import Shared.QueryTrees.Proof.Mean
import QuorumLock.Statement.Hiding
/-! # Values of functionals on the free part -/
open Finset
open scoped BigOperators ENNReal

namespace QuorumLock
open Shared.QueryTrees

variable {F : Type} [Field F] {ι Msg Payload : Type}

def value {K D E : ℕ} (a : Fin (K + 1) → Fin D → F) (w : Fin E → F) (φ : Fin (K + 1) → Fin D → Fin E → F) : F :=
  ∑ k, ∑ l, ∑ τ, a k l * w τ * φ k l τ

def powers (E : ℕ) (y : F) : Fin E → F := fun τ => y ^ (τ : ℕ)

def shownRow {K D E : ℕ} (x : ι → F) (vote : ι → Option Msg) (H : Msg → Fin K → F) (φ : Fin (K + 1) → Fin D → Fin E → F)
    (i : ι) (τ : Fin E) : F :=
  match vote i with
  | some g => ∑ k, ∑ l, rowAt H g (x i) k l * φ k l τ
  | none => 0

end QuorumLock

open Finset
open scoped BigOperators ENNReal

namespace QuorumLock
open Shared.QueryTrees

variable {F : Type} [Field F] {ι Msg Payload : Type}

theorem powers_ne_zero {E : ℕ} (hE : 1 ≤ E) (y : F) : powers E y ≠ 0 := by
  intro h
  have := congrFun h ⟨0, hE⟩
  simp [powers] at this

end QuorumLock

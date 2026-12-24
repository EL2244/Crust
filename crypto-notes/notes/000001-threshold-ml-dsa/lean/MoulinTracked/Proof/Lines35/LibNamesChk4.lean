import MoulinTracked.Proof.Lines35.LibNamesTabB

open Finset
open scoped BigOperators Nat

namespace MoulinTracked.Proof.Signs35.Names.Tab

open MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

set_option maxRecDepth 100000

lemma c_low : ∀ h < 27, ∀ i < 4, ∀ j < 27, 2 * j + (i + 1) < 2 * h → Hq (2 * h) (i + 1) j ≤
    i * (piq (2 * h) true true * Hq (2 * h) (i - 1) j) + j * (piq (2 * h) true false * Hq (2 * h) i (j - 1)) := by decide +kernel
lemma c_high : ∀ h < 27, ∀ i < 5, ∀ j < 27, 2 * (j + 1) + i < 2 * h → Hq (2 * h) i (j + 1) ≤
    i * (piq (2 * h) false true * Hq (2 * h) (i - 1) j) + j * (piq (2 * h) false false * Hq (2 * h) i (j - 1)) := by decide +kernel
lemma c_N : ∀ h < 27, (∀ s t, piq (2 * h) s t ≤ Nq (2 * h) 1 s t) ∧ ∀ j < 2 * h - 2, 1 ≤ j → ∀ s t,
    ∑ u, piq (2 * h) s u * qq u * Nq (2 * h) j u t ≤ Nq (2 * h) (j + 1) s t := by decide +kernel

end MoulinTracked.Proof.Signs35.Names.Tab

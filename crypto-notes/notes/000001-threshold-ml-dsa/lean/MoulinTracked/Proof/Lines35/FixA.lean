import MoulinTracked.Proof.Lines35.LibNamesTabB

open Finset
open scoped BigOperators Nat

namespace MoulinTracked.Proof.Signs35.Names.Tab

open MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

set_option maxRecDepth 100000

def ZP (h : ℕ) : Prop := 1 ≤ Zq (2 * h) 0 ∧ ∀ L < 2 * h + 1, 1 ≤ L →
    ∑ l ∈ Icc 4 L, Rq (2 * h) l * Zq (2 * h) (L - l) ≤ 2 * L * Zq (2 * h) L

instance (h : ℕ) : Decidable (ZP h) := by unfold ZP; infer_instance

lemma zp0 : ZP 0 := by decide +kernel
lemma zp1 : ZP 1 := by decide +kernel
lemma zp2 : ZP 2 := by decide +kernel
lemma zp3 : ZP 3 := by decide +kernel
lemma zp4 : ZP 4 := by decide +kernel
lemma zp5 : ZP 5 := by decide +kernel
lemma zp6 : ZP 6 := by decide +kernel
lemma zp7 : ZP 7 := by decide +kernel
lemma zp8 : ZP 8 := by decide +kernel
lemma zp9 : ZP 9 := by decide +kernel
lemma zp10 : ZP 10 := by decide +kernel
lemma zp11 : ZP 11 := by decide +kernel
lemma zp12 : ZP 12 := by decide +kernel
lemma zp13 : ZP 13 := by decide +kernel
lemma zp14 : ZP 14 := by decide +kernel
lemma zp15 : ZP 15 := by decide +kernel
lemma zp16 : ZP 16 := by decide +kernel
lemma zp17 : ZP 17 := by decide +kernel
lemma zp18 : ZP 18 := by decide +kernel

end MoulinTracked.Proof.Signs35.Names.Tab

import MoulinTracked.Proof.Lines35.LibNamesTabB

open Finset
open scoped BigOperators Nat

namespace MoulinTracked.Proof.Signs35.Names.Tab

open MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

set_option maxRecDepth 100000

def DP (h : ℕ) : Prop := ∀ i < 5, ∀ j < 27, ((i + j) % 2 = 0 ∧ 0 < i + j ∧ 2 * j + i < 2 * h) →
    ∑ k ∈ range (2 * h - (i + j)), mu i j k * zq (2 * h) ^ k ≤ Hq (2 * h) i j

instance (h : ℕ) : Decidable (DP h) := by unfold DP; infer_instance

lemma dp0 : DP 0 := by decide +kernel
lemma dp1 : DP 1 := by decide +kernel
lemma dp2 : DP 2 := by decide +kernel
lemma dp3 : DP 3 := by decide +kernel
lemma dp4 : DP 4 := by decide +kernel
lemma dp5 : DP 5 := by decide +kernel
lemma dp6 : DP 6 := by decide +kernel
lemma dp7 : DP 7 := by decide +kernel
lemma dp8 : DP 8 := by decide +kernel
lemma dp9 : DP 9 := by decide +kernel
lemma dp10 : DP 10 := by decide +kernel
lemma dp11 : DP 11 := by decide +kernel
lemma dp12 : DP 12 := by decide +kernel
lemma dp13 : DP 13 := by decide +kernel
lemma dp14 : DP 14 := by decide +kernel
lemma dp15 : DP 15 := by decide +kernel
lemma dp16 : DP 16 := by decide +kernel
lemma dp17 : DP 17 := by decide +kernel
lemma dp18 : DP 18 := by decide +kernel
lemma dp19 : DP 19 := by decide +kernel
lemma dp20 : DP 20 := by decide +kernel
lemma dp21 : DP 21 := by decide +kernel
lemma dp22 : DP 22 := by decide +kernel
lemma dp23 : DP 23 := by decide +kernel
lemma dp24 : DP 24 := by decide +kernel
lemma dp25 : DP 25 := by decide +kernel
lemma dp26 : DP 26 := by decide +kernel

end MoulinTracked.Proof.Signs35.Names.Tab

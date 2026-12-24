import MoulinTracked.Proof.Lines35.LibNamesTabB
import MoulinTracked.Proof.Lines35.LibR1C

open Finset
open scoped BigOperators Nat

namespace MoulinTracked.Proof.Signs35.Names.Tab

open MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

set_option maxRecDepth 100000

lemma c_he : he 0 = 1 ∧ he 1 = 1 ∧ ∀ k < 53, he (k + 2) = he (k + 1) - (k + 1) * he k := by decide +kernel
lemma c_P : ∀ τ < 3, ∀ r < 27, ((21 ^ (2 * r) + ∑ j ∈ range 89, weightOf τ (4 + j) ^ (2 * r) : ℤ) : ℚ) ≤ Pq (2 * r) * 6422 ^ r := by
  decide +kernel
lemma c_sq : ∀ τ < 3, ∑ j ∈ range 89, weightOf τ (4 + j) ^ 2 = 5981 := by decide +kernel
def wm (x : ℕ) : ℤ := max (weightOf 0 x ^ 2) (max (weightOf 1 x ^ 2) (weightOf 2 x ^ 2))
lemma c_wm : (∀ τ < 3, ∀ x < 93, weightOf τ x ^ 2 ≤ wm x) ∧ (∀ x < 93, wm x ≤ 121) ∧
    ∑ x ∈ range 93, (if x < 4 then 0 else wm x ^ 2) ≤ 483536 := by decide +kernel
lemma c_E : ∀ j < 27, 1 ≤ Eq j 0 ∧ ∀ n < 52 - 2 * j, ∑ r ∈ range (n + 1),
    (if (r + 1) % 2 = 0 then Pq (r + 1) * |he (r + 1)| / (r + 1)! + j * ((121 / 6422) ^ ((r + 1) / 2) * |he (r + 2)| / (r + 2)!)
      else 0) * (r + 1) * Eq j (n - r) ≤ Eq j (n + 1) * (n + 1) := by decide +kernel
lemma c_d : dq 0 = 0 ∧ dq 1 = 0 ∧ dq 2 = 0 ∧ dq 3 = 0 ∧ (∀ k < 53, 0 ≤ dq k) ∧
    ∀ τ < 3, ∀ i < 7, 1 ≤ i → (24 / 25) ^ (2 * i) / (2 * i)! * R1.eHeq τ (2 * i) ^ 2 ≤ dq (2 * i) := by decide +kernel
lemma c_A : (∀ n < 53, (if n = 0 then 1 else 0) ≤ Aq 0 n) ∧
    ∀ r < 13, ∀ n < 53, ∑ k ∈ range (n + 1), dq k * Aq r (n - k) ≤ Aq (r + 1) n := by decide +kernel

end MoulinTracked.Proof.Signs35.Names.Tab

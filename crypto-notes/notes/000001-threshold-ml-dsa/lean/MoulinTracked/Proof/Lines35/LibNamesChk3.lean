import MoulinTracked.Proof.Lines35.LibNamesTabB

open Finset
open scoped BigOperators Nat

namespace MoulinTracked.Proof.Signs35.Names.Tab

open MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

set_option maxRecDepth 100000

lemma c_mu1 : ∀ j < 27, (1 + j) % 2 = 0 → 2 * j + 1 ≤ 52 → ∀ k < 53 - 1 - j,
    (24 / 25) ^ k * k ! * SQ' 1 j k ^ 2 / 1604 ^ k ≤ mu 1 j k := by decide +kernel
lemma c_mu3 : ∀ j < 27, (3 + j) % 2 = 0 → 2 * j + 3 ≤ 52 → ∀ k < 53 - 3 - j,
    (24 / 25) ^ k * k ! * SQ' 3 j k ^ 2 / 1604 ^ k ≤ mu 3 j k := by decide +kernel
end MoulinTracked.Proof.Signs35.Names.Tab

import MoulinTracked.Proof.Lines35.LibNamesTabB

open Finset
open scoped BigOperators Nat

namespace MoulinTracked.Proof.Signs35.Names.Tab

open MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

set_option maxRecDepth 100000

lemma c_mu0 : ∀ j < 27, (0 + j) % 2 = 0 → 2 * j + 0 ≤ 52 → ∀ k < 53 - 0 - j,
    (24 / 25) ^ k * k ! * SQ' 0 j k ^ 2 / 1604 ^ k ≤ mu 0 j k := by decide +kernel
lemma c_mu2 : ∀ j < 27, (2 + j) % 2 = 0 → 2 * j + 2 ≤ 52 → ∀ k < 53 - 2 - j,
    (24 / 25) ^ k * k ! * SQ' 2 j k ^ 2 / 1604 ^ k ≤ mu 2 j k := by decide +kernel
lemma c_mu4 : ∀ j < 27, (4 + j) % 2 = 0 → 2 * j + 4 ≤ 52 → ∀ k < 53 - 4 - j,
    (24 / 25) ^ k * k ! * SQ' 4 j k ^ 2 / 1604 ^ k ≤ mu 4 j k := by decide +kernel

end MoulinTracked.Proof.Signs35.Names.Tab

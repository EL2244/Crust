import Shared.Games.Signatures.SpecMoulin
open Common Shared.GamesMoulin.Strong

noncomputable section
namespace Shared.Games.Strong
open Classical Finset Function

section
variable (y : Bytes)
def byte' (j : ℕ) : ℕ := (y.getD j 0).val
def lastH' (i : ℕ) : ℕ := byte' y (55 + i)
def firstH' (i : ℕ) : ℕ := if i = 0 then 0 else lastH' y (i - 1)
def Tests' (order padding : Bool) : Prop := (∀ i < 6, firstH' y i ≤ lastH' y i ∧ lastH' y i ≤ 55) ∧
  (order → ∀ i < 6, ∀ j, firstH' y i < j → j < lastH' y i → byte' y (j - 1) < byte' y j) ∧
  (padding → ∀ j, lastH' y 5 ≤ j → j < 55 → byte' y j = 0)
def marks' : Vec 6 Bool := fun c =>
  decide (∃ j, firstH' y c.divNat ≤ j ∧ j < lastH' y c.divNat ∧ byte' y j = c.modNat)
end

theorem unpackH_eq' (order padding : Bool) (y : Bytes) :
    unpackH order padding y = if Tests' y order padding then some (marks' y) else none := by
  unfold unpackH
  dsimp only
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

end Shared.Games.Strong

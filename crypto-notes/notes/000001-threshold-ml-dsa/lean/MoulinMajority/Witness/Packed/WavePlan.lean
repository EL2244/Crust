import MoulinMajority.Witness.Packed.LoadBase
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common

def GatedK (z : Witness.Play five) (key : KeyInfo) (T : Table five) (δ : Row → ℕ → Pair) : Prop :=
  ((κK key z.1.runs.length T δ).revealed 0).isSome ∧ ∃ X C : ℕ → Vals,
    (∀ j ∈ three, loadOwn z key T δ j (.nonce 0) = curve 1 X (five.point j)) ∧
    (∀ j ∈ three, loadOwn z key T δ j (.noise 0) = curve 1 C (five.point j)) ∧
    (C 0 0).1 = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧ ∀ j, (C 0 (1 + j)).1 = hotOf 0 j

end MoulinMajority.Packed.Wit

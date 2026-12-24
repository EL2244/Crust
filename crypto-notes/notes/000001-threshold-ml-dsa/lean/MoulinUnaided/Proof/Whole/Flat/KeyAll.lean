import MoulinUnaided.Proof.Whole.Flat.KeyRareSparseTop
import MoulinUnaided.Proof.Whole.Flat.KeyTopAll
import MoulinUnaided.Proof.Whole.Flat.KeyTopPairAll
open MoulinUnaided.Whole.Lines.KeyPairs MoulinUnaided.Whole.Real MoulinUnaided.Whole.Real.KeyPairs
namespace MoulinUnaided.Whole.Lines
theorem keys_all : (KeyPairs.Splits ∧ KeyPairs.Passing ∧ Keys ∧ KeyPairs.Claims) ∧
    Key.Splits ∧ Key.Passing ∧ Key.Keys ∧ Key.Claims ∧ Key.Sparse :=
  ⟨⟨splits, KeyPairs.passing, keys, claims⟩, Key.splits, Key.passing, Key.keys, Key.claims, Key.sparse⟩
end MoulinUnaided.Whole.Lines

import Refine.RimeEarned.Proof.KeysApart
/-! # The text of key generation keeps its hash inputs apart -/
namespace Refine.RimeEarned.Main
/-- Inputs, the key check, a fixed set, replicated pieces and a deal on small groups. -/
theorem keysApart : Keys.Parted ∧ Keys.Sampled ∧ FixedSet.Apart ∧ Pieces.Apart ∧ Groups.Apart := ⟨Keys.parted, Keys.sampled, Keys.fixed, Keys.pieces, Keys.dealt⟩
end Refine.RimeEarned.Main

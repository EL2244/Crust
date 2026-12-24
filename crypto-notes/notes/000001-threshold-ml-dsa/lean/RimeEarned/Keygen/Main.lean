import RimeEarned.Main
import RimeEarned.Keygen.Proof.Top
import RimeEarned.Keygen.Proof.Records
import RimeEarned.Keygen.Witness.Proofs
/-! # Earned responses with key generation on messages: the theorems -/
namespace RimeEarned.Keys.Main
/-- Key generation on messages costs the written terms of the base over the game with an ideal key. -/
theorem toIdealKey : ToIdealKey := Keys.toIdealKey
/-- Theorem 1 and Corollary 1 for one signer set, under static corruption. -/
theorem withKeys : WithKeys := withKeys_of RimeEarned.Main.unforgeable
/-- The same for rows with no key check. -/
theorem noCheckWithKeys : NoCheckWithKeys := noCheckWithKeys_of RimeEarned.Main.noCheck
/-- The counting lemma under each identifier, and an adversary with few requests for Open keeps the counts. -/
theorem counts : Counts ∧ Rationed := ⟨Keys.counts, Keys.rationed⟩
/-- For such an adversary the condition on counts in the wins is idle. -/
theorem plain : Plain := Keys.plain
/-- The form meets the premises under which the calls of the reductions are counted. -/
theorem fits : Fits := fun _ _ _ _ _ h _ hi => fit h hi
/-- The premises can be met together. -/
theorem met : Wit.Met := Wit.met
/-- Also at a row with no key check. -/
theorem metFree : Wit.MetFree := Wit.metFree
/-- The game can be won by a guess if identity keys fail, with no session. -/
theorem won : Wit.Won := Wit.won
end RimeEarned.Keys.Main

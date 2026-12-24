import EarnedProperties.Keygen.Witness.Proofs
import EarnedProperties.Keygen.Proof.Kem
/-! # Falls with key generation on messages: the theorems -/
namespace EarnedProperties.Seeds.Main
/-- The union over parties, and the calls of the reductions. -/
theorem toStatic : ToStatic := toStatic_holds
/-- Theorem A1 in kind 1, on any bound of the static wins. -/
theorem guess : Guess := Seeds.guess
/-- The same on the bound with key generation. -/
theorem withKeys : WithKeys := Seeds.withKeys
/-- The same for rows with no key check. -/
theorem noCheck : NoCheck := Seeds.noCheck
/-- The terms of IND-CCA in these bounds are 0. -/
theorem noKem : NoKem := Kem.noKem
/-- A party with few requests keeps the counts, whatever falls. -/
theorem rationed : Rationed := Seeds.rationed
/-- For such an adversary the counts in the win are idle. -/
theorem plain : Plain := Seeds.plain
/-- The premises can be met together. -/
theorem met : Wit.Met := Wit.met
/-- Also at a row with no key check. -/
theorem metFree : Wit.MetFree := Wit.metFree
/-- A fall shows the seed, a run in flight, and the fresh bytes of runs and Commits. -/
theorem shows : Wit.Shows ∧ Wit.ShowsCommit := ⟨Wit.shows, Wit.showsCommit⟩
/-- Places with keys of their own count, and a guess with no fall can win if identity keys fail. -/
theorem won : Wit.Won := Wit.won
/-- A fall uses up e. -/
theorem falls : Wit.Falls := Wit.falls
end EarnedProperties.Seeds.Main

import RimeEarned.Statement
import RimeEarned.Proof.Game
import RimeEarned.Proof.Any
import RimeEarned.Proof.NoCheck.All
import RimeCapped.Main
import RimeCapped.Any.Main
/-! # The top theorems on Rime with earned responses -/
namespace RimeEarned.Main
/-- The counting lemma on credits alone. -/
theorem counting : Counting := RimeEarned.counting
/-- The counting lemma in both games. -/
theorem counts : Counts ∧ AnySet.Counts := ⟨RimeEarned.counts, AnySet.counts⟩
/-- An adversary with few requests for Open keeps the counts. -/
theorem rationed : Rationed ∧ AnySet.Rationed := ⟨RimeEarned.rationed, AnySet.rationed⟩
/-- From earned responses to two counts, for one signer set. -/
theorem toCounts : ToCounts := toCounts_holds
/-- From earned responses to two counts, for any signer set. -/
theorem toCountsAny : AnySet.ToCounts := AnySet.toCounts_holds
/-- Theorem 1 for one signer set. -/
theorem unforgeable : Unforgeable := unforgeable_of RimeCapped.Main.unforgeable RimeCapped.Main.unforgeableContinuous
/-- Theorem 1 for any signer set. -/
theorem unforgeableAny : AnySet.Unforgeable := AnySet.unforgeable_of RimeCapped.Any.Main.unforgeable RimeCapped.Any.Main.unforgeableContinuous
/-- The calls of the hash that the reductions make. -/
theorem hosts : Hosts ∧ AnySet.Hosts := ⟨hosts_of RimeCapped.Main.hosts, AnySet.hosts_of RimeCapped.Any.Main.hosts⟩
/-- The bound in numbers for any signer set. -/
theorem figures : AnySet.Figures := AnySet.figures_of RimeCapped.Any.Main.rows.1 RimeCapped.Any.Main.figures
/-- Lemma 2 for a piece. -/
theorem pieceLemma : PieceLemma := RimeEarned.pieceLemma
/-- Lemma 2 for rests. -/
theorem restLemma : RestLemma := RimeEarned.restLemma
/-- Theorem 1 for one signer set with no key check. -/
theorem noCheck : NoCheck := noCheck_of unforgeable
/-- Theorem 1 for any signer set with no key check. -/
theorem noCheckAny : AnySet.NoCheck := AnySet.noCheck_of toCountsAny RimeCapped.Any.Main.unforgeable RimeCapped.Any.Main.unforgeableContinuous
end RimeEarned.Main

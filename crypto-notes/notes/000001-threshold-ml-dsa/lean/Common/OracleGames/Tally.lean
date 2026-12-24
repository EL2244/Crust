import Common.OracleGames.Proof.Tally
/-! # The counts of calls count the calls of runs -/
namespace Common
theorem countsAreCounters : Tally.Counters := Tally.counters
theorem hostCounts : Tally.Hosts := Tally.hosts
theorem coinCounts : Tally.Coins := Tally.coins
theorem smallCounts : Tally.Small := Tally.small
end Common

/-! Measured costs of the reductions. Written by tools/gen/steps.py; do not edit. -/
namespace Sylvanite.Par

/-- Steps of a test and of its verdict in omu.rs, without (with) tags, and for long strings. -/
abbrev stepsTest : Nat := 7267000
abbrev stepsTestT : Nat := 258750000
abbrev stepsLong : Nat := 7398000
abbrev stepsLongT : Nat := 263140000
abbrev stepsJudge : Nat := 68608
/-- The same in guess.rs. -/
abbrev stepsQuick : Nat := 20400000
abbrev stepsQuickT : Nat := 278000000
abbrev stepsQuickLong : Nat := 20600000
abbrev stepsQuickLongT : Nat := 281700000
/-- Bytes hashed, besides the inputs. -/
abbrev bytesTest : Nat := 88
abbrev bytesTags : Nat := 5200
abbrev bytesJudge : Nat := 179
abbrev bytesQuick : Nat := 267
/-- Steps of a test with its hash calls. -/
abbrev rateTest : Nat := 8300000
abbrev rateTestT : Nat := 275000000
abbrev rateLong : Nat := 3520000000
/-- The prices of Spec/Cost/Sharp, in units of 2^25 (2^26) steps. -/
abbrev priceTest : Nat := 3
abbrev priceTestT : Nat := 10

end Sylvanite.Par

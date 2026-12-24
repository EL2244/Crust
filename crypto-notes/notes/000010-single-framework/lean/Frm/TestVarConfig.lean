import Frm.ArrTest
/-! Tests of the conditions on configurations, at the bounds of each inequality and for every pairing of variant and layer. -/
namespace Frm.Test.Config
open Frm.Arr

def bare : Cls := ⟨false, false, false, false, false, false⟩
def rich : Cls := ⟨true, true, true, true, true, true⟩
def echo : Arr := { cls := bare, form := .echo, eng := .tags, N := 6, T := 4, deg := 2, f := 1, e := 0, m := 5 }
def macs : Arr := { echo with cls := { bare with vectorSpace := true }, eng := .macs 1 0, T := 3, f := 2 }
def late : Arr := { echo with cls := { bare with once := true }, form := .late, e := 1 }
def quorum : Arr := { late with form := .quorum 4, eng := .quorumTags, T := 5 }
def sum : Arr := { macs with cls := { bare with once := true, depthOne := true, finiteValues := true }, form := .sum, eng := .pads }
def gated : Arr := { echo with cls := { bare with once := true, masked := true, finiteValues := true }, form := .gated, eng := .covers, T := 5 }

/-- Valid configurations. -/
def good : List Arr :=
  [echo, { echo with f := 2, T := 5 }, { echo with m := 4 }, { echo with m := 6 }, { echo with cls := rich, m := 6, f := 2, T := 5, N := 9 },
   { echo with cls := rich, m := 9, N := 9 }, macs, { macs with T := 4 }, { macs with form := .late, e := 6 }, late,
   { late with cls := bare, e := 6 }, { late with e := 0 }, quorum, { quorum with cls := bare, e := 6 }, { quorum with form := .quorum 5, e := 3 },
   { quorum with output := true }, { quorum with output := true, T := 6, m := 6, e := 0 }, sum, { sum with T := 4 },
   { sum with cls := rich, m := 6 }, gated, { gated with T := 6, m := 6 }, { gated with f := 2, m := 9, N := 9 }]
/-- Each fails one condition on which the realization rests. -/
def weak : List Arr :=
  [{ echo with T := 3 }, { echo with f := 3, T := 6, m := 6 }, { echo with cls := rich, eng := .quorumTags }, { echo with cls := rich, eng := .pads },
   { echo with cls := rich, eng := .covers, T := 5 }, { macs with T := 2 }, { macs with cls := { rich with vectorSpace := false } },
   { macs with f := 3 }, { late with e := 2 }, { late with m := 6 }, { late with cls := bare, T := 3 }, { late with eng := .quorumTags },
   { late with cls := rich, eng := .macs 1 0, f := 2 }, { late with cls := rich, eng := .pads }, { quorum with e := 2 }, { quorum with m := 6 },
   { quorum with cls := bare, form := .quorum 3 }, { quorum with eng := .tags }, { quorum with cls := rich, eng := .macs 1 0 },
   { quorum with cls := bare, form := .quorum 5, f := 3, deg := 1 }, { sum with T := 2 }, { sum with f := 3 },
   { sum with cls := { rich with once := false } }, { sum with cls := { rich with finiteValues := false } }, { sum with eng := .tags, T := 5 },
   { sum with cls := rich, eng := .covers, T := 5 }, { sum with cls := rich, eng := .macs 1 0 }, { gated with f := 3 },
   { gated with cls := { rich with once := false } }, { gated with cls := { rich with finiteValues := false } },
   { gated with cls := { rich with masked := false } }, { gated with cls := rich, eng := .pads }, { gated with cls := rich, eng := .tags }]
/-- Each fails one of the other conditions. -/
def odd : List Arr :=
  [{ echo with m := 3 }, { echo with m := 7 }, { echo with e := 1 }, { macs with eng := .macs 0 1 }, { macs with eng := .macs 0 1, form := .late },
   { late with cls := bare, e := 7 }, { quorum with form := .quorum 6 }, { sum with cls := { rich with depthOne := false } }, { sum with e := 1 },
   { gated with T := 4 }, { gated with deg := 3, T := 6, m := 6 }, { gated with e := 1 }]
/-- Each asks for output to honest members and has no quorums of v with v + f ≤ T. -/
def flagged : List Arr :=
  [{ echo with output := true }, { late with output := true }, { quorum with form := .quorum 5, output := true }, { sum with output := true },
   { gated with output := true }]

/-- The test accepts the valid configurations and no others. -/
theorem valid_table : good.all (·.valid) = true ∧ (weak ++ odd ++ flagged).all (!·.valid) = true := by decide

/-- The conditions for security refuse exactly the weak configurations. -/
theorem secure_table : (∀ a ∈ good ++ odd ++ flagged, a.Secure) ∧ ∀ a ∈ weak, ¬ a.Secure := by
  simp [good, weak, odd, flagged, echo, macs, late, quorum, sum, gated, bare, rich, Arr.Secure, Arr.Opens, Arr.Count]

/-- The other conditions refuse exactly the odd and the flagged configurations. -/
theorem rest_table : (∀ a ∈ good ++ weak, a.Rest) ∧ ∀ a ∈ odd ++ flagged, ¬ a.Rest := by
  simp [good, weak, odd, flagged, echo, macs, late, quorum, sum, gated, bare, rich, Arr.Rest]

/-- The definition does not read the flag output. -/
theorem defined_table : (∀ a ∈ good ++ flagged, a.Defined) ∧ ∀ a ∈ weak ++ odd, ¬ a.Defined := by
  have e (a : Arr) : a.Defined ↔ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
  simp [e, good, weak, odd, flagged, echo, macs, late, quorum, sum, gated, bare, rich]

/-- Adaptive corruption needs a valid configuration with echo, Shamir openings, computable preimages and 2 deg + 1 ≤ T. -/
theorem adaptive_table :
    let a : Arr := { echo with cls := { bare with solvable := true }, T := 5 }
    [a, { a with T := 6, m := 6 }, { a with T := 4 }, { a with m := 4 }, { a with form := .late }, { a with cls := rich, eng := .macs 1 0 },
      { a with cls := { rich with solvable := false } }, { a with deg := 3, T := 6, m := 6 }].map (·.validAdaptive) =
      [true, true, false, false, false, false, false, false] := by decide

/-- A configuration has the features of its class and its layer, and resets if some party can be reset. -/
theorem features : echo.has = [.reusable, .opens] ∧ late.has = [.once, .opens, .resets] ∧ macs.has = [.reusable, .vectorSpace, .opens] ∧
    gated.has = [.once, .masked, .finiteValues, .claims] ∧ rich.is .opens = false ∧ bare.is .resets = false ∧
    Eng.numbers { echo with T := 9 } .quorumTags = false := by decide

end Frm.Test.Config

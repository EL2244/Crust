import Selection.Proof.Count.Main
/-! The three trees, for the count of index vectors with long openings. -/
namespace Selection.MqomOne
open Count

def fastPlan : Plan :=
  .node 0 (.node 1 (.node 2 (.node 3 (.deep 9 15) (.flat 8 0)) (.flat 9 1)) (.flat 10 3)) (.flat 11 7)
def shortPlan : Plan := .node 0 (.deep 14 8) (.flat 13 0)
def shorterPlan : Plan := .node 0 (.node 1 (.deep 15 2) (.flat 14 0)) (.flat 15 4)

noncomputable def fastPart : Nat → Nat := K.sumAt (K.term 16 (2 ^ 168 + 3) 274 (24 - 12) 12 fastPlan) 11 65
noncomputable def shortPart : Nat → Nat := K.sumAt (K.term 11 (2 ^ 157 + 3) 158 (24 - 14) 14 shortPlan) 9 9
noncomputable def shorterPart : Nat → Nat := K.sumAt (K.term 9 (2 ^ 157 + 3) 202 (32 - 16) 16 shorterPlan) 8 5

theorem fast_fits : fastPlan.fits 4352 17 12 0 1 ∧ fastPlan.small 17 12 := by decide +kernel
theorem short_fits : shortPlan.fits 24576 12 14 0 1 ∧ shortPlan.small 12 14 := by decide +kernel
theorem shorter_fits : shorterPlan.fits 81920 10 16 0 1 ∧ shorterPlan.small 10 16 := by decide +kernel

theorem fast_crude : count 17 274 (shapes 4352 24 0 1) ≤ 2 ^ 163 :=
  count_crude (y := 18 / 25) fast_fits.1 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem short_crude : count 12 158 (shapes 24576 24 0 1) ≤ 2 ^ 153 :=
  count_crude (y := 57 / 100) short_fits.1 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem shorter_crude : count 10 202 (shapes 81920 32 0 1) ≤ 2 ^ 153 :=
  count_crude (y := 16 / 25) shorter_fits.1 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Selection.MqomOne

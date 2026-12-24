import Selection.Proof.Count.Main
/-! The three trees for counting index vectors with long openings, one each for the fast set with grinding by the cipher,
the short sets, and the fast set with grinding by hashing. -/
namespace Selection.Sdith
open Count

def fastPlan : Plan :=
  .node 0 (.node 1 (.node 2 (.node 3 (.deep 8 16) (.flat 7 0)) (.flat 8 9)) (.flat 9 10)) (.flat 10 12)
def shortPlan : Plan := .node 0 (.node 1 (.deep 13 10) (.node 2 (.deep 12 7) (.flat 11 0))) (.flat 13 2)
def hashPlan : Plan := .node 0 (.node 1 (.node 2 (.deep 9 10) (.flat 8 0)) (.flat 9 4)) (.flat 10 12)

noncomputable def fastPart : Nat → Nat := K.sumAt (K.term 16 (2 ^ 152 + 3) 292 (24 - 11) 11 fastPlan) 11 65
noncomputable def shortPart : Nat → Nat := K.sumAt (K.term 10 (2 ^ 145 + 3) 212 (30 - 14) 14 shortPlan) 10 3
noncomputable def hashPart : Nat → Nat := K.sumAt (K.term 17 (2 ^ 159 + 3) 327 (25 - 11) 11 hashPlan) 11 129

theorem fast_fits : fastPlan.fits 2176 17 11 0 1 ∧ fastPlan.small 17 11 := by decide +kernel
theorem short_fits : shortPlan.fits 22528 11 14 0 1 ∧ shortPlan.small 11 14 := by decide +kernel
theorem hash_fits : hashPlan.fits 2304 18 11 0 1 ∧ hashPlan.small 18 11 := by decide +kernel

theorem fast_crude : count 17 292 (shapes 2176 24 0 1) ≤ 2 ^ 147 :=
  count_crude (y := 3 / 4) fast_fits.1 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem short_crude : count 11 212 (shapes 22528 30 0 1) ≤ 2 ^ 141 :=
  count_crude (y := 2 / 3) short_fits.1 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem hash_crude : count 18 327 (shapes 2304 25 0 1) ≤ 2 ^ 154 :=
  count_crude (y := 39 / 50) hash_fits.1 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Selection.Sdith

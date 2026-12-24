import LedgerRules.WeightDegrees
import LedgerRules.WeightSliceQ0
import LedgerRules.WeightSliceQ1
import LedgerRules.WeightSliceQ2
import LedgerRules.WeightSliceQ3
import LedgerRules.WeightSliceQ4
import LedgerRules.WeightSliceQ5
import LedgerRules.WeightSliceQ6
import LedgerRules.WeightSliceQ7
import LedgerRules.WeightSliceL0
import LedgerRules.WeightSliceL1
import LedgerRules.WeightSliceL2
import LedgerRules.WeightSliceL3
import LedgerRules.ScheduleTestHolds
import LedgerRules.OmTestChainId
import LedgerRules.PinnedChildStep
/-! The two tests of the history proof's verifier that read no circuit file, okAll and omOk, hold for every chain id. -/
namespace CompiledCircuits.HiddenChild
open WeightIdentity
theorem omOk_zero : OmPolyForm.omOk (pinned [0, 0, 0, 0]) = true := omOk_slices
  (fun t a u b => by interval_cases t <;> interval_cases u; exacts [slice_0_0, slice_0_1, slice_0_2, slice_0_3, slice_0_4, slice_1_0, slice_1_1, slice_1_2, slice_1_3, slice_1_4, slice_2_0, slice_2_1, slice_2_2, slice_2_3, slice_2_4, slice_3_0, slice_3_1, slice_3_2, slice_3_3, slice_3_4, slice_4_0, slice_4_1, slice_4_2, slice_4_3, slice_4_4, slice_5_0, slice_5_1, slice_5_2, slice_5_3, slice_5_4, slice_6_0, slice_6_1, slice_6_2, slice_6_3, slice_6_4, slice_7_0, slice_7_1, slice_7_2, slice_7_3, slice_7_4])
  fun t a b => by interval_cases t; exacts [slice_8_5, slice_9_5, slice_10_5, slice_11_5, slice_12_5, slice_13_5, slice_14_5, slice_15_5, slice_16_5, slice_17_5, slice_18_5, slice_19_5, slice_20_5, slice_21_5, slice_22_5, slice_23_5, slice_24_5]
theorem okAll_chid (pk) : okAll (chid pk) = true := okAll_true ..
theorem omOk_true (pk) : OmPolyForm.omOk (SP pk) = true := (OmPolyForm.omOk_chainId ..).trans omOk_zero
#print axioms okAll_chid
#print axioms omOk_true
end CompiledCircuits.HiddenChild

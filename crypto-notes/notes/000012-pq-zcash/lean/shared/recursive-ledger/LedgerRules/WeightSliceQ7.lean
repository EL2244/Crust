import LedgerRules.WeightSliceEval
/-! Slices of the identity of weights, evaluated by the kernel one at a time. -/
set_option Elab.async false
set_option maxRecDepth 100000
namespace CompiledCircuits.WeightIdentity
theorem slice_7_0 : Slice 7 0 := SliceEval.slice (by decide +kernel)
theorem slice_7_1 : Slice 7 1 := SliceEval.slice (by decide +kernel)
theorem slice_7_2 : Slice 7 2 := SliceEval.slice (by decide +kernel)
theorem slice_7_3 : Slice 7 3 := SliceEval.slice (by decide +kernel)
theorem slice_7_4 : Slice 7 4 := SliceEval.slice (by decide +kernel)
end CompiledCircuits.WeightIdentity

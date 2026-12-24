import LedgerRules.WeightSliceEval
/-! Slices of the identity of weights, evaluated by the kernel one at a time. -/
set_option Elab.async false
set_option maxRecDepth 100000
namespace CompiledCircuits.WeightIdentity
theorem slice_8_5 : Slice 8 5 := SliceEval.slice (by decide +kernel)
theorem slice_9_5 : Slice 9 5 := SliceEval.slice (by decide +kernel)
theorem slice_10_5 : Slice 10 5 := SliceEval.slice (by decide +kernel)
theorem slice_11_5 : Slice 11 5 := SliceEval.slice (by decide +kernel)
end CompiledCircuits.WeightIdentity

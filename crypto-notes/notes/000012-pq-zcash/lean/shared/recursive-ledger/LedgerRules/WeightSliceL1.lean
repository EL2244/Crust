import LedgerRules.WeightSliceEval
/-! Slices of the identity of weights, evaluated by the kernel one at a time. -/
set_option Elab.async false
set_option maxRecDepth 100000
namespace CompiledCircuits.WeightIdentity
theorem slice_12_5 : Slice 12 5 := SliceEval.slice (by decide +kernel)
theorem slice_13_5 : Slice 13 5 := SliceEval.slice (by decide +kernel)
theorem slice_14_5 : Slice 14 5 := SliceEval.slice (by decide +kernel)
theorem slice_15_5 : Slice 15 5 := SliceEval.slice (by decide +kernel)
end CompiledCircuits.WeightIdentity

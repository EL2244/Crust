import LedgerRules.WeightSliceEval
/-! Slices of the identity of weights, evaluated by the kernel one at a time. -/
set_option Elab.async false
set_option maxRecDepth 100000
namespace CompiledCircuits.WeightIdentity
theorem slice_5_0 : Slice 5 0 := SliceEval.slice (by decide +kernel)
theorem slice_5_1 : Slice 5 1 := SliceEval.slice (by decide +kernel)
theorem slice_5_2 : Slice 5 2 := SliceEval.slice (by decide +kernel)
theorem slice_5_3 : Slice 5 3 := SliceEval.slice (by decide +kernel)
theorem slice_5_4 : Slice 5 4 := SliceEval.slice (by decide +kernel)
end CompiledCircuits.WeightIdentity

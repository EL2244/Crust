import LedgerRules.WeightSliceEval
/-! Slices of the identity of weights, evaluated by the kernel one at a time. -/
set_option Elab.async false
set_option maxRecDepth 100000
namespace CompiledCircuits.WeightIdentity
theorem slice_3_0 : Slice 3 0 := SliceEval.slice (by decide +kernel)
theorem slice_3_1 : Slice 3 1 := SliceEval.slice (by decide +kernel)
theorem slice_3_2 : Slice 3 2 := SliceEval.slice (by decide +kernel)
theorem slice_3_3 : Slice 3 3 := SliceEval.slice (by decide +kernel)
theorem slice_3_4 : Slice 3 4 := SliceEval.slice (by decide +kernel)
end CompiledCircuits.WeightIdentity

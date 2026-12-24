import LedgerRules.WeightSliceEval
/-! Slices of the identity of weights, evaluated by the kernel one at a time. -/
set_option Elab.async false
set_option maxRecDepth 100000
namespace CompiledCircuits.WeightIdentity
theorem slice_2_0 : Slice 2 0 := SliceEval.slice (by decide +kernel)
theorem slice_2_1 : Slice 2 1 := SliceEval.slice (by decide +kernel)
theorem slice_2_2 : Slice 2 2 := SliceEval.slice (by decide +kernel)
theorem slice_2_3 : Slice 2 3 := SliceEval.slice (by decide +kernel)
theorem slice_2_4 : Slice 2 4 := SliceEval.slice (by decide +kernel)
end CompiledCircuits.WeightIdentity

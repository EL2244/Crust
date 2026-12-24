import LedgerRules.WeightSliceEval
/-! Slices of the identity of weights, evaluated by the kernel one at a time. -/
set_option Elab.async false
set_option maxRecDepth 100000
namespace CompiledCircuits.WeightIdentity
theorem slice_1_0 : Slice 1 0 := SliceEval.slice (by decide +kernel)
theorem slice_1_1 : Slice 1 1 := SliceEval.slice (by decide +kernel)
theorem slice_1_2 : Slice 1 2 := SliceEval.slice (by decide +kernel)
theorem slice_1_3 : Slice 1 3 := SliceEval.slice (by decide +kernel)
theorem slice_1_4 : Slice 1 4 := SliceEval.slice (by decide +kernel)
end CompiledCircuits.WeightIdentity

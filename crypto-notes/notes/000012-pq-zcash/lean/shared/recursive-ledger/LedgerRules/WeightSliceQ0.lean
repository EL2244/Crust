import LedgerRules.WeightSliceEval
/-! Slices of the identity of weights, evaluated by the kernel one at a time. -/
set_option Elab.async false
set_option maxRecDepth 100000
namespace CompiledCircuits.WeightIdentity
theorem slice_0_0 : Slice 0 0 := SliceEval.slice (by decide +kernel)
theorem slice_0_1 : Slice 0 1 := SliceEval.slice (by decide +kernel)
theorem slice_0_2 : Slice 0 2 := SliceEval.slice (by decide +kernel)
theorem slice_0_3 : Slice 0 3 := SliceEval.slice (by decide +kernel)
theorem slice_0_4 : Slice 0 4 := SliceEval.slice (by decide +kernel)
end CompiledCircuits.WeightIdentity

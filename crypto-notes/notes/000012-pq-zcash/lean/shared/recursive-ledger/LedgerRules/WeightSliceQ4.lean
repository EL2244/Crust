import LedgerRules.WeightSliceEval
/-! Slices of the identity of weights, evaluated by the kernel one at a time. -/
set_option Elab.async false
set_option maxRecDepth 100000
namespace CompiledCircuits.WeightIdentity
theorem slice_4_0 : Slice 4 0 := SliceEval.slice (by decide +kernel)
theorem slice_4_1 : Slice 4 1 := SliceEval.slice (by decide +kernel)
theorem slice_4_2 : Slice 4 2 := SliceEval.slice (by decide +kernel)
theorem slice_4_3 : Slice 4 3 := SliceEval.slice (by decide +kernel)
theorem slice_4_4 : Slice 4 4 := SliceEval.slice (by decide +kernel)
end CompiledCircuits.WeightIdentity

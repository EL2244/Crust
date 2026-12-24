import LedgerRules.WeightSliceEval
/-! Slices of the identity of weights, evaluated by the kernel one at a time. -/
set_option Elab.async false
set_option maxRecDepth 100000
namespace CompiledCircuits.WeightIdentity
theorem slice_6_0 : Slice 6 0 := SliceEval.slice (by decide +kernel)
theorem slice_6_1 : Slice 6 1 := SliceEval.slice (by decide +kernel)
theorem slice_6_2 : Slice 6 2 := SliceEval.slice (by decide +kernel)
theorem slice_6_3 : Slice 6 3 := SliceEval.slice (by decide +kernel)
theorem slice_6_4 : Slice 6 4 := SliceEval.slice (by decide +kernel)
end CompiledCircuits.WeightIdentity

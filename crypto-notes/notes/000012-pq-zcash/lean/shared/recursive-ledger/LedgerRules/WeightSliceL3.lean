import LedgerRules.WeightSliceEval
/-! Slices of the identity of weights, evaluated by the kernel one at a time. -/
set_option Elab.async false
set_option maxRecDepth 100000
namespace CompiledCircuits.WeightIdentity
theorem slice_20_5 : Slice 20 5 := SliceEval.slice (by decide +kernel)
theorem slice_21_5 : Slice 21 5 := SliceEval.slice (by decide +kernel)
theorem slice_22_5 : Slice 22 5 := SliceEval.slice (by decide +kernel)
theorem slice_23_5 : Slice 23 5 := SliceEval.slice (by decide +kernel)
theorem slice_24_5 : Slice 24 5 := SliceEval.slice (by decide +kernel)
end CompiledCircuits.WeightIdentity

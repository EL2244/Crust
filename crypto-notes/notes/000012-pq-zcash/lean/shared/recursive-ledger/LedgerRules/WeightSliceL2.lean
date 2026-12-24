import LedgerRules.WeightSliceEval
/-! Slices of the identity of weights, evaluated by the kernel one at a time. -/
set_option Elab.async false
set_option maxRecDepth 100000
namespace CompiledCircuits.WeightIdentity
theorem slice_16_5 : Slice 16 5 := SliceEval.slice (by decide +kernel)
theorem slice_17_5 : Slice 17 5 := SliceEval.slice (by decide +kernel)
theorem slice_18_5 : Slice 18 5 := SliceEval.slice (by decide +kernel)
theorem slice_19_5 : Slice 19 5 := SliceEval.slice (by decide +kernel)
end CompiledCircuits.WeightIdentity

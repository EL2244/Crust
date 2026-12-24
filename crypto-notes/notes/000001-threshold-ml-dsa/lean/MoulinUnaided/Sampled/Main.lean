import MoulinUnaided.Proof.Sampled.Top
import MoulinUnaided.Main
/-! # The theorems on the sampler of the wide masks and on the range of the claims -/
namespace MoulinUnaided

theorem sampler_cost : SamplerCost := Sampled.samplerCost
theorem sampled_composes : SampledComposes := fun h => Sampled.secure_of sampler_cost (composes h)
theorem sampler_differs : SamplerDiffers := Sampled.samplerDiffers
theorem added_in_range : SmallInRange := Sampled.smallInRange
theorem range_needed : RangeNeeded := Sampled.rangeNeeded
end MoulinUnaided

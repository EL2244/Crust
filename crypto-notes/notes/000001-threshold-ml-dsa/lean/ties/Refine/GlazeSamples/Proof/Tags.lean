import Refine.GlazeSamples.Proof.Tags.Round
import Refine.GlazeSamples.Proof.Tags.Keys
import Refine.GlazeSamples.Proof.Tags.Sums
import Refine.GlazeSamples.Proof.Tags.Joins
import Refine.GlazeSamples.Proof.Tags.Clears
/-! # Counters, tags, keys, sums and joins -/
namespace Refine.GlazeSamples.Tags

theorem claim : Claim :=
  ⟨fun _ _ _ _ L => ⟨rounded_spec L, keyed_spec L, sums_spec L, expected_spec L⟩, joins, clears, rounds, passes⟩

end Refine.GlazeSamples.Tags

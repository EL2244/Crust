import Moulin.Proof.StreamsTop
import Moulin.Proof.StreamsIdeal
/-! # The theorems on the mask streams and the gate of the three-round form -/
namespace Moulin

theorem streams_sealed : Streams.Sealed := Streams.sealed
theorem streams_figure : Streams.Figure := Streams.figure
theorem streams_hidden : Streams.Hidden := Streams.hidden
theorem streams_one_output : Streams.OneOutput := Streams.oneOutput

end Moulin

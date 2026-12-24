import Refine.MoulinUnaided.Guards.StreamsProof
/-! # The theorems on the tests and pads of the sessions on bytes -/
namespace Refine.MoulinUnaided.Guards.Main

theorem hears : Wire.Hears := Wire.Guards.hears
theorem stops : Wire.Stops := Wire.Guards.stops
theorem in_order : Wire.InOrder := Wire.Guards.inOrder
theorem plays_request : Wire.PlaysRequest := Wire.Guards.playsRequest
theorem names : Wire.Streams.Names := Wire.Streams.names
theorem pads : Wire.Streams.Pads := Wire.Streams.pads
theorem draws : Wire.Streams.Draws := Wire.Streams.draws
end Refine.MoulinUnaided.Guards.Main

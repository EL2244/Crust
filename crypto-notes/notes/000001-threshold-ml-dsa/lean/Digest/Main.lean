import Digest.Family.Proof.Decode
import Digest.Family.Proof.Formats
import Digest.Family.Proof.Hiding
import Digest.Family.Proof.Members
import Digest.Proof.Decode
import Digest.Proof.Hiding
import Digest.Proof.Pack
import Digest.Proof.Plant
import Digest.Proof.RingTail
import Digest.Proof.Round
import Digest.Proof.Short
import Digest.Proof.World

/-! # The extractable digest: the theorems -/

namespace Digest.Main

theorem decoding : Decoding := Digest.decoding
theorem planting : Planting := Digest.planting
theorem rarelyShort : RarelyShort := Digest.rarelyShort
theorem hides : Hiding := Digest.hides
theorem worldTrapdoor : WorldTrapdoor := Digest.worldTrapdoor
theorem rounding : Rounding := Digest.rounding
theorem packing : Packing := Digest.packing

theorem familyDecoding (p : Family.Params) : Family.Decoding p := Family.decoding p
theorem familyDecodingNarrow (p : Family.Params) : Family.DecodingNarrow p := Family.decodingNarrow p
theorem familyHides (p : Family.Params) : Family.Hiding p := Family.hides p
theorem familyHidesMarked (p : Family.Params) : Family.HidingMarked p := Family.hidesMarked p
theorem familyWorldTrapdoor (p : Family.Params) : Family.WorldTrapdoor p := Family.worldTrapdoor p
theorem members : Family.Members := Family.members
theorem ringDecodes : Family.RingDecodes := Family.ringDecodes
theorem shownDecodes : Family.ShownDecodes := Family.shownDecodes
theorem ringStreams : Family.Streams := Family.streams
theorem ringInterleaving : Family.Interleaving := Family.interleaving
theorem ringRounding : Family.Rounding := Family.rounding
theorem moduleAgrees : Family.ModuleAgrees := Family.moduleAgrees

end Digest.Main

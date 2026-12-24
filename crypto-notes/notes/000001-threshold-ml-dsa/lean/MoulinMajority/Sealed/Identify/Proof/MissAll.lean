import MoulinMajority.Sealed.Identify.Proof.MissTop
import MoulinMajority.Sealed.Identify.Proof.MissFrom
import MoulinMajority.Sealed.Identify.Proof.MissRecord
import MoulinMajority.Sealed.Identify.Proof.MissVis
import MoulinMajority.Sealed.Identify.Proof.MissWeights
import MoulinMajority.Sealed.Identify.Proof.MissPresent
/-! # The bound on misses over ideal channels -/
namespace MoulinMajority.Sealed.Identify
theorem missBelow : MissBelow := Miss.missBelow_of Miss.records Miss.toVis Miss.taggedFail Miss.presents Miss.fromVis
end MoulinMajority.Sealed.Identify

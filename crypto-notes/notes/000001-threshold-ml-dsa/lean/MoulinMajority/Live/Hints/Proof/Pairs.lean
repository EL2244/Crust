import MoulinMajority.Live.Hints.Proof.PairsJoin
import MoulinMajority.Live.Hints.Proof.PairsOne
import MoulinMajority.Live.Hints.Proof.PairsMoment
import MoulinMajority.Live.Hints.Proof.PairsNumbers
import MoulinMajority.Live.Hints.Proof.PairsFlat
/-! # Two low offsets are rare, for all but a small share of matrices -/
namespace MoulinMajority.Live.Hints
theorem pairs : Pairs 1257600 0.00013 := pairs_from onePair moment correlation flatness
end MoulinMajority.Live.Hints

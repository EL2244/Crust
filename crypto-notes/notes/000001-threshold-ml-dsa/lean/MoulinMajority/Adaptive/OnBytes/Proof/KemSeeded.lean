import MoulinMajority.Adaptive.OnBytes.Proof.KemSeedJoin
import MoulinMajority.Adaptive.OnBytes.Proof.KemSeedReal
import MoulinMajority.Adaptive.OnBytes.Proof.KemSeedEarly
import MoulinMajority.Adaptive.OnBytes.Proof.KemSeedMid
import MoulinMajority.Adaptive.OnBytes.Proof.KemSeedHeads
import MoulinMajority.Adaptive.OnBytes.Proof.KemSeedFresh
/-! # The step Seeded -/
namespace MoulinMajority.Adaptive.OnBytes.Linking
theorem seeded : Seeded := KemSeed.seeded_of KemSeed.realEarly KemSeed.earlyKeys KemSeed.keysMid KemSeed.midLate KemSeed.lateFresh
end MoulinMajority.Adaptive.OnBytes.Linking

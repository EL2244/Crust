import MoulinHelped.Adaptive.OnBytes.Proof.KemSeedJoin
import MoulinHelped.Adaptive.OnBytes.Proof.KemSeedReal
import MoulinHelped.Adaptive.OnBytes.Proof.KemSeedEarly
import MoulinHelped.Adaptive.OnBytes.Proof.KemSeedMid
import MoulinHelped.Adaptive.OnBytes.Proof.KemSeedHeads
import MoulinHelped.Adaptive.OnBytes.Proof.KemSeedFresh
/-! # The step Seeded -/
namespace MoulinHelped.Adaptive.OnBytes.Linking
theorem seeded : Seeded := KemSeed.seeded_of KemSeed.realEarly KemSeed.earlyKeys KemSeed.keysMid KemSeed.midLate KemSeed.lateFresh
end MoulinHelped.Adaptive.OnBytes.Linking

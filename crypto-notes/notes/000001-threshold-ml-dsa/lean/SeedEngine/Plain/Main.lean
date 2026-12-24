import SeedEngine.Proof.PlainWires
import SeedEngine.Proof.PlainRules
import SeedEngine.Proof.PlainCovered
import SeedEngine.Proof.PlainSeparates
import SeedEngine.Proof.Game.MendShields
import SeedEngine.Proof.Game.MendSampler

/-! # The engine on seeds: programs that meet the rules on masks, and layouts of rows -/
namespace SeedEngine

theorem wireLaws : WireLaws := Proof.Plain.wireLaws
theorem plainRules : PlainRules := Proof.Plain.plainRules
theorem noMasks : NoMasks := Proof.Plain.noMasks
theorem wiredDrops : WiredDrops := Proof.Plain.wiredDrops
theorem coveredCancels : CoveredCancels := Proof.Plain.coveredCancels
theorem pairsSeparate : PairsSeparate := Proof.Plain.pairsSeparate
theorem basesSeparate : BasesSeparate := Proof.Plain.basesSeparate
theorem looseShields : LooseShields := Proof.Plain.looseShields
theorem wiredShields : WiredShields := Proof.Plain.wiredShields
theorem sameWorld : SameWorld := Proof.Sampler.sameWorld
theorem samplerLaw : SamplerLaw := Proof.Sampler.samplerLaw
theorem realizesSampled : RealizesSampled := Proof.Sampler.realizesSampled

end SeedEngine

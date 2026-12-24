import Selection.Proof.Ratio.Lazy
import Selection.Proof.Uniform.AlgebraStreams
import Selection.Proof.Uniform.AlgebraGames
import Selection.Proof.Uniform.GamesInstances
import Selection.Proof.Uniform.GamesCalls
/-! Keys of `Gen` and uniform instances. -/
namespace Selection.Mqom.Uniform

theorem uniformInstances : UniformInstances :=
  uniformInstances_of Ratio.uniformStreams streamsUniform packedValues packInjective pointUniform

theorem uniformGames : UniformGames := fun P H =>
  ⟨pgow_blind pointUniform P H, mq_none P H, mq_fixed H, mq_search H⟩

end Selection.Mqom.Uniform

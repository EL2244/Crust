import Refine.SeedEngineFirm.Witness.Keys.Named
/-! # The witnesses on keys, crews, rosters and certificates -/
namespace Refine.SeedEngineFirm.Proof
open Met
theorem crewsMet : CrewsMet := Met.Keys.crewsMet
theorem signingMet : SigningMet := Met.Keys.signingMet
theorem certificatesMet : CertificatesMet := Met.Keys.certificatesMet
end Refine.SeedEngineFirm.Proof

import Glaze.Families.Proof.Mass
import Glaze.Families.Proof.Top
import Glaze.Families.Proof.Figures
/-! # Glaze on a lasting key against quantum queries, families of known columns: the theorems -/
namespace Glaze.Families.Main

/-- The mass of a history, against the game that draws no digit on a family. -/
theorem mass : MassClaim := massClaim
/-- The bound from the rule Search. -/
theorem family : FamilyClaim := familyClaim
/-- The bound for quantum and for classical players. -/
theorem quantum : QuantumClaim := quantumClaim
/-- The figures for 31 columns of 11 bits. -/
theorem figures : Figures := figuresClaim

end Glaze.Families.Main

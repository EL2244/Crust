import Adaptive.Tables.Proof.Top
import Adaptive.Tables.Proof.CellTop
import Adaptive.Tables.Proof.CellHybrid
import Adaptive.Tables.Proof.CellNamedTop
import Adaptive.Tables.Proof.PhaseTop
import Adaptive.Tables.Witness.Examples
import Adaptive.Tables.Witness.Named
/-! # Tables in place of encapsulated keys: the claims hold -/
namespace Adaptive.Tables
theorem main : Claim := ⟨tables, named, counts⟩
theorem weak : WClaim := ⟨wtie, wfinds_of Quantum.Weak.ends, wblind, wcounts, wone, wboth⟩
theorem weakNamed : NClaim := ⟨beside_one, ncounts, nsingle, nboth, nsizes, nwhole⟩
theorem cells : CClaim := ⟨ccounts, cone, cboth, chybrid, copens⟩
theorem cellsNamed : CNClaim := ⟨cncounts, cnone, cnboth⟩
theorem phases : PClaim := ⟨pcounts, pone, pboth, psizes⟩
theorem witnesses : Witness.Claim := Witness.witnesses
theorem namedWitnesses : Witness.Placed ∧ Witness.Read := ⟨Witness.placed, Witness.read⟩
end Adaptive.Tables

import Refine.Serac.Proof.Keygen.Program
import Refine.Serac.Proof.Keygen.Finish
import Refine.Serac.Proof.Keygen.True
import Refine.Serac.Proof.Keygen.Maker
/-! # Key generation -/
namespace Refine.Serac.Proof

theorem keygenLaysOut_holds [serac.Ext] : Keygen.LaysOut := keygenLaysOut
theorem keygenStarts_holds [serac.Ext] : Keygen.Starts := keygenStarts
theorem keygenSteps_holds [serac.Ext] : Keygen.Steps := Keygen.steps
theorem keygenHosts_holds [serac.Ext] : Keygen.Hosts := keygenHosts
theorem keygenBegins_holds [serac.Ext] : Keygen.Begins := keygenBegins
theorem keygenEnds_holds [serac.Ext] : Keygen.Ends := keygenEnds
theorem trueValues_holds : Keygen.TrueValues := keygenTrueValues

end Refine.Serac.Proof

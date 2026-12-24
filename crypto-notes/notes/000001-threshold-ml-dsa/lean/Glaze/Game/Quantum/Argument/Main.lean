import Glaze.Game.Quantum.Proof.Argument.Agreed
import Glaze.Game.Quantum.Proof.Argument.Argues
import Glaze.Game.Quantum.Proof.Argument.Blinded
import Glaze.Game.Quantum.Proof.Argument.Board
import Glaze.Game.Quantum.Proof.Argument.Chain
import Glaze.Game.Quantum.Proof.Argument.Measure
import Glaze.Game.Quantum.Proof.Argument.Plant
import Glaze.Game.Quantum.Proof.Argument.Probes
import Glaze.Game.Quantum.Proof.Argument.Routed
import Glaze.Game.Quantum.Proof.Argument.Salted
import Glaze.Game.Quantum.Proof.Argument.Sizes
import Glaze.Game.Quantum.Proof.Argument.Stores
import Glaze.Game.Quantum.Proof.Argument.Toil
/-! # Glaze's argument against calls in superposition: the theorems -/
namespace Glaze.Game.Quantum
theorem lemmaP : LemmaP := Argument.lemmaP_of Argument.routed Argument.salted Argument.blinded Argument.planted Argument.toiled Argument.measured
  Argument.agreed Argument.boarded
theorem argues : Argues := Argument.argues_of lemmaP
theorem measures : Measures := Argument.measures
theorem stores : Stores := Argument.stores
theorem argumentSizes : ArgumentSizes := Argument.argumentSizes
theorem void : Void := Argument.voids
end Glaze.Game.Quantum

import Graupel.Flat.Proof.Agree.All
import Graupel.Flat.Proof.Costs.All
import Graupel.Flat.Proof.Ending.All
import Graupel.Flat.Proof.False.All
import Graupel.Flat.Proof.Fit.All
import Graupel.Flat.Proof.Floods.All
import Graupel.Flat.Proof.Fresh.All
import Graupel.Flat.Proof.Keys.All
import Graupel.Flat.Proof.Known.All
import Graupel.Flat.Proof.Last.All
import Graupel.Flat.Proof.Locks.All
import Graupel.Flat.Proof.Mirror.All
import Graupel.Flat.Proof.Order.All
import Graupel.Flat.Proof.Outer.All
import Graupel.Flat.Proof.Peeks.All
import Graupel.Flat.Proof.Rejects.All
import Graupel.Flat.Proof.Seals.All
import Graupel.Flat.Proof.Table.All
/-! # Flat Graupel: all hops hold -/
namespace Graupel.Flat
theorem hops : Hops :=
  ⟨outer, mus, mirrors, ordered, sealed, waits, agrees, drawn, through, costs, rare, fitted, asked, floods_hop, known,
    Signer.splice, Signer.spread, Signer.parts, Signer.rows, Signer.blocks, Signer.last, Signer.keyed, Signer.freshPoints,
    Signer.locks, Signer.unlock, Signer.peeks_holds, Signer.falseHop, Signer.earlyHop, Signer.rejects, Signer.ending⟩
end Graupel.Flat

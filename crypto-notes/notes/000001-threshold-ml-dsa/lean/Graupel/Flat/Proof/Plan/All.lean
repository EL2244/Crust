import Graupel.Flat.Proof.Plan.Order
import Graupel.Flat.Proof.Plan.Smudge
import Graupel.Flat.Statement.Costs
/-! # Flat Graupel: all hops give the claim -/
noncomputable section
namespace Graupel.Flat

structure Hops : Prop where
  (outer : Outer) (mus : Mus) (mirrors : Mirrors) (ordered : Ordered) (seals : Seals) (waits : Waits) (agrees : Agrees)
  (drawn : Drawn) (through : Through) (costs : Costs)
  (rare : Rare) (fitted : Fitted) (asked : Asked) (floods : Floods) (known : Known)
  (splice : Signer.Splice) (spread : Signer.Spread) (parts : Signer.Parts)
  (rows : Signer.Rows) (blocks : Signer.Blocks) (last : Signer.Last) (keyed : Signer.Keyed) (fresh : Signer.Fresh) (locks : Signer.Locks) (unlock : Signer.Unlock)
  (peeks : Signer.Peeks) (false : Signer.False) (early : Signer.Early) (rejects : Signer.Rejects) (ending : Signer.Ending)
def Joined : Prop := Hops → Unforgeable
end Graupel.Flat

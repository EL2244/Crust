import Sylvanite.Spec.Math.Quantum.ZkTwo
import Sylvanite.Spec.Math.Quantum.OmuDefs
import Sylvanite.Spec.Lemmas.Math.Nizk.ClientSuites
import Sylvanite.Spec.Lemmas.Math.Nizk.KeySuites
/-! The table of the zero witness with the masks that make a given projection, for simulators of the client proof. -/
open ENNReal
namespace Sylvanite.Nizk
open Quantum Suites Privacy

namespace ClientCfg
open Client Classical
variable {P : Params} {K : Type} [Field K] [Algebra (ZMod P.q) K] [Fintype K] (c : ClientCfg P K)
  {H : Hashes P}
/-- The table of the zero witness, with the masks that make the projection `z`. -/
noncomputable def fake (st : ClSt H × P.FullKey) (x : Raw c.B) (z : Fin (c.J₀ + c.J₁) → ZMod P.q) :
    c.Tab :=
  let y := z - (c.tail H).front.proj st x (c.tab (toWit 0) 0)
  c.tab (toWit 0) (fun r => (y (Fin.castAdd _ r)).val, fun r => (y (Fin.natAdd _ r)).val)

end ClientCfg

end Sylvanite.Nizk

import Sylvanite.Spec.Math.Cost.PubSim
import Sylvanite.Spec.Math.Cost.MidInst
import Sylvanite.Spec.Math.Protocol.Bytes.WireOmu
/-! Helpers for `publish`: the key proof system `pkIop` for a matrix, and the simulated view `pkView`. -/
open ENNReal
namespace Sylvanite.Cost
open Privacy Sylvanite.Comp Suite Nizk Consts

variable {P : Params} {C : Consts P} {k : KeyCfg P}
variable (C k) in
noncomputable abbrev pkIop (M : P.MatA) :=
  (k.tail C.hashes).iop.comap fun s : PubKey C.hashes => (s, M)

variable (C k) in
/-- The simulated view. -/
noncomputable def pkView (pk : PubKey C.hashes) (M : P.MatA) (z : Fin (k.J + 0) → ZMod P.q)
    (r : k.Coins) (xs : List (Raw k.B)) (S : List ℕ) :=
  (k.tail C.hashes).viewδ (pk, M) xs S z (fun j => (k.tail C.hashes).formT (pk, M)
    (xs.getD 1 default) ((k.tail C.hashes).chalβ xs j) z) 0 r

end Sylvanite.Cost

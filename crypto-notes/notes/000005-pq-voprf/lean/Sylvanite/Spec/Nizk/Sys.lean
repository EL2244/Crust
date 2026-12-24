import Sylvanite.Spec.Nizk.Iop
import Sylvanite.Spec.Protocol
/-!
An oracle proof as a proof system of the protocol: the statement is hashed, the context is not.
-/
namespace Sylvanite.Nizk
variable {St St' Ctx Tab Coins Msg Part Leaf X : Type}

/-- The same oracle proof, with statements read through `f`. -/
def Iop.comap (P : Iop St' Tab Coins Msg Part Leaf X) (f : St → St') :
    Iop St Tab Coins Msg Part Leaf X where
  logN := P.logN
  n := P.n
  maxNonce := P.maxNonce
  leaf st := P.leaf (f st)
  msg st := P.msg (f st)
  ok st := P.ok (f st)
  part := P.part
  derive st := P.derive (f st)
  final st := P.final (f st)
  grind := P.grind
  pos := P.pos

instance finAns {D : Type} [Fintype D] [Fintype X] (q : Q St Msg Leaf D) :
    Fintype (Ans St Msg Leaf D X q) := by cases q <;> infer_instance
instance neAns {D : Type} [Nonempty D] [Nonempty X] (q : Q St Msg Leaf D) :
    Nonempty (Ans St Msg Leaf D X q) := by cases q <;> infer_instance

/-- The proof system that commits to `tab st ctx w y` with uniform coins. -/
noncomputable def Iop.toSys (P : Iop (St × Ctx) Tab Coins Msg Part Leaf X) (D : Type)
    [Fintype D] [Inhabited D] [DecidableEq D] [Fintype X] [Nonempty X] [Fintype Coins]
    [Nonempty Coins] {Wit Mask : Type} (tab : St → Ctx → Wit → Mask → Tab) :
    ProofSys St Ctx Wit where
  Q := Q St Msg Leaf D
  Proof := Proof Msg Part D
  Mask := Mask
  R := Ans St Msg Leaf D X
  decQ := Classical.decEq _
  decP := Classical.decEq _
  prove st ctx w y := Comp.coin (PMF.uniformOfFintype Coins) >>= fun c =>
    (P.comap (·, ctx)).prove romOracle st (tab st ctx w y) c
  verify st ctx π :=
    if π.msgs.length = P.n then (P.comap (·, ctx)).verify romOracle st π else pure false

end Sylvanite.Nizk

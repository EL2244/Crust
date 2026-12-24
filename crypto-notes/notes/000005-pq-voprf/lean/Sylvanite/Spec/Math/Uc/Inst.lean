import Sylvanite.Spec.Lemmas.Math.Uc.DefsMore
import Sylvanite.Spec.Uc.Sylvanite
import Sylvanite.Spec.Final.RedEcho
import Sylvanite.Spec.Math.Final.Setting
/-! The proof's functions `aux` for Sylvanite. -/
namespace Sylvanite.Final.Uc
open Function (partialInv)
open Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  {Leak : Type} {Y : Parties C N Leak} {Good : P.PkWit → Prop}

variable {X : (typed W Y Good).ClientSim} (dev : X.Dev → P.F) (L : (typed W Y Good).Last)
  (E : Finder C N) (Ec : (typed W Y Good).Echo X) (ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q))

noncomputable def aux : Aux (shape W X dev L E ι) where
  keyOf ck := (C.suite N).keyOf Good ck.K
  reply st := (Ec.reply st).subst ι
  again pk t r a := (Ec.again pk t r a).subst ι
  ratio := ratio W
  okLens lens := lens.length = P.nMain ∧ ∀ n ∈ lens, n < 65535
  relen _ := id
  relenFin _ := id
  setLens _ := id

end Sylvanite.Final.Uc

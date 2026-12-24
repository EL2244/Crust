import Sylvanite.Proof.Math.Uc.ClientFull
import Sylvanite.Proof.Math.Uc.Inst
/-! The clients of Sylvanite under any lowering that agrees with the bridge. -/
namespace Sylvanite.Final.Uc
open Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Final.Setting C N) {Leak : Type}
  {Y : Parties C N Leak} {Good : P.PkWit → Prop} {X : (typed T.W Y Good).ClientSim}
  {L : (typed T.W Y Good).Last} {Ec : (typed T.W Y Good).Echo X}
  {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)}

theorem Agrees.same {O} (h : Agrees L Ec ι O (T.ext O)) : SameClients (typed T.W Y Good) X ι T.β.lower O :=
  have g := agrees_lower T L Ec O
  ⟨fun _ _ => (h.validate ..).trans (g.validate ..).symm, fun _ _ => (h.stored ..).trans (g.stored ..).symm,
    fun _ _ _ => (h.blind ..).trans (g.blind ..).symm,
    fun _ _ => (h.finalize ..).trans (g.finalize ..).symm,
    fun _ _ _ => (h.start ..).trans (g.start ..).symm, fun _ _ => (h.finish ..).trans (g.finish ..).symm,
    fun _ _ _ _ => (h.xfn ..).trans (g.xfn ..).symm⟩

end Sylvanite.Final.Uc

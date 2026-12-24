import Sponge.SignerStmt
import Sponge.Depth
import Signer.RedDef
import OnBinary.Stmt
/-! The reduction in the model of the permutation. -/
namespace MlDsa.Sponge
open Skel
/-- The answers pass through f. -/
def retag {Q A α : Type} (f : Q → A → A) : Prog Q A α → Prog Q A α
  | .ret a => .ret a
  | .ask q k => .ask q fun a => retag f (k (f q a))
  | .coin d k => .coin d fun b => retag f (k b)
end MlDsa.Sponge
namespace MlDsa.Signer
open Skel Sponge
variable {ι : Type} (G : ι → Dom → List Nat → List (List Nat)) (x : ι × Processor.Shell Entry)
/-- The leakage of the code of the sponge is put in the place of each call of a hash function. -/
def toSponge : (Cmd × ι × Processor.Shell Entry) ⊕ PQ → Ans ⊕ St → Ans ⊕ St
  | .inl c, .inl (.seen l) => .inl (.seen (Processor.replace (G c.2.1) l))
  | _, a => a
def chunkOf : Ans → Option Problems.Y | .y y => some y | _ => none
/-- The adversary in the model of the oracles. Its queries name x, which they do not use. -/
noncomputable def onOracles (m : Nat) (A : AdvP (ι × Processor.Shell Entry)) : Prog (Cmd × ι × Processor.Shell Entry) Ans Forgery :=
  joined (fun p => (Cmd.xof p, x)) chunkOf (depth m) (retag (toSponge G) A)
noncomputable def reduceP (code : Entry → Lang.Proc) (tr : ι → Processor.Trs Entry) (m : Nat) (A : AdvP (ι × Processor.Shell Entry)) : Nat → Red :=
  reduceM code tr (onOracles G x m A)
end MlDsa.Signer

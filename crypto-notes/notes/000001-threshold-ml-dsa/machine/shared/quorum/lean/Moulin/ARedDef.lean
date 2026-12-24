import Moulin.Aligned
import Moulin.RedDef
import Model.PH.Fit
/-! The reduction for the statement on shares in phases. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Spec
noncomputable section
def asReply : RCmd K → Option (Nat × Nat × RReply × Bytes × Nat) | .phase h t x sum lk => some (h, t, x, sum, lk) | _ => none
/-- The command of the model for a last call, if it is a reply. -/
def replyOf (U : Setup) (s : Shadow) (x : Nat × Octets × Octets) : Option (Nat × Nat × RReply × Bytes × Nat) :=
  (s.ix.getD x.1 none).bind fun j => (cmds U j.2 (0, 0) j.1 .phase x.2.1.nat []).head?.bind asReply
variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com)
def advA (U : Setup) (A : Prog (Cmd XQ) Threshold.Ans (List (Nat × Octets × Octets))) : RAdv K (List (Nat × Nat × RReply × Bytes × Nat)) := fun E =>
  .coin Orc.padLaw fun pad => (A.via (red code room W U E pad) .init).map fun r => (r.1.take 128).filterMap (replyOf U r.2)
def reduceA (A : Prog (Cmd XQ) Threshold.Ans (List (Nat × Octets × Octets))) (n k r g : Nat) : KemAdv :=
  let U := setupOf W
  kemProg codec (rprog U (Lim.cap ⟨n, k, r, g⟩) n false (Borne U) (fun E => (advA code room W U A E).bind replay) (runfit U))
end
end Threshold.Moulin

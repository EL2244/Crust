import Moulin.Parted
import Moulin.ARedDef
import Model.PH.Shut
/-! The reduction for the statement on parts. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Spec Classical
noncomputable section
def Try.call (x : Try) : Nat × Octets × Octets := (x.1, x.2.1, x.2.2.1)
abbrev Played := List ((Nat × Nat × RReply × Bytes × Nat) × Nat × Nat × Vec) × List Try × Shadow
def rpart (U : Setup) (_ : Env) (o : Played) (s : RWorld K) : BP K Bool := .ret (decide ¬ RPart U s o.1)
variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com)
def lastOf (U : Setup) (r : List Try × Shadow) := (((r.1.take 128).map Try.call).filterMap (replyOf U r.2), r.1.take 128, r.2)
def advP (U : Setup) (A : Prog (Cmd XQ) Threshold.Ans (List Try)) : RAdv K (List (Nat × Nat × RReply × Bytes × Nat) × List Try × Shadow) := fun E =>
  .coin Orc.padLaw fun pad => (A.via (red code room W U E pad) .init).map (lastOf U)
def reduceP (A : Prog (Cmd XQ) Threshold.Ans (List Try)) (n k r g : Nat) : KemAdv :=
  let U := setupOf W
  kemProg codec (rprog U (Lim.cap ⟨n, k, r, g⟩) n false (Borne U) (fun E => (advP code room W U A E).bind fun a => (replay2 a.1).map (·, a.2)) (rpart U))
end
end Threshold.Moulin

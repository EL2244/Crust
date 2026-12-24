import AdaptiveBinary.Stmt
import Adaptive.Side
import MoulinBinary.AlignedStmt
import MoulinBinary.LockedStmt
/-! The other statements under adaptive corruption, on machine code. Last calls win only if off is 0 on them. -/
namespace Threshold.Moulin
open Skel Processor Classical
open E2E (tab encRespPt partPt)

variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
/-- The premises of SecureOnA. -/
def WithinOn {α : Type} (W : Num → Com) (A : AdvA (CmdOn ι) α) (z : Size) (ν : Nat) (γ : Rat) : Prop :=
  Within (some ·.1) W A z ν γ ∧ A.Budget (·.cost (off B code) 0) 0
def SureOnA (red : (Num → Com) → AdvA (CmdOn ι) Unit → Size → KemA) : Prop := ∀ W A z ν γ, WithinOn B code W A z ν γ →
  Below (chance (stepOnLA B code) (W, start _, []) (fun _ s => lost s.1 (codeMachine code) (s.left, s.2.2)) A)
    (z.g * tieLoss (z.all 0) + checks z ν) (red W A z) z 0 γ
def HiddenOnA (red : (Num → Com) → AdvA (CmdOn ι) Guess → Size → RedA) : Prop := ∀ W A z ν γ, WithinOn B code W A z ν γ →
  Bounds (chance (stepOnLA B code) (W, start _, []) (fun o s => .ret (decide (found (codeMachine code) s.1 (s.left, s.2.2) o))) A)
    (z.g * tieLoss (z.all 0) + checks z ν) (red W A z) z ν γ
def HeardOnA (red : (Num → Com) → AdvA (CmdOn ι) (Plea × ι × Caller Entry) → Size → KemA) : Prop := ∀ W A z ν γ, WithinOn B code W A z ν γ →
  Below (chance (stepOnA B code) (W, start _, ()) (fun o s => (step (machine B code o.2) s.1 s.left (.hear o.1.1 o.1.2.1)).map fun t =>
    decide (off B code (.hear o.1.1 o.1.2.1, o.2) = 0 ∧ exposed s.1 t.2 o.1 t.1)) A) 0 (red W A z) z 2 γ
def AlignedOnA (red : (Num → Com) → AdvA (CmdOn ι) (List (LastOn ι)) → Size → KemA) : Prop := ∀ W A z ν γ, WithinOn B code W A z ν γ →
  Below (chance (stepOnA B code) (W, start _, ()) (fun o s => (answersOn B code s.2.1 (s.stand (·.1.1) o)).map fun l =>
    decide ((∀ x ∈ s.stand (·.1.1) o, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2, x.2) = 0) ∧
      astray s.1 s.2.1 ((s.stand (·.1.1) o).map (·.1)) l)) A) (checks z ν) (red W A z) z 128 γ
def LockedOnA (red : (Num → Com) → AdvA (CmdOn ι) (List (TryOn ι)) → Size → KemA) : Prop := ∀ W A z ν γ, WithinOn B code W A z ν γ →
  Below (chance (stepOnA B code) (W, start _, ()) (fun o s =>
    (triesOn B code s.2.1 .free (fun g x => tab 61 (encRespPt g x)) (s.stand (·.1.1) o)).map fun l =>
      decide ((∀ x ∈ s.stand (·.1.1) o, off B code (.call x.1.1 .free x.1.2.1 x.1.2.2.1, x.2) = 0) ∧ unlocked s l)) A)
    (checks z ν) (red W A z) z 128 γ
def PartedOnA (red : (Num → Com) → AdvA (CmdOn ι) (List (TryOn ι)) → Size → KemA) : Prop := ∀ W A z ν γ, WithinOn B code W A z ν γ →
  Below (chance (stepOnA B code) (W, start _, ()) (fun o s =>
    (triesOn B code s.2.1 .phase (fun j x => [partPt j x 0, partPt j x 1]) (s.stand (·.1.1) o)).map fun l =>
      decide ((∀ x ∈ s.stand (·.1.1) o, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2.1, x.2) = 0) ∧
        unparted s ((s.stand (·.1.1) o).map (·.1.1)) l)) A) (checks z ν + (z.all 128 : Rat) ^ 2 / 2 ^ 512) (red W A z) z 128 γ
end Threshold.Moulin

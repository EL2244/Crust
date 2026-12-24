import Adaptive.Stmt
import Moulin.Hidden
import Moulin.Heard
import Moulin.Parted
/-! The other statements, under adaptive corruption. Stored shares and last calls are those of parties that are not corrupted; reports
and names from before a corruption count. -/
namespace Threshold.Moulin
open Skel Classical
open E2E (tab encRespPt partPt)

variable {σ τ α : Type}
/-- The world without the stored shares of parties that are corrupted, and the named processes of the others, 128 at most. -/
noncomputable def State.left (s : State σ τ) : World σ := { s.2.1 with files := s.2.1.files.filter (Honest s.1 ·.1) }
noncomputable def State.stand (s : State σ τ) (h : α → Nat) (l : List α) : List α := (l.take 128).filter fun x => s.2.1.procs[h x]?.any (Honest s.1 ·.who)
def unlocked (s : State σ τ) (l : List (Proc σ × Try × List (Bytes × Bytes) × Bytes)) : Prop :=
  s.2.1.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨ ¬ s.2.1.NoGood s.1 ∧ ∃ r ns p g, ¬ EncResps s.1 l r ns p g
def unparted (s : State σ τ) (o : List Nat) (l : List (Proc σ × Try × List (Bytes × Bytes) × Bytes)) : Prop :=
  s.2.1.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨ ¬ s.2.1.NoGood s.1 ∧ o.Nodup ∧ ∃ r ns p, ¬ Parts s.1 l r ns p 1 ∨ ¬ Parts s.1 l r ns p 2

variable (code : Entry → Lang.Proc)
def SureA (red : (Num → Com) → AdvA (Cmd XQ) Unit → Size → KemA) : Prop := ∀ W A z ν γ, Within some W A z ν γ →
  Below (chance (stepLA (codeMachine code)) (W, start _, []) (fun _ s => lost s.1 (codeMachine code) (s.left, s.2.2)) A)
    (z.g * tieLoss (z.all 0) + checks z ν) (red W A z) z 0 γ
def HiddenA (red : (Num → Com) → AdvA (Cmd XQ) Guess → Size → RedA) : Prop := ∀ W A z ν γ, Within some W A z ν γ →
  Bounds (chance (stepLA (codeMachine code)) (W, start _, []) (fun o s => .ret (decide (found (codeMachine code) s.1 (s.left, s.2.2) o))) A)
    (z.g * tieLoss (z.all 0) + checks z ν) (red W A z) z ν γ
def HeardA (red : (Num → Com) → AdvA (Cmd XQ) Plea → Size → KemA) : Prop := ∀ W A z ν γ, Within some W A z ν γ →
  Below (chance (stepA (codeMachine code)) (W, start _, ()) (fun o s => (step (codeMachine code) s.1 s.left (.hear o.1 o.2.1)).map fun t =>
    decide (exposed s.1 t.2 o t.1)) A) 0 (red W A z) z 2 γ
def AlignedA (red : (Num → Com) → AdvA (Cmd XQ) (List (Nat × Octets × Octets)) → Size → KemA) : Prop := ∀ W A z ν γ, Within some W A z ν γ →
  Below (chance (stepA (codeMachine code)) (W, start _, ()) (fun o s => (answers (codeMachine code) s.2.1 (s.stand (·.1) o)).map fun l =>
    decide (astray s.1 s.2.1 (s.stand (·.1) o) l)) A) (checks z ν) (red W A z) z 128 γ
def LockedA (red : (Num → Com) → AdvA (Cmd XQ) (List Try) → Size → KemA) : Prop := ∀ W A z ν γ, Within some W A z ν γ →
  Below (chance (stepA (codeMachine code)) (W, start _, ()) (fun o s =>
    (tries (codeMachine code) s.2.1 .free (fun g x => tab 61 (encRespPt g x)) (s.stand (·.1) o)).map fun l => decide (unlocked s l)) A)
    (checks z ν) (red W A z) z 128 γ
def PartedA (red : (Num → Com) → AdvA (Cmd XQ) (List Try) → Size → KemA) : Prop := ∀ W A z ν γ, Within some W A z ν γ →
  Below (chance (stepA (codeMachine code)) (W, start _, ()) (fun o s =>
    (tries (codeMachine code) s.2.1 .phase (fun j x => [partPt j x 0, partPt j x 1]) (s.stand (·.1) o)).map fun l =>
      decide (unparted s ((s.stand (·.1) o).map (·.1)) l)) A) (checks z ν + (z.all 128 : Rat) ^ 2 / 2 ^ 512) (red W A z) z 128 γ
end Threshold.Moulin

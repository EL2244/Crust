import Adaptive.Stmt
import MoulinBinary.ClockStmt
/-! Security of machine code under adaptive corruption. -/
namespace Threshold.Moulin
open Skel Processor

variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
/-- The games on the binaries B: plain, with the record, and with the clock. -/
noncomputable def stepOnA := adaptive (fun c : CmdOn ι => some c.1) fun W s c => step0 (machine B code c.2) W s c.1
noncomputable def stepOnLA := adaptive (fun c : CmdOn ι => some c.1) fun W s c => stepL (machine B code c.2) W s c.1
noncomputable def stepOnTA (C : Clock) := adaptive (fun c : TimedOn ι => c.1.cmd) fun W s c => stepT (machine B code c.2) W C s c.1
def SecureOnA (red : (Num → Com) → AdvA (CmdOn ι) Forgery → Size → RedA) : Prop :=
  ∀ W A z ν γ, Within (some ·.1) W A z ν γ → A.Budget (·.cost (off B code) 0) 0 → Bounds (chance (stepOnA B code) (W, start _, ())
    (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A) 0 (red W A z) z ν γ
def SecureOnTA (red : (Num → Com) → Clock → AdvA (TimedOn ι) Forgery → Size → RedA) : Prop :=
  ∀ W C A z ν γ, 0 < C.per → Within (·.1.cmd) W A z ν γ → A.Budget (·.cost (offT B code) 0) 0 →
    Bounds (chance (stepOnTA B code C) (W, start _, {}) (fun o s => wonT (codeMachine code) s.1 C Fips.verify o s.2) A) 0 (red W C A z) z ν γ
end Threshold.Moulin

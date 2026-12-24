import Adaptive.Many
import AdaptiveBinary.Stmt
/-! The strong form on machine code. -/
namespace Threshold.Moulin
open Skel Processor
open E2E (Mat Sis)

variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
noncomputable def stepOnMA := adaptive (fun c : CmdOn ι => some c.1) fun W s c => stepM (machine B code c.2) W s c.1
/-- The chance of wonM on the binaries B. -/
noncomputable def winsOn (W : Num → Com) (ok : Many → State Lang.Store Reqs → Prop) (A : AdvA (CmdOn ι) Many) : Rat :=
  chance (stepOnMA B code) (W, start _, []) (fun o s => wonM (codeMachine code) Fips.verify (ok o s) o s) A
def StrongOnA (red : (Num → Com) → AdvA (CmdOn ι) Many → Size → RedM) : Prop := ∀ W A z ν γ, Within (some ·.1) W A z ν γ →
  A.Budget (·.cost (off B code) 0) 0 → BoundsM (winsOn B code W (More (z.n + 1)) A) (red W A z) z ν γ
def BoundOnA (red : (Num → Com) → AdvA (CmdOn ι) Many → Size → RedA) : Prop := ∀ W A z ν γ, Within (some ·.1) W A z ν γ →
  A.Budget (·.cost (off B code) 0) 0 → Bounds (winsOn B code W (More 1) A) 0 (red W A z) z ν γ
def SingleOnA (red : (Num → Com) → AdvA (CmdOn ι) Many → Size → (Mat → List Fields.Fq → Dist Sis) × KemA) : Prop := ∀ W A z ν γ,
  Within (some ·.1) W A z ν γ → A.Budget (·.cost (off B code) 0) 0 → BelowS (winsOn B code W (fun o _ => Twin o) A) (red W A z) z ν γ
end Threshold.Moulin

import Adaptive.Seed
import AdaptiveBinary.Stmt
/-! Unforgeability on the binaries, under adaptive corruption that also reveals the coins of make. -/
namespace Threshold.Moulin
open Skel Processor
variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
def SecureOnS (red : (Num → Com) → AdvA (CmdOn ι) Forgery → Size → RedS) : Prop :=
  ∀ W A z ν γ, Within (some ·.1) W A z ν γ → A.Budget (·.cost (off B code) 0) 0 →
    BoundsS (chance (shown (some ·.1) fun x => adaptive (fun c : CmdOn ι => some c.1) fun W s c => step0 ((machine B code c.2).fix x) W s c.1)
      ((W, start _, ()), fun _ => []) (fun o s => won (codeMachine code) s.1.1 s.1.2.1 Fips.verify o) A) (red W A z) z ν γ
def SecureOnTS (red : (Num → Com) → Clock → AdvA (TimedOn ι) Forgery → Size → RedS) : Prop :=
  ∀ W C A z ν γ, 0 < C.per → Within (·.1.cmd) W A z ν γ → A.Budget (·.cost (offT B code) 0) 0 →
    BoundsS (chance (shown (·.1.cmd) fun x => adaptive (fun c : TimedOn ι => c.1.cmd) fun W s c => stepT ((machine B code c.2).fix x) W C s c.1)
      ((W, start _, {}), fun _ => []) (fun o s => wonT (codeMachine code) s.1.1 C Fips.verify o s.1.2) A) (red W C A z) z ν γ
end Threshold.Moulin

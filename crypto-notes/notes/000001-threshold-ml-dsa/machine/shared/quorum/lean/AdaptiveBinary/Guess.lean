import Adaptive.Guess
import MoulinBinary.ClockStmt
/-! The same statements on the binaries B. Calls of the oracles in the meaning of a quantum adversary are commands that do not read x. -/
namespace Threshold.Moulin.Guess
open Skel Skel.Q Classical Processor
open E2E (Y)

variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
noncomputable def playOn := play (fun c : CmdOn ι => some c.1) (fun W s c => step0 (machine B code c.2) W s c.1) () (won0 code)
noncomputable def playOnT (C : Clock) :=
  play (fun c : TimedOn ι => c.1.cmd) (fun W s c => stepT (machine B code c.2) W C s c.1) {} (wonT (codeMachine code) · C Fips.verify)
def SecureOn (red : (Num → Com) → Sets → Adv (CmdOn ι) → (n k r g : Nat) → Red) : Prop :=
  ∀ W P A γ q n k r g, A.Budget (·.cost (off B code) 0) 0 → Given (some ·.1) (fun f _ => A.Budget f) W P γ q n k r g →
    Summed (playOn B code W P.read A) P.L fun β x => Bounded x (red W β A n k r g) γ (q + 2 ^ 31 * n) n k r g
def SecureOnT (red : (Num → Com) → Clock → Sets → Adv (TimedOn ι) → (n k r g : Nat) → Red) : Prop :=
  ∀ W C P A γ q n k r g, 0 < C.per → A.Budget (·.cost (offT B code) 0) 0 → Given (·.1.cmd) (fun f _ => A.Budget f) W P γ q n k r g →
    Summed (playOnT B code C W P.read A) P.L fun β x => Bounded x (red W C β A n k r g) γ (q + 2 ^ 31 * n) n k r g
def SecureOnQ (red : (G : Reg XQ Y) → (Num → Com) → Sets → QAdv G (CmdOn ι) → (n k r g : Nat) → QRed) : Prop :=
  ∀ G W P A x γ q n k r g, Plain A → A.Budget (·.cost (off B code) 0) 0 0 → Given (some ·.1) (A.Budget · · ·) W P γ q n k r g →
    Summed (playOn B code W P.read (A.den (asLate (·, x)))) P.L fun β y =>
      BoundedQ y (red G W β A n k r g) γ q (q + 2 ^ 31 * n) n k r g
def SecureOnTQ (red : (G : Reg XQ Y) → (Num → Com) → Clock → Sets → QAdv G (TimedOn ι) → (n k r g : Nat) → QRed) : Prop :=
  ∀ G W C P A x γ q n k r g, 0 < C.per → Plain A → A.Budget (·.cost (offT B code) 0) 0 0 → Given (·.1.cmd) (A.Budget · · ·) W P γ q n k r g →
    Summed (playOnT B code C W P.read (A.den (asLate (.base ·, x)))) P.L fun β y =>
      BoundedQ y (red G W C β A n k r g) γ q (q + 2 ^ 31 * n) n k r g
end Threshold.Moulin.Guess

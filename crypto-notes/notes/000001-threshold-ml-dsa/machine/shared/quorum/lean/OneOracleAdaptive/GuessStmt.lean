import OneOracle.Form
import AdaptiveBinary.Guess
/-! The statements of the guess, for each form of the term. At dual and dualQ they are the statements with two oracles (sameG). -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Classical Processor
open E2E (Y)
open Guess (Sets Given Summed play playOn playOnT won0 asLate)
variable (φ : Form) (ψ : FormQ) {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)

def Picked (red : (Num → Com) → Sets → Guess.Adv (Cmd XQ) → (n k r g : Nat) → Red) : Prop :=
  ∀ W P A γ q n k r g, Given some (fun f _ => A.Budget f) W P γ q n k r g →
    Summed (play some (step0 (codeMachine code)) () (won0 code) W P.read A) P.L fun β x =>
      Bounded φ x (red W β A n k r g) γ (q + 2 ^ 31 * n) n k r g
def PickedT (red : (Num → Com) → Clock → Sets → Guess.Adv (Timed XQ) → (n k r g : Nat) → Red) : Prop :=
  ∀ W C P A γ q n k r g, 0 < C.per → Given Timed.cmd (fun f _ => A.Budget f) W P γ q n k r g →
    Summed (play Timed.cmd (stepT (codeMachine code) · C) {} (wonT (codeMachine code) · C Fips.verify) W P.read A) P.L fun β x =>
      Bounded φ x (red W C β A n k r g) γ (q + 2 ^ 31 * n) n k r g
def PickedQ (red : (G : Reg XQ Y) → (Num → Com) → Sets → Guess.QAdv G (Cmd XQ) → (n k r g : Nat) → QRed) : Prop :=
  ∀ G W P A γ q n k r g, Plain A → Given some (A.Budget · · ·) W P γ q n k r g →
    Summed (play some (step0 (codeMachine code)) () (won0 code) W P.read (A.den (asLate id))) P.L fun β x =>
      BoundedQ ψ x (red G W β A n k r g) γ q (q + 2 ^ 31 * n) n k r g
def PickedTQ (red : (G : Reg XQ Y) → (Num → Com) → Clock → Sets → Guess.QAdv G (Timed XQ) → (n k r g : Nat) → QRed) : Prop :=
  ∀ G W C P A γ q n k r g, 0 < C.per → Plain A → Given Timed.cmd (A.Budget · · ·) W P γ q n k r g →
    Summed (play Timed.cmd (stepT (codeMachine code) · C) {} (wonT (codeMachine code) · C Fips.verify) W P.read (A.den (asLate .base))) P.L fun β x =>
      BoundedQ ψ x (red G W C β A n k r g) γ q (q + 2 ^ 31 * n) n k r g
def PickedOn (red : (Num → Com) → Sets → Guess.Adv (CmdOn ι) → (n k r g : Nat) → Red) : Prop :=
  ∀ W P A γ q n k r g, A.Budget (·.cost (off B code) 0) 0 → Given (some ·.1) (fun f _ => A.Budget f) W P γ q n k r g →
    Summed (playOn B code W P.read A) P.L fun β x => Bounded φ x (red W β A n k r g) γ (q + 2 ^ 31 * n) n k r g
def PickedOnT (red : (Num → Com) → Clock → Sets → Guess.Adv (TimedOn ι) → (n k r g : Nat) → Red) : Prop :=
  ∀ W C P A γ q n k r g, 0 < C.per → A.Budget (·.cost (offT B code) 0) 0 → Given (·.1.cmd) (fun f _ => A.Budget f) W P γ q n k r g →
    Summed (playOnT B code C W P.read A) P.L fun β x => Bounded φ x (red W C β A n k r g) γ (q + 2 ^ 31 * n) n k r g
def PickedOnQ (red : (G : Reg XQ Y) → (Num → Com) → Sets → Guess.QAdv G (CmdOn ι) → (n k r g : Nat) → QRed) : Prop :=
  ∀ G W P A x γ q n k r g, Plain A → A.Budget (·.cost (off B code) 0) 0 0 → Given (some ·.1) (A.Budget · · ·) W P γ q n k r g →
    Summed (playOn B code W P.read (A.den (asLate (·, x)))) P.L fun β y =>
      BoundedQ ψ y (red G W β A n k r g) γ q (q + 2 ^ 31 * n) n k r g
def PickedOnTQ (red : (G : Reg XQ Y) → (Num → Com) → Clock → Sets → Guess.QAdv G (TimedOn ι) → (n k r g : Nat) → QRed) : Prop :=
  ∀ G W C P A x γ q n k r g, 0 < C.per → Plain A → A.Budget (·.cost (offT B code) 0) 0 0 → Given (·.1.cmd) (A.Budget · · ·) W P γ q n k r g →
    Summed (playOnT B code C W P.read (A.den (asLate (.base ·, x)))) P.L fun β y =>
      BoundedQ ψ y (red G W C β A n k r g) γ q (q + 2 ^ 31 * n) n k r g
end Threshold.Moulin.OneOracle

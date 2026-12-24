import Steps.Stmt
import OneOracleAdaptive.GuessStmt
import MoulinBinary.HeardStmt
/-! Further statements with the machine as a parameter (sameMore): by a guess of the corrupt sets, with the coins of make shown, counts of
signatures, disputes. -/
namespace Threshold.Moulin.Free
open Skel Skel.Q Classical Processor _root_.Threshold.Moulin.OneOracle
open E2E (Y Mat Sis)
open Guess (Sets Given Summed play won0 asLate)

variable {ι : Type} (φ : Form) (ψ : FormQ) (B : ι → Binary Entry) (code : Entry → Lang.Proc) (M : ι × Caller Entry → Machine XQ Lang.Store)
noncomputable def play0 := play (fun c : CmdOn ι => some c.1) (fun W s c => step0 (M c.2) W s c.1) () (won0 code)
noncomputable def playT (C : Clock) :=
  play (fun c : TimedOn ι => c.1.cmd) (fun W s c => stepT (M c.2) W C s c.1) {} (wonT (codeMachine code) · C Fips.verify)
noncomputable def winsM (W : Num → Com) (ok : Many → State Lang.Store Reqs → Prop) (A : AdvA (CmdOn ι) Many) : Rat :=
  chance (adaptive (fun c : CmdOn ι => some c.1) fun W s c => stepM (M c.2) W s c.1) (W, start _, [])
    (fun o s => wonM (codeMachine code) Fips.verify (ok o s) o s) A
def Picked (red : (Num → Com) → Sets → Guess.Adv (CmdOn ι) → (n k r g : Nat) → Red) : Prop :=
  ∀ W P A γ q n k r g, A.Budget (·.cost (off B code) 0) 0 → Given (some ·.1) (fun f _ => A.Budget f) W P γ q n k r g →
    Summed (play0 code M W P.read A) P.L fun β x => Bounded φ x (red W β A n k r g) γ (q + 2 ^ 31 * n) n k r g
def PickedT (red : (Num → Com) → Clock → Sets → Guess.Adv (TimedOn ι) → (n k r g : Nat) → Red) : Prop :=
  ∀ W C P A γ q n k r g, 0 < C.per → A.Budget (·.cost (offT B code) 0) 0 → Given (·.1.cmd) (fun f _ => A.Budget f) W P γ q n k r g →
    Summed (playT code M C W P.read A) P.L fun β x => Bounded φ x (red W C β A n k r g) γ (q + 2 ^ 31 * n) n k r g
def PickedQ (red : (G : Reg XQ Y) → (Num → Com) → Sets → Guess.QAdv G (CmdOn ι) → (n k r g : Nat) → QRed) : Prop :=
  ∀ G W P A x γ q n k r g, Plain A → A.Budget (·.cost (off B code) 0) 0 0 → Given (some ·.1) (A.Budget · · ·) W P γ q n k r g →
    Summed (play0 code M W P.read (A.den (asLate (·, x)))) P.L fun β y =>
      BoundedQ ψ y (red G W β A n k r g) γ q (q + 2 ^ 31 * n) n k r g
def PickedTQ (red : (G : Reg XQ Y) → (Num → Com) → Clock → Sets → Guess.QAdv G (TimedOn ι) → (n k r g : Nat) → QRed) : Prop :=
  ∀ G W C P A x γ q n k r g, 0 < C.per → Plain A → A.Budget (·.cost (offT B code) 0) 0 0 → Given (·.1.cmd) (A.Budget · · ·) W P γ q n k r g →
    Summed (playT code M C W P.read (A.den (asLate (.base ·, x)))) P.L fun β y =>
      BoundedQ ψ y (red G W C β A n k r g) γ q (q + 2 ^ 31 * n) n k r g
def SecureS (red : (Num → Com) → AdvA (CmdOn ι) Forgery → Size → RedS) : Prop :=
  ∀ W A z ν γ, Within (some ·.1) W A z ν γ → A.Budget (·.cost (off B code) 0) 0 →
    OneOracle.BoundsS φ (chance (shown (some ·.1) fun x => adaptive (fun c : CmdOn ι => some c.1) fun W s c => step0 ((M c.2).fix x) W s c.1)
      ((W, start _, ()), fun _ => []) (fun o s => won (codeMachine code) s.1.1 s.1.2.1 Fips.verify o) A) (red W A z) z ν γ
def SecureTS (red : (Num → Com) → Clock → AdvA (TimedOn ι) Forgery → Size → RedS) : Prop :=
  ∀ W C A z ν γ, 0 < C.per → Within (·.1.cmd) W A z ν γ → A.Budget (·.cost (offT B code) 0) 0 →
    OneOracle.BoundsS φ (chance (shown (·.1.cmd) fun x => adaptive (fun c : TimedOn ι => c.1.cmd) fun W s c => stepT ((M c.2).fix x) W C s c.1)
      ((W, start _, {}), fun _ => []) (fun o s => wonT (codeMachine code) s.1.1 C Fips.verify o s.1.2) A) (red W C A z) z ν γ
def BoundA (red : (Num → Com) → AdvA (CmdOn ι) Many → Size → RedA) : Prop := ∀ W A z ν γ, Within (some ·.1) W A z ν γ →
  A.Budget (·.cost (off B code) 0) 0 → OneOracle.Bounds φ (winsM code M W (More 1) A) 0 (red W A z) z ν γ
def StrongTA (red : (Num → Com) → Clock → AdvA (TimedOn ι) Many → Size → RedM × RedA × (Mat → List Fields.Fq → Dist Sis) × KemA) : Prop :=
  ∀ W C A z ν γ, 0 < C.per → Within (·.1.cmd) W A z ν γ → A.Budget (·.cost (offT B code) 0) 0 →
    OneOracle.Three φ (fun ok => chance (adaptive (fun c : TimedOn ι => c.1.cmd) fun W s c => stepMT (M c.2) C W s c.1)
      (W, start _, {}, []) (wonMT (codeMachine code) C Fips.verify ok) A) (red W C A z) z ν γ
def SingleA (red : (Num → Com) → AdvA (CmdOn ι) Many → Size → (Mat → List Fields.Fq → Dist Sis) × KemA) : Prop := ∀ W A z ν γ,
  Within (some ·.1) W A z ν γ → A.Budget (·.cost (off B code) 0) 0 → BelowS (winsM code M W (fun o _ => Twin o) A) (red W A z) z ν γ
def Heard (red : (Num → Com) → Prog (CmdOn ι) Ans (Plea × ι × Caller Entry) → (n k r g : Nat) → KemAdv) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans (Plea × ι × Caller Entry)) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ →
    q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    Processor.wins (fun w c => step (M c.2) W w c.1) (start _) (fun o w => (step (M o.2) W w (.hear o.1.1 o.1.2.1)).map
      fun t => decide (off B code (.hear o.1.1 o.1.2.1, o.2) = 0 ∧ exposed W t.2 o.1 t.1)) A ≤
      21 / 20 * (advKem k r (red W A n k r g) + delta γ (q + 2 ^ 33 * (n + 3)) (n + 2) (k * r)) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)
def HeardA (red : (Num → Com) → AdvA (CmdOn ι) (Plea × ι × Caller Entry) → Size → KemA) : Prop := ∀ W A z ν γ, WithinOn B code W A z ν γ →
  Below (chance (adaptive (fun c : CmdOn ι => some c.1) fun W s c => step0 (M c.2) W s c.1) (W, start _, ())
    (fun o s => (step (M o.2) s.1 s.left (.hear o.1.1 o.1.2.1)).map fun t =>
    decide (off B code (.hear o.1.1 o.1.2.1, o.2) = 0 ∧ exposed s.1 t.2 o.1 t.1)) A) 0 (red W A z) z 2 γ

theorem sameMore : let m := machine B code
    Picked φ B code m = PickedOn φ B code ∧ PickedT φ B code m = PickedOnT φ B code ∧ PickedQ ψ B code m = PickedOnQ ψ B code ∧
    PickedTQ ψ B code m = PickedOnTQ ψ B code ∧ SecureS φ B code m = OneOracle.SecureOnS φ B code ∧ SecureTS φ B code m = OneOracle.SecureOnTS φ B code ∧
    BoundA φ B code m = OneOracle.BoundOnA φ B code ∧ StrongTA φ B code m = OneOracle.StrongOnTA φ B code ∧ SingleA B code m = SingleOnA B code ∧
    Heard B code m = HeardOn B code ∧ HeardA B code m = HeardOnA B code :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Threshold.Moulin.Free

import OneOracle.Form
import AdaptiveBinary.SeedStmt
import AdaptiveBinary.SideStmt
import AdaptiveBinary.ManyStmt
import AdaptiveBinary.ManyTStmt
/-! The statements under adaptive corruption that rest on SelfTargetMSIS, for each form of the term. At dual they are the statements with two oracles (sameA). -/
namespace Threshold.Moulin.OneOracle
open Skel Classical Processor
open E2E (Mat Sis advMLWE succSIS sisWide)
open E2E.AK (OQ advOpen)
variable (φ : Form)

def Bounds (x y : Rat) (B : RedA) (z : Size) (ν : Nat) (γ : Rat) : Prop :=
  Below x (z.g * (153 / 100 * (advMLWE B.dist + φ.term (z.all 0) B.solve) + 1 / 2 ^ 195 + seeds (z.all 0) z.n) + checks z ν + y) B.kem z 0 γ ∧
    φ.calls (z.all 0) B.solve
def BoundsS (x : Rat) (B : RedS) (z : Size) (ν : Nat) (γ : Rat) : Prop :=
  x ≤ 21 / 20 * (z.g * (153 / 100 * (advMLWE B.dist + φ.term (z.all 0) B.solve) + 1 / 2 ^ 195 + seeds (z.all 0) z.n) + checks z ν +
      advOpen mlkemS z.k z.r B.kem + deltaA γ (z.all 0) z.n (z.k * z.r)) ∧
    B.kem.Budget OQ.isUse (2 ^ 9 * z.n) ∧ B.kem.Budget OQ.isTest (z.all 0) ∧ φ.calls (z.all 0) B.solve
def BoundsM (x : Rat) (B : RedM) (z : Size) (ν : Nat) (γ : Rat) : Prop :=
  Bounds φ x (z.g * (153 / 100 * succSIS sisWide B.sis + z.n / 2 ^ 209)) B.toRedA z ν γ
def Three (x : (Many → State Lang.Store Reqs → Prop) → Rat) (B : RedM × RedA × (Mat → List Fields.Fq → Dist Sis) × KemA) (z : Size) (ν : Nat)
    (γ : Rat) : Prop :=
  BoundsM φ (x (More (z.n + 1))) B.1 z ν γ ∧ Bounds φ (x (More 1)) 0 B.2.1 z ν γ ∧ BelowS (x fun o _ => Twin o) B.2.2 z ν γ

variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
def SecureA (red : (Num → Com) → AdvA (Cmd XQ) Forgery → Size → RedA) : Prop :=
  ∀ W A z ν γ, Within some W A z ν γ → Bounds φ (chance (stepA (codeMachine code)) (W, start _, ())
    (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A) 0 (red W A z) z ν γ
def SecureTA (red : (Num → Com) → Clock → AdvA (Timed XQ) Forgery → Size → RedA) : Prop :=
  ∀ W C A z ν γ, 0 < C.per → Within Timed.cmd W A z ν γ → Bounds φ (chance (stepTA (codeMachine code) C) (W, start _, {})
    (fun o s => wonT (codeMachine code) s.1 C Fips.verify o s.2) A) 0 (red W C A z) z ν γ
def SecureS (red : (Num → Com) → AdvA (Cmd XQ) Forgery → Size → RedS) : Prop :=
  ∀ W A z ν γ, Within some W A z ν γ → BoundsS φ (chance (shown some fun x => stepA ((codeMachine code).fix x)) ((W, start _, ()), fun _ => [])
    (fun o s => won (codeMachine code) s.1.1 s.1.2.1 Fips.verify o) A) (red W A z) z ν γ
def SecureTS (red : (Num → Com) → Clock → AdvA (Timed XQ) Forgery → Size → RedS) : Prop :=
  ∀ W C A z ν γ, 0 < C.per → Within Timed.cmd W A z ν γ → BoundsS φ (chance (shown Timed.cmd fun x => stepTA ((codeMachine code).fix x) C)
    ((W, start _, {}), fun _ => []) (fun o s => wonT (codeMachine code) s.1.1 C Fips.verify o s.1.2) A) (red W C A z) z ν γ
def HiddenA (red : (Num → Com) → AdvA (Cmd XQ) Guess → Size → RedA) : Prop := ∀ W A z ν γ, Within some W A z ν γ →
  Bounds φ (chance (stepLA (codeMachine code)) (W, start _, []) (fun o s => .ret (decide (found (codeMachine code) s.1 (s.left, s.2.2) o))) A)
    (z.g * tieLoss (z.all 0) + checks z ν) (red W A z) z ν γ
def StrongA (red : (Num → Com) → AdvA (Cmd XQ) Many → Size → RedM) : Prop := ∀ W A z ν γ, Within some W A z ν γ →
  BoundsM φ (chance (stepMA (codeMachine code)) (W, start _, [])
    (fun o s => wonM (codeMachine code) Fips.verify (More (z.n + 1) o s) o s) A) (red W A z) z ν γ
def BoundA (red : (Num → Com) → AdvA (Cmd XQ) Many → Size → RedA) : Prop := ∀ W A z ν γ, Within some W A z ν γ →
  Bounds φ (chance (stepMA (codeMachine code)) (W, start _, []) (fun o s => wonM (codeMachine code) Fips.verify (More 1 o s) o s) A)
    0 (red W A z) z ν γ
def StrongTA (red : (Num → Com) → Clock → AdvA (Timed XQ) Many → Size → RedM × RedA × (Mat → List Fields.Fq → Dist Sis) × KemA) : Prop :=
  ∀ W C A z ν γ, 0 < C.per → Within Timed.cmd W A z ν γ → Three φ (fun ok => chance (adaptive Timed.cmd (stepMT (codeMachine code) C))
    (W, start _, {}, []) (wonMT (codeMachine code) C Fips.verify ok) A) (red W C A z) z ν γ

def SecureOnA (red : (Num → Com) → AdvA (CmdOn ι) Forgery → Size → RedA) : Prop :=
  ∀ W A z ν γ, Within (some ·.1) W A z ν γ → A.Budget (·.cost (off B code) 0) 0 → Bounds φ (chance (stepOnA B code) (W, start _, ())
    (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A) 0 (red W A z) z ν γ
def SecureOnTA (red : (Num → Com) → Clock → AdvA (TimedOn ι) Forgery → Size → RedA) : Prop :=
  ∀ W C A z ν γ, 0 < C.per → Within (·.1.cmd) W A z ν γ → A.Budget (·.cost (offT B code) 0) 0 →
    Bounds φ (chance (stepOnTA B code C) (W, start _, {}) (fun o s => wonT (codeMachine code) s.1 C Fips.verify o s.2) A) 0 (red W C A z) z ν γ
def SecureOnS (red : (Num → Com) → AdvA (CmdOn ι) Forgery → Size → RedS) : Prop :=
  ∀ W A z ν γ, Within (some ·.1) W A z ν γ → A.Budget (·.cost (off B code) 0) 0 →
    BoundsS φ (chance (shown (some ·.1) fun x => adaptive (fun c : CmdOn ι => some c.1) fun W s c => step0 ((machine B code c.2).fix x) W s c.1)
      ((W, start _, ()), fun _ => []) (fun o s => won (codeMachine code) s.1.1 s.1.2.1 Fips.verify o) A) (red W A z) z ν γ
def SecureOnTS (red : (Num → Com) → Clock → AdvA (TimedOn ι) Forgery → Size → RedS) : Prop :=
  ∀ W C A z ν γ, 0 < C.per → Within (·.1.cmd) W A z ν γ → A.Budget (·.cost (offT B code) 0) 0 →
    BoundsS φ (chance (shown (·.1.cmd) fun x => adaptive (fun c : TimedOn ι => c.1.cmd) fun W s c => stepT ((machine B code c.2).fix x) W C s c.1)
      ((W, start _, {}), fun _ => []) (fun o s => wonT (codeMachine code) s.1.1 C Fips.verify o s.1.2) A) (red W C A z) z ν γ
def HiddenOnA (red : (Num → Com) → AdvA (CmdOn ι) Guess → Size → RedA) : Prop := ∀ W A z ν γ, WithinOn B code W A z ν γ →
  Bounds φ (chance (stepOnLA B code) (W, start _, []) (fun o s => .ret (decide (found (codeMachine code) s.1 (s.left, s.2.2) o))) A)
    (z.g * tieLoss (z.all 0) + checks z ν) (red W A z) z ν γ
def StrongOnA (red : (Num → Com) → AdvA (CmdOn ι) Many → Size → RedM) : Prop := ∀ W A z ν γ, Within (some ·.1) W A z ν γ →
  A.Budget (·.cost (off B code) 0) 0 → BoundsM φ (winsOn B code W (More (z.n + 1)) A) (red W A z) z ν γ
def BoundOnA (red : (Num → Com) → AdvA (CmdOn ι) Many → Size → RedA) : Prop := ∀ W A z ν γ, Within (some ·.1) W A z ν γ →
  A.Budget (·.cost (off B code) 0) 0 → Bounds φ (winsOn B code W (More 1) A) 0 (red W A z) z ν γ
def StrongOnTA (red : (Num → Com) → Clock → AdvA (TimedOn ι) Many → Size → RedM × RedA × (Mat → List Fields.Fq → Dist Sis) × KemA) : Prop :=
  ∀ W C A z ν γ, 0 < C.per → Within (·.1.cmd) W A z ν γ → A.Budget (·.cost (offT B code) 0) 0 →
    Three φ (fun ok => chance (adaptive (fun c : TimedOn ι => c.1.cmd) fun W s c => stepMT (machine B code c.2) C W s c.1)
      (W, start _, {}, []) (wonMT (codeMachine code) C Fips.verify ok) A) (red W C A z) z ν γ
end Threshold.Moulin.OneOracle

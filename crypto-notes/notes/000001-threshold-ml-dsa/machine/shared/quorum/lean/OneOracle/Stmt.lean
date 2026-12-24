import MoulinBinary.QStmt
import MoulinBinary.ClockQStmt
import MoulinBinary.HiddenStmt
import OneOracle.Form
/-! The statements of Moulin and MoulinBinary that rest on lattice problems, for each form of the term. At dual and dualQ they are the statements with two oracles (sameM). -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Classical Processor
open E2E (Y)
variable (φ : Form) (ψ : FormQ)

def Secure (code : Entry → Lang.Proc) (red : (Num → Com) → Adv XQ → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (A : Adv XQ) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    A.Budget Cmd.isXof q → A.Budget Cmd.isCall n → A.Budget Cmd.isMake k → A.Budget Cmd.isKeyRun r → A.Budget Cmd.isKeygen g →
    Bounded φ (succ (codeMachine code) W Fips.verify A) (red W A n k r g) γ q n k r g
def SecureOn {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
    (red : (Num → Com) → Prog (CmdOn ι) Ans Forgery → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans Forgery) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    Bounded φ (Processor.wins (fun w c => step (machine B code c.2) W w c.1) (start _)
      (fun o w => won (codeMachine code) W w Fips.verify o) A) (red W A n k r g) γ q n k r g
def SecureT (code : Entry → Lang.Proc) (red : (Num → Com) → Clock → Prog (Timed XQ) Ans Forgery → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (C : Clock) (A : Prog (Timed XQ) Ans Forgery) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → 0 < C.per → Spread γ →
    q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → A.Budget (·.cost Cmd.isXof) q → A.Budget (·.cost Cmd.isCall) n → A.Budget (·.cost Cmd.isMake) k →
    A.Budget (·.cost Cmd.isKeyRun) r → A.Budget (·.cost Cmd.isKeygen) g →
    Bounded φ ((((A.via (stepT (codeMachine code) W C) (start _, {})).bind fun s => wonT (codeMachine code) W C Fips.verify s.1 s.2).run
      (lazy (MM.univ Y)) []).Pr (·.1)) (red W C A n k r g) γ q n k r g
def SecureOnT {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
    (red : (Num → Com) → Clock → Prog (TimedOn ι) Ans Forgery → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (C : Clock) (A : Prog (TimedOn ι) Ans Forgery) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → 0 < C.per → Spread γ →
    q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → A.Budget (offT B code) 0 → A.Budget (·.1.cost Cmd.isXof) q → A.Budget (·.1.cost Cmd.isCall) n →
    A.Budget (·.1.cost Cmd.isMake) k → A.Budget (·.1.cost Cmd.isKeyRun) r → A.Budget (·.1.cost Cmd.isKeygen) g →
    Bounded φ (Processor.wins (fun s c => stepT (machine B code c.2) W C s c.1) (start _, {}) (wonT (codeMachine code) W C Fips.verify) A)
      (red W C A n k r g) γ q n k r g
def Hidden (code : Entry → Lang.Proc) (red : (Num → Com) → Prog (Cmd XQ) Ans Guess → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (A : Prog (Cmd XQ) Ans Guess) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    A.Budget Cmd.isXof q → A.Budget Cmd.isCall n → A.Budget Cmd.isMake k → A.Budget Cmd.isKeyRun r → A.Budget Cmd.isKeygen g →
    BoundedH φ ((((A.via (stepL (codeMachine code) W) (start _, [])).map fun s => decide (found (codeMachine code) W s.2 s.1)).run
      (lazy (MM.univ Y)) []).Pr (·.1)) (red W A n k r g) γ q n k r g
def HiddenOn {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
    (red : (Num → Com) → Prog (CmdOn ι) Ans Guess → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans Guess) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    BoundedH φ (Processor.wins (fun s c => stepL (machine B code c.2) W s c.1) (start _, [])
      (fun o s => .ret (decide (found (codeMachine code) W s o))) A) (red W A n k r g) γ q n k r g
def SecureQ (code : Entry → Lang.Proc) (red : (G : Reg XQ Y) → (Num → Com) → QAdv G → (n k r g : Nat) → QRed) : Prop :=
  ∀ (G : Reg XQ Y) (W : Num → Com) (A : QAdv G) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    Plain A → A.Budget Cmd.isXof 1 q → A.Budget Cmd.isCall 0 n → A.Budget Cmd.isMake 0 k → A.Budget Cmd.isKeyRun 0 r →
    A.Budget Cmd.isKeygen 0 g → BoundedQ ψ (succ (codeMachine code) W Fips.verify (A.den asXof)) (red G W A n k r g) γ q q n k r g
def SecureOnQ {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
    (red : (G : Reg XQ Y) → (Num → Com) → QP G (CmdOn ι) Ans Forgery → (n k r g : Nat) → QRed) : Prop :=
  ∀ (G : Reg XQ Y) (W : Num → Com) (A : QP G (CmdOn ι) Ans Forgery) (x : ι × Caller Entry) (q n k r g : Nat) (γ : Rat),
    (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → Plain A → A.Budget (off B code) 0 0 → A.Budget (·.1.isXof) 1 q →
    A.Budget (·.1.isCall) 0 n → A.Budget (·.1.isMake) 0 k → A.Budget (·.1.isKeyRun) 0 r → A.Budget (·.1.isKeygen) 0 g →
    BoundedQ ψ (Processor.wins (fun w c => step (machine B code c.2) W w c.1) (start _)
      (fun o w => won (codeMachine code) W w Fips.verify o) (A.den fun V => (asXof V).mapQ (·, x))) (red G W A n k r g) γ q q n k r g
def SecureTQ (code : Entry → Lang.Proc)
    (red : (G : Reg XQ Y) → (Num → Com) → Clock → QP G (Timed XQ) Ans Forgery → (n k r g : Nat) → QRed) : Prop :=
  ∀ (G : Reg XQ Y) (W : Num → Com) (C : Clock) (A : QP G (Timed XQ) Ans Forgery) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → 0 < C.per →
    Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → Plain A → A.Budget (·.cost Cmd.isXof) 1 q → A.Budget (·.cost Cmd.isCall) 0 n →
    A.Budget (·.cost Cmd.isMake) 0 k → A.Budget (·.cost Cmd.isKeyRun) 0 r → A.Budget (·.cost Cmd.isKeygen) 0 g →
    BoundedQ ψ (((((A.den fun V => (asXof V).mapQ .base).via (stepT (codeMachine code) W C) (start _, {})).bind
      fun s => wonT (codeMachine code) W C Fips.verify s.1 s.2).run (lazy (MM.univ Y)) []).Pr (·.1)) (red G W C A n k r g) γ q q n k r g
def SecureOnTQ {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
    (red : (G : Reg XQ Y) → (Num → Com) → Clock → QP G (TimedOn ι) Ans Forgery → (n k r g : Nat) → QRed) : Prop :=
  ∀ (G : Reg XQ Y) (W : Num → Com) (C : Clock) (A : QP G (TimedOn ι) Ans Forgery) (x : ι × Caller Entry) (q n k r g : Nat) (γ : Rat),
    (∀ d, (W d).Fit) → 0 < C.per → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → Plain A → A.Budget (offT B code) 0 0 →
    A.Budget (·.1.cost Cmd.isXof) 1 q → A.Budget (·.1.cost Cmd.isCall) 0 n → A.Budget (·.1.cost Cmd.isMake) 0 k →
    A.Budget (·.1.cost Cmd.isKeyRun) 0 r → A.Budget (·.1.cost Cmd.isKeygen) 0 g →
    BoundedQ ψ (Processor.wins (fun s c => stepT (machine B code c.2) W C s c.1) (start _, {}) (wonT (codeMachine code) W C Fips.verify)
      (A.den fun V => (asXof V).mapQ (.base ·, x))) (red G W C A n k r g) γ q q n k r g
end Threshold.Moulin.OneOracle

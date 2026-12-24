import OneOracleAdaptive.Stmt
import ByRun.Static
/-! The statements with g / m for g, for each form of the term. At dual and dualQ they are the statements with two oracles (sameF). -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q Classical Processor
open E2E (Y)
variable (φ : Form) (ψ : FormQ)

def SecureP (code : Entry → Lang.Proc) (red : Nat → (Num → Com) → Adv XQ → (n k r g : Nat) → Red) : Prop :=
  ∀ (m : Nat) (W : Num → Com) (A : Adv XQ) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Stays W m → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    A.Budget Cmd.isXof q → A.Budget Cmd.isCall n → A.Budget Cmd.isMake k → A.Budget Cmd.isKeyRun r → A.Budget Cmd.isKeygen g →
    Bounded φ (succ (codeMachine code) W Fips.verify A) (red m W A n k r g) γ q n k r (g / m)
def SecurePOn {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
    (red : Nat → (Num → Com) → Prog (CmdOn ι) Ans Forgery → (n k r g : Nat) → Red) : Prop :=
  ∀ (m : Nat) (W : Num → Com) (A : Prog (CmdOn ι) Ans Forgery) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Stays W m → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    Bounded φ (Processor.wins (fun w c => step (machine B code c.2) W w c.1) (start _)
      (fun o w => won (codeMachine code) W w Fips.verify o) A) (red m W A n k r g) γ q n k r (g / m)
def SecurePQ (code : Entry → Lang.Proc) (red : Nat → (G : Reg XQ Y) → (Num → Com) → QAdv G → (n k r g : Nat) → QRed) : Prop :=
  ∀ (m : Nat) (G : Reg XQ Y) (W : Num → Com) (A : QAdv G) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Stays W m → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    Plain A → A.Budget Cmd.isXof 1 q → A.Budget Cmd.isCall 0 n → A.Budget Cmd.isMake 0 k → A.Budget Cmd.isKeyRun 0 r →
    A.Budget Cmd.isKeygen 0 g → BoundedQ ψ (succ (codeMachine code) W Fips.verify (A.den asXof)) (red m G W A n k r g) γ q q n k r (g / m)
def SecurePOnQ {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
    (red : Nat → (G : Reg XQ Y) → (Num → Com) → QP G (CmdOn ι) Ans Forgery → (n k r g : Nat) → QRed) : Prop :=
  ∀ (m : Nat) (G : Reg XQ Y) (W : Num → Com) (A : QP G (CmdOn ι) Ans Forgery) (x : ι × Caller Entry) (q n k r g : Nat) (γ : Rat),
    (∀ d, (W d).Fit) → Stays W m → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → Plain A → A.Budget (off B code) 0 0 → A.Budget (·.1.isXof) 1 q →
    A.Budget (·.1.isCall) 0 n → A.Budget (·.1.isMake) 0 k → A.Budget (·.1.isKeyRun) 0 r → A.Budget (·.1.isKeygen) 0 g →
    BoundedQ ψ (Processor.wins (fun w c => step (machine B code c.2) W w c.1) (start _)
      (fun o w => won (codeMachine code) W w Fips.verify o) (A.den fun V => (asXof V).mapQ (·, x))) (red m G W A n k r g) γ q q n k r (g / m)
variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
def SecureG (red : Nat → (Num → Com) → AdvA (Cmd XQ) Forgery → Size → RedA) : Prop :=
  ∀ m W A z ν γ, Stays W m → Within some W A z ν γ → Bounds φ (chance (stepA (codeMachine code)) (W, start _, ())
    (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A) 0 (red m W A z) (z.per m) ν γ
def SecureTG (red : Nat → (Num → Com) → Clock → AdvA (Timed XQ) Forgery → Size → RedA) : Prop :=
  ∀ m W C A z ν γ, Stays W m → 0 < C.per → Within Timed.cmd W A z ν γ → Bounds φ (chance (stepTA (codeMachine code) C) (W, start _, {})
    (fun o s => wonT (codeMachine code) s.1 C Fips.verify o s.2) A) 0 (red m W C A z) (z.per m) ν γ
def SecureOnG (red : Nat → (Num → Com) → AdvA (CmdOn ι) Forgery → Size → RedA) : Prop :=
  ∀ m W A z ν γ, Stays W m → Within (some ·.1) W A z ν γ → A.Budget (·.cost (off B code) 0) 0 → Bounds φ (chance (stepOnA B code) (W, start _, ())
    (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A) 0 (red m W A z) (z.per m) ν γ
def SecureOnTG (red : Nat → (Num → Com) → Clock → AdvA (TimedOn ι) Forgery → Size → RedA) : Prop :=
  ∀ m W C A z ν γ, Stays W m → 0 < C.per → Within (·.1.cmd) W A z ν γ → A.Budget (·.cost (offT B code) 0) 0 →
    Bounds φ (chance (stepOnTA B code C) (W, start _, {}) (fun o s => wonT (codeMachine code) s.1 C Fips.verify o s.2) A) 0 (red m W C A z) (z.per m) ν γ
end Threshold.Moulin.OneOracle

import Steps.Play
import OneOracle.Stmt
import OneOracle.Law
import OneOracleAdaptive.FewStmt
import MoulinBinary.SureStmt
/-! The games on binaries for all programs that follow the relation. The statements are those of OneOracle/Stmt, OneOracleAdaptive/Stmt, FewStmt, MoulinBinary/SureStmt and
AdaptiveBinary/SideStmt, with the machine as a parameter (theorem `same`). -/
namespace Threshold.Moulin.Free
open Skel Skel.Q Classical Processor _root_.Threshold.Moulin.OneOracle
open E2E (Y)

variable {ι : Type} (φ : Form) (ψ : FormQ) (B : ι → Binary Entry) (code : Entry → Lang.Proc)
/-- The term for SelfTargetMSIS on two oracles, or on one oracle. -/
noncomputable def form : Option Bool → Form | none => dual | some c => way c
noncomputable def formQ : Bool → FormQ | false => dualQ | true => wayQ
/-- As machine. -/
def machineBy (X : Callee ι Entry) (x : ι × Caller Entry) : Machine XQ Lang.Store := { codeMachine code with
  exec e s y := (X x e [s.1, s.2, y.inp, y.msg, y.priv, y.coins]).map (settle s) }

variable (M : ι × Caller Entry → Machine XQ Lang.Store)
def Secure (red : (Num → Com) → Prog (CmdOn ι) Ans Forgery → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans Forgery) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    Bounded φ (Processor.wins (fun w c => step (M c.2) W w c.1) (start _)
      (fun o w => won (codeMachine code) W w Fips.verify o) A) (red W A n k r g) γ q n k r g
def SecureT (red : (Num → Com) → Clock → Prog (TimedOn ι) Ans Forgery → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (C : Clock) (A : Prog (TimedOn ι) Ans Forgery) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → 0 < C.per → Spread γ →
    q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → A.Budget (offT B code) 0 → A.Budget (·.1.cost Cmd.isXof) q → A.Budget (·.1.cost Cmd.isCall) n →
    A.Budget (·.1.cost Cmd.isMake) k → A.Budget (·.1.cost Cmd.isKeyRun) r → A.Budget (·.1.cost Cmd.isKeygen) g →
    Bounded φ (Processor.wins (fun s c => stepT (M c.2) W C s c.1) (start _, {}) (wonT (codeMachine code) W C Fips.verify) A)
      (red W C A n k r g) γ q n k r g
def Hidden (red : (Num → Com) → Prog (CmdOn ι) Ans Guess → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans Guess) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    BoundedH φ (Processor.wins (fun s c => stepL (M c.2) W s c.1) (start _, [])
      (fun o s => .ret (decide (found (codeMachine code) W s o))) A) (red W A n k r g) γ q n k r g
def Sure (red : (Num → Com) → Prog (CmdOn ι) Ans Unit → (n k r g : Nat) → KemAdv) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans Unit) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    Processor.wins (fun s c => stepL (M c.2) W s c.1) (start _, []) (fun _ s => lost W (codeMachine code) s) A ≤
      21 / 20 * (g * tieLoss (q + 2 ^ 33 * (n + 1)) + advKem k r (red W A n k r g) + delta γ (q + 2 ^ 33 * (n + 1)) n (k * r)) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)
def SecureQ (red : (G : Reg XQ Y) → (Num → Com) → QP G (CmdOn ι) Ans Forgery → (n k r g : Nat) → QRed) : Prop :=
  ∀ (G : Reg XQ Y) (W : Num → Com) (A : QP G (CmdOn ι) Ans Forgery) (x : ι × Caller Entry) (q n k r g : Nat) (γ : Rat),
    (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → Plain A → A.Budget (off B code) 0 0 → A.Budget (·.1.isXof) 1 q →
    A.Budget (·.1.isCall) 0 n → A.Budget (·.1.isMake) 0 k → A.Budget (·.1.isKeyRun) 0 r → A.Budget (·.1.isKeygen) 0 g →
    BoundedQ ψ (Processor.wins (fun w c => step (M c.2) W w c.1) (start _)
      (fun o w => won (codeMachine code) W w Fips.verify o) (A.den fun V => (asXof V).mapQ (·, x))) (red G W A n k r g) γ q q n k r g
def SecureTQ (red : (G : Reg XQ Y) → (Num → Com) → Clock → QP G (TimedOn ι) Ans Forgery → (n k r g : Nat) → QRed) : Prop :=
  ∀ (G : Reg XQ Y) (W : Num → Com) (C : Clock) (A : QP G (TimedOn ι) Ans Forgery) (x : ι × Caller Entry) (q n k r g : Nat) (γ : Rat),
    (∀ d, (W d).Fit) → 0 < C.per → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → Plain A → A.Budget (offT B code) 0 0 →
    A.Budget (·.1.cost Cmd.isXof) 1 q → A.Budget (·.1.cost Cmd.isCall) 0 n → A.Budget (·.1.cost Cmd.isMake) 0 k →
    A.Budget (·.1.cost Cmd.isKeyRun) 0 r → A.Budget (·.1.cost Cmd.isKeygen) 0 g →
    BoundedQ ψ (Processor.wins (fun s c => stepT (M c.2) W C s c.1) (start _, {}) (wonT (codeMachine code) W C Fips.verify)
      (A.den fun V => (asXof V).mapQ (.base ·, x))) (red G W C A n k r g) γ q q n k r g

/-! Under adaptive corruption. -/
def SecureA (red : (Num → Com) → AdvA (CmdOn ι) Forgery → Size → RedA) : Prop :=
  ∀ W A z ν γ, Within (some ·.1) W A z ν γ → A.Budget (·.cost (off B code) 0) 0 →
    OneOracle.Bounds φ (chance (adaptive (fun c : CmdOn ι => some c.1) fun W s c => step0 (M c.2) W s c.1) (W, start _, ())
      (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A) 0 (red W A z) z ν γ
def SecureTA (red : (Num → Com) → Clock → AdvA (TimedOn ι) Forgery → Size → RedA) : Prop :=
  ∀ W C A z ν γ, 0 < C.per → Within (·.1.cmd) W A z ν γ → A.Budget (·.cost (offT B code) 0) 0 →
    OneOracle.Bounds φ (chance (adaptive (fun c : TimedOn ι => c.1.cmd) fun W s c => stepT (M c.2) W C s c.1) (W, start _, {})
      (fun o s => wonT (codeMachine code) s.1 C Fips.verify o s.2) A) 0 (red W C A z) z ν γ
def HiddenA (red : (Num → Com) → AdvA (CmdOn ι) Guess → Size → RedA) : Prop := ∀ W A z ν γ, WithinOn B code W A z ν γ →
  OneOracle.Bounds φ (chance (adaptive (fun c : CmdOn ι => some c.1) fun W s c => stepL (M c.2) W s c.1) (W, start _, [])
    (fun o s => .ret (decide (found (codeMachine code) s.1 (s.left, s.2.2) o))) A) (z.g * tieLoss (z.all 0) + checks z ν) (red W A z) z ν γ
def SureA (red : (Num → Com) → AdvA (CmdOn ι) Unit → Size → KemA) : Prop := ∀ W A z ν γ, WithinOn B code W A z ν γ →
  Below (chance (adaptive (fun c : CmdOn ι => some c.1) fun W s c => stepL (M c.2) W s c.1) (W, start _, [])
    (fun _ s => lost s.1 (codeMachine code) (s.left, s.2.2)) A) (z.g * tieLoss (z.all 0) + checks z ν) (red W A z) z 0 γ
def StrongA (red : (Num → Com) → AdvA (CmdOn ι) Many → Size → RedM) : Prop := ∀ W A z ν γ, Within (some ·.1) W A z ν γ →
  A.Budget (·.cost (off B code) 0) 0 →
  OneOracle.BoundsM φ (chance (adaptive (fun c : CmdOn ι => some c.1) fun W s c => stepM (M c.2) W s c.1) (W, start _, [])
    (fun o s => wonM (codeMachine code) Fips.verify (More (z.n + 1) o s) o s) A) (red W A z) z ν γ

/-! With key generations counted by run. -/
def SecureP (red : Nat → (Num → Com) → Prog (CmdOn ι) Ans Forgery → (n k r g : Nat) → Red) : Prop :=
  ∀ (m : Nat) (W : Num → Com) (A : Prog (CmdOn ι) Ans Forgery) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Stays W m → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    Bounded φ (Processor.wins (fun w c => step (M c.2) W w c.1) (start _)
      (fun o w => won (codeMachine code) W w Fips.verify o) A) (red m W A n k r g) γ q n k r (g / m)
def SecurePQ (red : Nat → (G : Reg XQ Y) → (Num → Com) → QP G (CmdOn ι) Ans Forgery → (n k r g : Nat) → QRed) : Prop :=
  ∀ (m : Nat) (G : Reg XQ Y) (W : Num → Com) (A : QP G (CmdOn ι) Ans Forgery) (x : ι × Caller Entry) (q n k r g : Nat) (γ : Rat),
    (∀ d, (W d).Fit) → Stays W m → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → Plain A → A.Budget (off B code) 0 0 → A.Budget (·.1.isXof) 1 q →
    A.Budget (·.1.isCall) 0 n → A.Budget (·.1.isMake) 0 k → A.Budget (·.1.isKeyRun) 0 r → A.Budget (·.1.isKeygen) 0 g →
    BoundedQ ψ (Processor.wins (fun w c => step (M c.2) W w c.1) (start _)
      (fun o w => won (codeMachine code) W w Fips.verify o) (A.den fun V => (asXof V).mapQ (·, x))) (red m G W A n k r g) γ q q n k r (g / m)
def SecureG (red : Nat → (Num → Com) → AdvA (CmdOn ι) Forgery → Size → RedA) : Prop :=
  ∀ m W A z ν γ, Stays W m → Within (some ·.1) W A z ν γ → A.Budget (·.cost (off B code) 0) 0 →
    OneOracle.Bounds φ (chance (adaptive (fun c : CmdOn ι => some c.1) fun W s c => step0 (M c.2) W s c.1) (W, start _, ())
      (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A) 0 (red m W A z) (z.per m) ν γ
def SecureTG (red : Nat → (Num → Com) → Clock → AdvA (TimedOn ι) Forgery → Size → RedA) : Prop :=
  ∀ m W C A z ν γ, Stays W m → 0 < C.per → Within (·.1.cmd) W A z ν γ → A.Budget (·.cost (offT B code) 0) 0 →
    OneOracle.Bounds φ (chance (adaptive (fun c : TimedOn ι => c.1.cmd) fun W s c => stepT (M c.2) W C s c.1) (W, start _, {})
      (fun o s => wonT (codeMachine code) s.1 C Fips.verify o s.2) A) 0 (red m W C A z) (z.per m) ν γ

/-- On the machine of the chosen programs, these are the statements of those files. -/
theorem same : let m := machine B code
    Secure φ B code m = OneOracle.SecureOn φ B code ∧ SecureT φ B code m = OneOracle.SecureOnT φ B code ∧ Hidden φ B code m = OneOracle.HiddenOn φ B code ∧
    Sure B code m = SureOn B code ∧ SecureQ ψ B code m = OneOracle.SecureOnQ ψ B code ∧ SecureTQ ψ B code m = OneOracle.SecureOnTQ ψ B code ∧
    SecureA φ B code m = OneOracle.SecureOnA φ B code ∧ SecureTA φ B code m = OneOracle.SecureOnTA φ B code ∧
    HiddenA φ B code m = OneOracle.HiddenOnA φ B code ∧ SureA B code m = SureOnA B code ∧ StrongA φ B code m = OneOracle.StrongOnA φ B code ∧
    SecureP φ B code m = OneOracle.SecurePOn φ B code ∧ SecurePQ ψ B code m = OneOracle.SecurePOnQ ψ B code ∧
    SecureG φ B code m = OneOracle.SecureOnG φ B code ∧ SecureTG φ B code m = OneOracle.SecureOnTG φ B code ∧
    m = machineBy code (chosen B code) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Threshold.Moulin.Free

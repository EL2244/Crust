import Steps.Play
import MoulinBinary.QStmt
import MoulinBinary.ClockQStmt
import MoulinBinary.SureStmt
import MoulinBinary.HiddenStmt
/-! The games on binaries for all programs that follow the relation. The statements are those of MoulinBinary, with the machine as a parameter (theorem `same`). -/
namespace Threshold.Moulin.Free
open Skel Skel.Q Classical Processor
open E2E (Y advMLWE succSTM)

variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
/-- As machine. -/
def machineBy (X : Callee ι Entry) (x : ι × Caller Entry) : Machine XQ Lang.Store := { codeMachine code with
  exec e s y := (X x e [s.1, s.2, y.inp, y.msg, y.priv, y.coins]).map (settle s) }

variable (M : ι × Caller Entry → Machine XQ Lang.Store)
def Secure (red : (Num → Com) → Prog (CmdOn ι) Ans Forgery → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans Forgery) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 120 → n ≤ 2 ^ 59 →
    A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    let all := q + 2 ^ 33 * (n + 1)
    let R := red W A n k r g
    Processor.wins (fun w c => step (M c.2) W w c.1) (start _) (fun o w => won (codeMachine code) W w Fips.verify o) A ≤
      21 / 20 * (g * (38 / 25 * (advMLWE R.dist + succSTM R.solve) + 1 / 2 ^ 195 + seeds all n) + advKem k r R.kem + delta γ all n (k * r)) ∧
    (∀ sb M t, Prog.Budget (fun _ => 1) (R.solve sb M t) all) ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) R.kem (2 ^ 9 * n)
def SecureQ (red : (G : Reg XQ Y) → (Num → Com) → QP G (CmdOn ι) Ans Forgery → (n k r g : Nat) → QRed) : Prop :=
  ∀ (G : Reg XQ Y) (W : Num → Com) (A : QP G (CmdOn ι) Ans Forgery) (x : ι × Caller Entry) (q n k r g : Nat) (γ : Rat),
    (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 120 → n ≤ 2 ^ 59 → Plain A → A.Budget (off B code) 0 0 → A.Budget (·.1.isXof) 1 q →
    A.Budget (·.1.isCall) 0 n → A.Budget (·.1.isMake) 0 k → A.Budget (·.1.isKeyRun) 0 r → A.Budget (·.1.isKeygen) 0 g →
    let all := q + 2 ^ 32 * (n + 1)
    let R := red G W A n k r g
    (Large fun z => Large fun z' => Processor.wins (fun w c => step (M c.2) W w c.1) (start _)
        (fun o w => won (codeMachine code) W w Fips.verify o) (A.den fun U => (asXof U).mapQ (·, x)) ≤
      21 / 20 * (21 / 20 * g * (77 / 50 * R.adv z z' + 1 / 2 ^ 194) + advKem k r R.kem + deltaQ γ all n (k * r) g)) ∧
    (∀ g g' E M t, ((R.dist g g' E M t).Budget (fun _ => 1) 1 all ∧ (R.solve g g' E M t).Budget (fun _ => 1) 1 all) ∧
      (R.dist g g' E M t).Budget (fun _ => 0) 1 q ∧ (R.solve g g' E M t).Budget (fun _ => 0) 1 q) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) R.kem (2 ^ 9 * n)
def SecureT (red : (Num → Com) → Clock → Prog (TimedOn ι) Ans Forgery → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (C : Clock) (A : Prog (TimedOn ι) Ans Forgery) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → 0 < C.per → Spread γ →
    q ≤ 2 ^ 120 → n ≤ 2 ^ 59 → A.Budget (offT B code) 0 → A.Budget (·.1.cost Cmd.isXof) q → A.Budget (·.1.cost Cmd.isCall) n →
    A.Budget (·.1.cost Cmd.isMake) k → A.Budget (·.1.cost Cmd.isKeyRun) r → A.Budget (·.1.cost Cmd.isKeygen) g →
    let all := q + 2 ^ 33 * (n + 1)
    let R := red W C A n k r g
    Processor.wins (fun s c => stepT (M c.2) W C s c.1) (start _, {}) (wonT (codeMachine code) W C Fips.verify) A ≤
      21 / 20 * (g * (38 / 25 * (advMLWE R.dist + succSTM R.solve) + 1 / 2 ^ 195 + seeds all n) + advKem k r R.kem + delta γ all n (k * r)) ∧
    (∀ sb M t, Prog.Budget (fun _ => 1) (R.solve sb M t) all) ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) R.kem (2 ^ 9 * n)
def SecureTQ (red : (G : Reg XQ Y) → (Num → Com) → Clock → QP G (TimedOn ι) Ans Forgery → (n k r g : Nat) → QRed) : Prop :=
  ∀ (G : Reg XQ Y) (W : Num → Com) (C : Clock) (A : QP G (TimedOn ι) Ans Forgery) (x : ι × Caller Entry) (q n k r g : Nat) (γ : Rat),
    (∀ d, (W d).Fit) → 0 < C.per → Spread γ → q ≤ 2 ^ 120 → n ≤ 2 ^ 59 → Plain A → A.Budget (offT B code) 0 0 →
    A.Budget (·.1.cost Cmd.isXof) 1 q → A.Budget (·.1.cost Cmd.isCall) 0 n → A.Budget (·.1.cost Cmd.isMake) 0 k →
    A.Budget (·.1.cost Cmd.isKeyRun) 0 r → A.Budget (·.1.cost Cmd.isKeygen) 0 g →
    let all := q + 2 ^ 32 * (n + 1)
    let R := red G W C A n k r g
    (Large fun z => Large fun z' => Processor.wins (fun s c => stepT (M c.2) W C s c.1) (start _, {})
        (wonT (codeMachine code) W C Fips.verify) (A.den fun U => (asXof U).mapQ (.base ·, x)) ≤
      21 / 20 * (21 / 20 * g * (77 / 50 * R.adv z z' + 1 / 2 ^ 194) + advKem k r R.kem + deltaQ γ all n (k * r) g)) ∧
    (∀ g g' E M t, ((R.dist g g' E M t).Budget (fun _ => 1) 1 all ∧ (R.solve g g' E M t).Budget (fun _ => 1) 1 all) ∧
      (R.dist g g' E M t).Budget (fun _ => 0) 1 q ∧ (R.solve g g' E M t).Budget (fun _ => 0) 1 q) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) R.kem (2 ^ 9 * n)
def Sure (red : (Num → Com) → Prog (CmdOn ι) Ans Unit → (n k r g : Nat) → KemAdv) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans Unit) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 120 → n ≤ 2 ^ 59 →
    A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    Processor.wins (fun s c => stepL (M c.2) W s c.1) (start _, []) (fun _ s => lost W (codeMachine code) s) A ≤
      21 / 20 * (g / 2 ^ 146 + advKem k r (red W A n k r g) + delta γ (q + 2 ^ 33 * (n + 1)) n (k * r)) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)
def Hidden (red : (Num → Com) → Prog (CmdOn ι) Ans Guess → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans Guess) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 120 → n ≤ 2 ^ 59 →
    A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    let all := q + 2 ^ 33 * (n + 1)
    let R := red W A n k r g
    Processor.wins (fun s c => stepL (M c.2) W s c.1) (start _, []) (fun o s => .ret (decide (found (codeMachine code) W s o))) A ≤
      21 / 20 * (g * (38 / 25 * (advMLWE R.dist + succSTM R.solve) + 1 / 2 ^ 195 + seeds all n) + (g / 2 ^ 146 + n / 2 ^ 249) +
        advKem k r R.kem + delta γ all n (k * r)) ∧
    (∀ sb M t, Prog.Budget (fun _ => 1) (R.solve sb M t) all) ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) R.kem (2 ^ 9 * n)

/-- On the machine of the chosen programs, these are the statements of those files. -/
theorem same : let m := machine B code
    Secure B code m = SecureOn B code ∧ SecureQ B code m = SecureOnQ B code ∧ SecureT B code m = SecureOnT B code ∧
    SecureTQ B code m = SecureOnTQ B code ∧ Sure B code m = SureOn B code ∧ Hidden B code m = HiddenOn B code ∧
    m = machineBy code (chosen B code) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Threshold.Moulin.Free

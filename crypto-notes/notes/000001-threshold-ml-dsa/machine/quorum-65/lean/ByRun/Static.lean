import ByRun.Stmt
import MoulinBinary.QStmt
/-! The statements under static corruption, with g / m for g in the bound. -/
namespace Threshold.Moulin.ByRun
open Skel Processor
open E2E (Y advMLWE succSTM)

def Secure (code : Entry → Lang.Proc) (red : Nat → (Num → Com) → Adv XQ → (n k r g : Nat) → Red) : Prop :=
  ∀ (m : Nat) (W : Num → Com) (A : Adv XQ) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Stays W m → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    Prog.Budget Cmd.isXof A q → Prog.Budget Cmd.isCall A n → Prog.Budget Cmd.isMake A k → Prog.Budget Cmd.isKeyRun A r →
    Prog.Budget Cmd.isKeygen A g →
    let all := q + 2 ^ 33 * (n + 1)
    let B := red m W A n k r g
    succ (codeMachine code) W Fips.verify A ≤
      21 / 20 * ((g / m : Nat) * (153 / 100 * (advMLWE B.dist + succSTM B.solve) + 1 / 2 ^ 195 + seeds all n) + advKem k r B.kem + delta γ all n (k * r)) ∧
    (∀ sb M t, Prog.Budget (fun _ => 1) (B.solve sb M t) all) ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) B.kem (2 ^ 9 * n)
def SecureOn {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
    (red : Nat → (Num → Com) → Prog (CmdOn ι) Ans Forgery → (n k r g : Nat) → Red) : Prop :=
  ∀ (m : Nat) (W : Num → Com) (A : Prog (CmdOn ι) Ans Forgery) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Stays W m → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    let all := q + 2 ^ 33 * (n + 1)
    let R := red m W A n k r g
    Processor.wins (fun w c => step (machine B code c.2) W w c.1) (start _) (fun o w => won (codeMachine code) W w Fips.verify o) A ≤
      21 / 20 * ((g / m : Nat) * (153 / 100 * (advMLWE R.dist + succSTM R.solve) + 1 / 2 ^ 195 + seeds all n) + advKem k r R.kem + delta γ all n (k * r)) ∧
    (∀ sb M t, Prog.Budget (fun _ => 1) (R.solve sb M t) all) ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) R.kem (2 ^ 9 * n)
open Skel.Q Classical
def SecureQ (code : Entry → Lang.Proc) (red : Nat → (G : Reg XQ Y) → (Num → Com) → QAdv G → (n k r g : Nat) → QRed) : Prop :=
  ∀ (m : Nat) (G : Reg XQ Y) (W : Num → Com) (A : QAdv G) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Stays W m → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    Plain A → A.Budget Cmd.isXof 1 q → A.Budget Cmd.isCall 0 n → A.Budget Cmd.isMake 0 k → A.Budget Cmd.isKeyRun 0 r →
    A.Budget Cmd.isKeygen 0 g →
    let all := q + 2 ^ 32 * (n + 1)
    let B := red m G W A n k r g
    (Large fun z => Large fun z' => succ (codeMachine code) W Fips.verify (A.den asXof) ≤
      21 / 20 * (21 / 20 * (g / m : Nat) * (159 / 100 * B.adv z z' + 1 / 2 ^ 194) + advKem k r B.kem + deltaQ γ q all n (k * r) (g / m : Nat))) ∧
    (∀ g g' E M t, ((B.dist g g' E M t).Budget (fun _ => 1) 1 all ∧ (B.solve g g' E M t).Budget (fun _ => 1) 1 all) ∧
      (B.dist g g' E M t).Budget (fun _ => 0) 1 q ∧ (B.solve g g' E M t).Budget (fun _ => 0) 1 q) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) B.kem (2 ^ 9 * n)
def SecureOnQ {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
    (red : Nat → (G : Reg XQ Y) → (Num → Com) → QP G (CmdOn ι) Ans Forgery → (n k r g : Nat) → QRed) : Prop :=
  ∀ (m : Nat) (G : Reg XQ Y) (W : Num → Com) (A : QP G (CmdOn ι) Ans Forgery) (x : ι × Caller Entry) (q n k r g : Nat) (γ : Rat),
    (∀ d, (W d).Fit) → Stays W m → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → Plain A → A.Budget (off B code) 0 0 → A.Budget (·.1.isXof) 1 q →
    A.Budget (·.1.isCall) 0 n → A.Budget (·.1.isMake) 0 k → A.Budget (·.1.isKeyRun) 0 r → A.Budget (·.1.isKeygen) 0 g →
    let all := q + 2 ^ 32 * (n + 1)
    let R := red m G W A n k r g
    (Large fun z => Large fun z' => Processor.wins (fun w c => step (machine B code c.2) W w c.1) (start _)
        (fun o w => won (codeMachine code) W w Fips.verify o) (A.den fun U => (asXof U).mapQ (·, x)) ≤
      21 / 20 * (21 / 20 * (g / m : Nat) * (159 / 100 * R.adv z z' + 1 / 2 ^ 194) + advKem k r R.kem + deltaQ γ q all n (k * r) (g / m : Nat))) ∧
    (∀ g g' E M t, ((R.dist g g' E M t).Budget (fun _ => 1) 1 all ∧ (R.solve g g' E M t).Budget (fun _ => 1) 1 all) ∧
      (R.dist g g' E M t).Budget (fun _ => 0) 1 q ∧ (R.solve g g' E M t).Budget (fun _ => 0) 1 q) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) R.kem (2 ^ 9 * n)
end Threshold.Moulin.ByRun

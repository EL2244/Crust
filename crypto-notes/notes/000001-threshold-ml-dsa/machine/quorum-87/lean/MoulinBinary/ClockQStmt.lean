import MoulinBinary.ClockStmt
import Moulin.ClockQ
/-! Security of machine code with a clock, against adversaries that call the three functions in superposition. -/
namespace Threshold.Moulin
open Skel Skel.Q Classical Processor
open E2E (Y)

/-- As SecureTQ, on the binaries B. Calls of the oracles are commands that do not read x. -/
def SecureOnTQ {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
    (red : (G : Reg XQ Y) → (Num → Com) → Clock → QP G (TimedOn ι) Ans Forgery → (n k r g : Nat) → QRed) : Prop :=
  ∀ (G : Reg XQ Y) (W : Num → Com) (C : Clock) (A : QP G (TimedOn ι) Ans Forgery) (x : ι × Caller Entry) (q n k r g : Nat) (γ : Rat),
    (∀ d, (W d).Fit) → 0 < C.per → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → Plain A → A.Budget (offT B code) 0 0 →
    A.Budget (·.1.cost Cmd.isXof) 1 q → A.Budget (·.1.cost Cmd.isCall) 0 n → A.Budget (·.1.cost Cmd.isMake) 0 k →
    A.Budget (·.1.cost Cmd.isKeyRun) 0 r → A.Budget (·.1.cost Cmd.isKeygen) 0 g →
    let all := q + 2 ^ 32 * (n + 1)
    let R := red G W C A n k r g
    (Large fun z => Large fun z' => Processor.wins (fun s c => stepT (machine B code c.2) W C s c.1) (start _, {})
        (wonT (codeMachine code) W C Fips.verify) (A.den fun U => (asXof U).mapQ (.base ·, x)) ≤
      21 / 20 * (21 / 20 * g * (141 / 100 * R.adv z z' + 1 / 2 ^ 258) + advKem k r R.kem + deltaQ γ q all n (k * r) g)) ∧
    (∀ g g' E M t, ((R.dist g g' E M t).Budget (fun _ => 1) 1 all ∧ (R.solve g g' E M t).Budget (fun _ => 1) 1 all) ∧
      (R.dist g g' E M t).Budget (fun _ => 0) 1 q ∧ (R.solve g g' E M t).Budget (fun _ => 0) 1 q) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) R.kem (2 ^ 9 * n)

end Threshold.Moulin

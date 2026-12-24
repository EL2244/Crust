import MoulinBinary.QStmt
/-! The bounds on forgeries against the work, for machine code. -/
namespace Threshold.Moulin
open Skel Skel.Q Processor
open E2E (Y advMLWE succSTM)

variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
/-- As Priced and PricedQ, on the binaries B. -/
def PricedOn (red : (Num → Com) → Prog (CmdOn ι) Ans Forgery → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans Forgery) (q n k r g : Nat) (γ : Rat),
    let all : Nat := q + 2 ^ 33 * (n + 1); let R := red W A n k r g
    (∀ d, (W d).Fit) → Spread γ → all ≤ 2 ^ 252 → n ≤ 2 ^ 59 → k + r ≤ n → k * r ≤ 2 ^ 24 → (k * r : Nat) * γ ≤ 1 / 2 ^ 232 → γ ≤ 1 / 2 ^ 232 →
    A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    Processor.wins (fun w c => step (machine B code c.2) W w c.1) (start _) (fun o w => won (codeMachine code) W w Fips.verify o) A ≤
      21 / 20 * (g * (153 / 100 * (advMLWE R.dist + succSTM R.solve)) + advKem k r R.kem) + (g / 2 ^ 194 + all * (1 / 2 ^ 253 + g / 2 ^ 259))
def PricedOnQ (red : (G : Reg XQ Y) → (Num → Com) → QP G (CmdOn ι) Ans Forgery → (n k r g : Nat) → QRed) : Prop :=
  ∀ (G : Reg XQ Y) (W : Num → Com) (A : QP G (CmdOn ι) Ans Forgery) (x : ι × Caller Entry) (q n k r g : Nat) (γ : Rat),
    let all : Nat := q + 2 ^ 32 * (n + 1); let R := red G W A n k r g
    (∀ d, (W d).Fit) → Spread γ → all ≤ 2 ^ 252 → n ≤ 2 ^ 59 → k * r ≤ 2 ^ 24 → γ ≤ 1 / 2 ^ 235 → Plain A → A.Budget (off B code) 0 0 →
    A.Budget (·.1.isXof) 1 q → A.Budget (·.1.isCall) 0 n → A.Budget (·.1.isMake) 0 k → A.Budget (·.1.isKeyRun) 0 r → A.Budget (·.1.isKeygen) 0 g →
    Large fun z => Large fun z' => Processor.wins (fun w c => step (machine B code c.2) W w c.1) (start _)
        (fun o w => won (codeMachine code) W w Fips.verify o) (A.den fun U => (asXof U).mapQ (·, x)) ≤
      21 / 20 * (21 / 20 * g * (159 / 100 * R.adv z z') + advKem k r R.kem) + (all : Rat) ^ 2 * (1 / 2 ^ 246 + g / 2 ^ 252)
end Threshold.Moulin

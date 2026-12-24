import ByRun.Static
/-! The six priced statements, with g / m for g in the bound. -/
namespace Threshold.Moulin.ByRun
open Skel Skel.Q Processor
open E2E (Y advMLWE succSTM)
open E2E.AK (advOpen)

def PricedA (code : Entry → Lang.Proc) (red : Nat → (Num → Com) → AdvA (Cmd XQ) Forgery → Size → RedA) : Prop :=
  ∀ m W A z γ, Stays W m → Within some W A z (2 ^ 127) γ → z.all 0 ≤ 2 ^ 252 → z.u ≤ z.n → z.k + z.r ≤ z.n → z.k * z.r ≤ 2 ^ 24 →
    (z.k * z.r : Nat) * γ ≤ 1 / 2 ^ 232 → γ ≤ 1 / 2 ^ 253 → let B := red m W A z
    chance (stepA (codeMachine code)) (W, start _, ()) (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A ≤
      21 / 20 * ((z.g / m : Nat) * (153 / 100 * (advMLWE B.dist + succSTM B.solve)) + advOpen mlkem z.k z.r B.kem) + ((z.g / m : Nat) / 2 ^ 194 + z.all 0 * (1 / 2 ^ 252 + (z.g / m : Nat) / 2 ^ 259))
def PricedOnA {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc) (red : Nat → (Num → Com) → AdvA (CmdOn ι) Forgery → Size → RedA) : Prop :=
  ∀ m W A z γ, Stays W m → Within (some ·.1) W A z (2 ^ 127) γ → A.Budget (·.cost (off B code) 0) 0 → z.all 0 ≤ 2 ^ 252 → z.u ≤ z.n → z.k + z.r ≤ z.n →
    z.k * z.r ≤ 2 ^ 24 → (z.k * z.r : Nat) * γ ≤ 1 / 2 ^ 232 → γ ≤ 1 / 2 ^ 253 → let R := red m W A z
    chance (stepOnA B code) (W, start _, ()) (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A ≤
      21 / 20 * ((z.g / m : Nat) * (153 / 100 * (advMLWE R.dist + succSTM R.solve)) + advOpen mlkem z.k z.r R.kem) + ((z.g / m : Nat) / 2 ^ 194 + z.all 0 * (1 / 2 ^ 252 + (z.g / m : Nat) / 2 ^ 259))
def Priced (code : Entry → Lang.Proc) (red : Nat → (Num → Com) → Adv XQ → (n k r g : Nat) → Red) : Prop :=
  ∀ (m : Nat) (W : Num → Com) (A : Adv XQ) (q n k r g : Nat) (γ : Rat),
    let all : Nat := q + 2 ^ 33 * (n + 1); let B := red m W A n k r g
    (∀ d, (W d).Fit) → Stays W m → Spread γ → all ≤ 2 ^ 252 → n ≤ 2 ^ 59 → k + r ≤ n → k * r ≤ 2 ^ 24 → (k * r : Nat) * γ ≤ 1 / 2 ^ 232 → γ ≤ 1 / 2 ^ 232 →
    A.Budget Cmd.isXof q → A.Budget Cmd.isCall n → A.Budget Cmd.isMake k → A.Budget Cmd.isKeyRun r → A.Budget Cmd.isKeygen g →
    succ (codeMachine code) W Fips.verify A ≤
      21 / 20 * ((g / m : Nat) * (153 / 100 * (advMLWE B.dist + succSTM B.solve)) + advKem k r B.kem) + ((g / m : Nat) / 2 ^ 194 + all * (1 / 2 ^ 253 + (g / m : Nat) / 2 ^ 259))
def PricedQ (code : Entry → Lang.Proc) (red : Nat → (G : Reg XQ Y) → (Num → Com) → QAdv G → (n k r g : Nat) → QRed) : Prop :=
  ∀ (m : Nat) (G : Reg XQ Y) (W : Num → Com) (A : QAdv G) (q n k r g : Nat) (γ : Rat),
    let all : Nat := q + 2 ^ 32 * (n + 1); let B := red m G W A n k r g
    (∀ d, (W d).Fit) → Stays W m → Spread γ → all ≤ 2 ^ 252 → n ≤ 2 ^ 59 → k * r ≤ 2 ^ 24 → γ ≤ 1 / 2 ^ 235 → Plain A →
    A.Budget Cmd.isXof 1 q → A.Budget Cmd.isCall 0 n → A.Budget Cmd.isMake 0 k → A.Budget Cmd.isKeyRun 0 r → A.Budget Cmd.isKeygen 0 g →
    Large fun z => Large fun z' => succ (codeMachine code) W Fips.verify (A.den asXof) ≤
      21 / 20 * (21 / 20 * (g / m : Nat) * (159 / 100 * B.adv z z') + advKem k r B.kem) + (all : Rat) ^ 2 * (1 / 2 ^ 246 + (g / m : Nat) / 2 ^ 252)
variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
def PricedOn (red : Nat → (Num → Com) → Prog (CmdOn ι) Ans Forgery → (n k r g : Nat) → Red) : Prop :=
  ∀ (m : Nat) (W : Num → Com) (A : Prog (CmdOn ι) Ans Forgery) (q n k r g : Nat) (γ : Rat),
    let all : Nat := q + 2 ^ 33 * (n + 1); let R := red m W A n k r g
    (∀ d, (W d).Fit) → Stays W m → Spread γ → all ≤ 2 ^ 252 → n ≤ 2 ^ 59 → k + r ≤ n → k * r ≤ 2 ^ 24 → (k * r : Nat) * γ ≤ 1 / 2 ^ 232 → γ ≤ 1 / 2 ^ 232 →
    A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    Processor.wins (fun w c => step (machine B code c.2) W w c.1) (start _) (fun o w => won (codeMachine code) W w Fips.verify o) A ≤
      21 / 20 * ((g / m : Nat) * (153 / 100 * (advMLWE R.dist + succSTM R.solve)) + advKem k r R.kem) + ((g / m : Nat) / 2 ^ 194 + all * (1 / 2 ^ 253 + (g / m : Nat) / 2 ^ 259))
def PricedOnQ (red : Nat → (G : Reg XQ Y) → (Num → Com) → QP G (CmdOn ι) Ans Forgery → (n k r g : Nat) → QRed) : Prop :=
  ∀ (m : Nat) (G : Reg XQ Y) (W : Num → Com) (A : QP G (CmdOn ι) Ans Forgery) (x : ι × Caller Entry) (q n k r g : Nat) (γ : Rat),
    let all : Nat := q + 2 ^ 32 * (n + 1); let R := red m G W A n k r g
    (∀ d, (W d).Fit) → Stays W m → Spread γ → all ≤ 2 ^ 252 → n ≤ 2 ^ 59 → k * r ≤ 2 ^ 24 → γ ≤ 1 / 2 ^ 235 → Plain A → A.Budget (off B code) 0 0 →
    A.Budget (·.1.isXof) 1 q → A.Budget (·.1.isCall) 0 n → A.Budget (·.1.isMake) 0 k → A.Budget (·.1.isKeyRun) 0 r → A.Budget (·.1.isKeygen) 0 g →
    Large fun z => Large fun z' => Processor.wins (fun w c => step (machine B code c.2) W w c.1) (start _)
        (fun o w => won (codeMachine code) W w Fips.verify o) (A.den fun U => (asXof U).mapQ (·, x)) ≤
      21 / 20 * (21 / 20 * (g / m : Nat) * (159 / 100 * R.adv z z') + advKem k r R.kem) + (all : Rat) ^ 2 * (1 / 2 ^ 246 + (g / m : Nat) / 2 ^ 252)
end Threshold.Moulin.ByRun

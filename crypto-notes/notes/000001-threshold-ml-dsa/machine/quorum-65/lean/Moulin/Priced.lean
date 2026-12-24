import Moulin.QStmt
/-! The bounds on forgeries with all small terms as one term in the work. -/
namespace Threshold.Moulin
open Skel Skel.Q
open E2E (Y advMLWE succSTM)

/-- Secure for small γ and at most 2^24 ciphertexts. -/
def Priced (code : Entry → Lang.Proc) (red : (Num → Com) → Adv XQ → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (A : Adv XQ) (q n k r g : Nat) (γ : Rat),
    let all : Nat := q + 2 ^ 33 * (n + 1); let B := red W A n k r g
    (∀ d, (W d).Fit) → Spread γ → all ≤ 2 ^ 252 → n ≤ 2 ^ 59 → k + r ≤ n → k * r ≤ 2 ^ 24 → (k * r : Nat) * γ ≤ 1 / 2 ^ 232 → γ ≤ 1 / 2 ^ 232 →
    A.Budget Cmd.isXof q → A.Budget Cmd.isCall n → A.Budget Cmd.isMake k → A.Budget Cmd.isKeyRun r → A.Budget Cmd.isKeygen g →
    succ (codeMachine code) W Fips.verify A ≤
      21 / 20 * (g * (153 / 100 * (advMLWE B.dist + succSTM B.solve)) + advKem k r B.kem) + (g / 2 ^ 194 + all * (1 / 2 ^ 253 + g / 2 ^ 259))
/-- The same for SecureQ. -/
def PricedQ (code : Entry → Lang.Proc) (red : (G : Reg XQ Y) → (Num → Com) → QAdv G → (n k r g : Nat) → QRed) : Prop :=
  ∀ (G : Reg XQ Y) (W : Num → Com) (A : QAdv G) (q n k r g : Nat) (γ : Rat),
    let all : Nat := q + 2 ^ 32 * (n + 1); let B := red G W A n k r g
    (∀ d, (W d).Fit) → Spread γ → all ≤ 2 ^ 252 → n ≤ 2 ^ 59 → k * r ≤ 2 ^ 24 → γ ≤ 1 / 2 ^ 235 → Plain A →
    A.Budget Cmd.isXof 1 q → A.Budget Cmd.isCall 0 n → A.Budget Cmd.isMake 0 k → A.Budget Cmd.isKeyRun 0 r → A.Budget Cmd.isKeygen 0 g →
    Large fun z => Large fun z' => succ (codeMachine code) W Fips.verify (A.den asXof) ≤
      21 / 20 * (21 / 20 * g * (159 / 100 * B.adv z z') + advKem k r B.kem) + (all : Rat) ^ 2 * (1 / 2 ^ 246 + g / 2 ^ 252)
end Threshold.Moulin

import Moulin.Clock
import Moulin.QStmt
/-! The game with a clock, against adversaries that call the three functions in superposition. -/
namespace Threshold.Moulin
open Skel Skel.Q Classical
open E2E (Y)

/-- As SecureQ, for all clocks. -/
def SecureTQ (code : Entry → Lang.Proc)
    (red : (G : Reg XQ Y) → (Num → Com) → Clock → QP G (Timed XQ) Ans Forgery → (n k r g : Nat) → QRed) : Prop :=
  ∀ (G : Reg XQ Y) (W : Num → Com) (C : Clock) (A : QP G (Timed XQ) Ans Forgery) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → 0 < C.per →
    Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → Plain A → A.Budget (·.cost Cmd.isXof) 1 q → A.Budget (·.cost Cmd.isCall) 0 n →
    A.Budget (·.cost Cmd.isMake) 0 k → A.Budget (·.cost Cmd.isKeyRun) 0 r → A.Budget (·.cost Cmd.isKeygen) 0 g →
    let all := q + 2 ^ 32 * (n + 1)
    let B := red G W C A n k r g
    (Large fun z => Large fun z' => ((((A.den fun U => (asXof U).mapQ .base).via (stepT (codeMachine code) W C) (start _, {})).bind
        fun s => wonT (codeMachine code) W C Fips.verify s.1 s.2).run (lazy (MM.univ Y)) []).Pr (·.1) ≤
      21 / 20 * (21 / 20 * g * (141 / 100 * B.adv z z' + 1 / 2 ^ 258) + advKem k r B.kem + deltaQ γ q all n (k * r) g)) ∧
    (∀ g g' E M t, ((B.dist g g' E M t).Budget (fun _ => 1) 1 all ∧ (B.solve g g' E M t).Budget (fun _ => 1) 1 all) ∧
      (B.dist g g' E M t).Budget (fun _ => 0) 1 q ∧ (B.solve g g' E M t).Budget (fun _ => 0) 1 q) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) B.kem (2 ^ 9 * n)
end Threshold.Moulin

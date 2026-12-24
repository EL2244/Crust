import Moulin.Sound
/-! The third statement: no whole share of s_1 in a reported sharing is found. -/
namespace Threshold.Moulin
open Skel Classical
open E2E (Y advMLWE succSTM)

/-- A party, a number among its stored shares (0 is the newest), and bytes. -/
abbrev Guess := Id × Nat × Octets
/-- The flag is set; or there is no session with no good party, a party of the committee has reported the name of this stored share,
and the bytes are the share of s_1 modulo P or modulo q in its secret part. -/
def found {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (s : World σ × List (Past σ)) (o : Guess) : Prop := s.1.flag = true ∨ ¬ s.1.NoGood W ∧
  ∃ z, (s.1.files.filter (·.1 = o.1))[o.2.1]? = some z ∧ (∃ x ∈ s.2, x.P.who.1 = o.1.1 ∧ ∃ pk, x.Reports m (nameIn z) pk) ∧
    (o.2.2.nat = z.2.2.take 5760 ∨ o.2.2.nat = (z.2.2.drop 13248).take 3840)
/-- As Secure, for this aim, with the terms of Sure. -/
def Hidden (code : Entry → Lang.Proc) (red : (Num → Com) → Prog (Cmd XQ) Ans Guess → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (A : Prog (Cmd XQ) Ans Guess) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    A.Budget Cmd.isXof q → A.Budget Cmd.isCall n → A.Budget Cmd.isMake k → A.Budget Cmd.isKeyRun r → A.Budget Cmd.isKeygen g →
    let all := q + 2 ^ 33 * (n + 1)
    let B := red W A n k r g
    (((A.via (stepL (codeMachine code) W) (start _, [])).map fun s => decide (found (codeMachine code) W s.2 s.1)).run (lazy (MM.univ Y)) []).Pr (·.1) ≤
      21 / 20 * (g * (153 / 100 * (advMLWE B.dist + succSTM B.solve) + 1 / 2 ^ 195 + seeds all n) + (g * tieLoss all + n / 2 ^ 384) +
        advKem k r B.kem + delta γ all n (k * r)) ∧
    (∀ sb M t, Prog.Budget (fun _ => 1) (B.solve sb M t) all) ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) B.kem (2 ^ 9 * n)
end Threshold.Moulin

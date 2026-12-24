import Moulin.Stmt
/-! The fourth statement: unless there is a session with no good party, no show on a claim of an honest party is answered, and both
ends of an honest pair hold one key. -/
namespace Threshold.Moulin
open Skel Classical

/-- A party, the input of a call of a dispute, and the index of a second party of its committee. -/
abbrev Plea := Id × Octets × Nat
/-- The key toward index l in the secret part of a stored share. -/
def keyTo (sec : Bytes) (l : Nat) : Bytes := (sec.drop (17088 + 64 * l)).take 64
/-- The flag is set; or there is no session with no good party, and the call is a show (kind 3) with an honest accuser (byte 131) that
has a public reply or reveals another string than 0, or the newest stored shares of both parties with the name in the input hold
different keys for their pair. -/
def exposed {σ : Type} (W : Num → Com) (w : World σ) (o : Plea) (a : Ans) : Prop := w.flag = true ∨ ¬ w.NoGood W ∧
  ((o.2.1.nat[65]? = some 3 ∧ Honest W (o.1.1, o.2.1.nat.getD 131 0) ∧ ∃ l, a = .seen l ∧
     ((∃ x ∈ replies l, x.1 ≠ []) ∨ ∃ x, .reveal x ∈ l ∧ x ≠ [0])) ∨
   ∃ x y, o.2.2 ≠ o.1.2 ∧ w.input W o.1 .batch 0 o.2.1.nat = some x ∧ w.input W (o.1.1, o.2.2) .batch 0 o.2.1.nat = some y ∧
     keyTo x.2 o.2.2 ≠ keyTo y.2 o.1.2)
/-- The play ends with the call that the adversary names. With the budgets of Secure, the chance of exposed is at most the bound. -/
def Heard (code : Entry → Lang.Proc) (red : (Num → Com) → Prog (Cmd XQ) Ans Plea → (n k r g : Nat) → KemAdv) : Prop :=
  ∀ (W : Num → Com) (A : Prog (Cmd XQ) Ans Plea) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ → q ≤ 2 ^ 252 → n ≤ 2 ^ 59 →
    A.Budget Cmd.isXof q → A.Budget Cmd.isCall n → A.Budget Cmd.isMake k → A.Budget Cmd.isKeyRun r → A.Budget Cmd.isKeygen g →
    (((A.via (step (codeMachine code) W) (start _)).bind fun s => (step (codeMachine code) W s.2 (.hear s.1.1 s.1.2.1)).map fun t =>
      decide (exposed W t.2 s.1 t.1)).run (lazy (MM.univ E2E.Y)) []).Pr (·.1) ≤
      21 / 20 * (advKem k r (red W A n k r g) + delta γ (q + 2 ^ 33 * (n + 3)) (n + 2) (k * r)) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)
end Threshold.Moulin

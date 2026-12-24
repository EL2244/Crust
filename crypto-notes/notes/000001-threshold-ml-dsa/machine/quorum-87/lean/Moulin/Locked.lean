import Moulin.Aligned
/-! The sixth statement: unless a session has no good party, the encrypted shares of responses that free hands out in last calls hold points on
polynomials of degree f. -/
namespace Threshold.Moulin
open Skel E2E MM Fields Classical

variable {σ : Type} (m : Machine XQ σ) (W : Num → Com) (w : World σ)
/-- A process, two strings, a number and a key. -/
abbrev Try := Nat × Octets × Octets × Nat × List FP
/-- Each named process takes a call of e on its store at the end of the play, and SHAKE256 is read at the points pts of number and key:
process, try, replies (none after a fault) and stream. -/
def tries (e : Entry) (pts : Nat → List FP → List Bytes) : List Try → Orc (List (Proc σ × Try × List (Bytes × Bytes) × Bytes))
  | [] => .ret []
  | x :: l => match w.procs[x.1]? with
    | some P => (m.exec e P.store ⟨x.2.1.nat, x.2.2.1.nat, [], []⟩).bind fun v =>
      ((pts x.2.2.2.1 x.2.2.2.2).mapM fun u => (Prog.ask (.shake256, u, 0) .ret : Orc Y)).bind fun ys => (tries e pts l).map
        ((P, x, if v.any (·.isFault) then [] else replies v, flatY ys) :: ·)
    | none => tries e pts l
/-- The honest holders of the run r, as places. -/
noncomputable def good (r : Run) : List Place := ((holders r.2.2.2).filter fun i => Honest W (r.2.1, i)).map (Fin.ofNat 256)
/-- Each encrypted share of a response that free hands out for challenge g of phase number p opens under the given key to zeros and a point on
polynomials of degree f. -/
def EncResps (l : List (Proc σ × Try × List (Bytes × Bytes) × Bytes)) (r : Run) (ns : Bytes) (p g : Nat) : Prop :=
  ∃ (fam : Nat → Place → Fq) (x : Nat → Fq), (∀ t, Fit ptQ (W r.2.1).f (good W r) (fam t) (x t)) ∧
    ∀ y ∈ l, y.1.In W y.1.who r ns → y.2.1.2.2.2.1 = g → y.2.1.2.1.nat = [p, g, 1] ++ encP y.2.1.2.2.2.2 → ∀ z ∈ y.2.2.1, z.1 ≠ [] →
      y.1.who.2 ∈ holders r.2.2.2 ∧ z.1 = List.zipWith (· ^^^ ·) (encRespText (tab 1792 (fam · (Fin.ofNat 256 y.1.who.2)))) y.2.2.2
/-- As Aligned, for up to 128 last calls of free. -/
def Locked (code : Entry → Lang.Proc) (red : (Num → Com) → Prog (Cmd XQ) Threshold.Ans (List Try) → (n k r g : Nat) → KemAdv) : Prop :=
  ∀ (W : Num → Com) (A : Prog (Cmd XQ) Threshold.Ans (List Try)) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ →
    q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → A.Budget Cmd.isXof q → A.Budget Cmd.isCall n → A.Budget Cmd.isMake k → A.Budget Cmd.isKeyRun r →
    A.Budget Cmd.isKeygen g → let all := q + 2 ^ 33 * (n + 129)
    (((A.via (step (codeMachine code) W) (start _)).bind fun s => (tries (codeMachine code) s.2 .free (fun g x => tab 85 (encRespPt g x)) (s.1.take 128)).map fun l =>
      decide (s.2.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨ ¬ s.2.NoGood W ∧ ∃ r ns p g, ¬ EncResps W l r ns p g)).run (lazy (MM.univ Y)) []).Pr (·.1) ≤
      21 / 20 * (advKem k r (red W A n k r g) + delta γ all (n + 128) (k * r)) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)
end Threshold.Moulin

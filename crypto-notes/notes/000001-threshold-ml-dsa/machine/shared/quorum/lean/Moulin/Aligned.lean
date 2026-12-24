import Moulin.Stmt
import Moulin.Enc
/-! The fifth statement: unless a session has no good party, replies to last calls hold shares on polynomials of degree f. -/
namespace Threshold.Moulin
open Skel E2E MM Fields Classical

variable {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (w : World σ)
/-- Each named process takes a call of phase with two strings, on its store at the end of the play: process, first string and replies, none
after a fault. -/
def answers : List (Nat × Octets × Octets) → Prog Q Y (List (Proc σ × Bytes × List (Bytes × Bytes)))
  | [] => .ret []
  | x :: l => match w.procs[x.1]? with
    | some P => (m.exec .phase P.store ⟨x.2.1.nat, x.2.2.nat, [], []⟩).bind fun v => (answers l).map
        ((P, x.2.1.nat, if v.any (·.isFault) then [] else replies v) :: ·)
    | none => answers l
/-- The replies to step a of phase number p in a session come from holders and start with their points on polynomials of degree f: at step
1, n values before the tags; at step 2, one value. -/
def Aligns (l : List (Proc σ × Bytes × List (Bytes × Bytes))) (r : Run) (ns : Bytes) (p a : Nat) : Prop :=
  let H := holders r.2.2.2
  ∃ (n : Nat) (fam : Nat → Place → FP) (x : Nat → FP),
    (∀ t, Fit ptP (W r.2.1).f ((H.filter fun i => Honest W (r.2.1, i)).map (Fin.ofNat 256)) (fam t) (x t)) ∧
    ∀ y ∈ l, y.1.In W y.1.who r ns → y.2.1.take 2 = [p, a] → ∀ z ∈ y.2.2, z.1 ≠ [] → y.1.who.2 ∈ H ∧ ∃ u rest,
      let i := Fin.ofNat 256 y.1.who.2
      if a = 1 then z.1 = encP (tab n (fam · i)) ++ rest ∧ rest.length = 32 * (H.length - 1) else z.1 = encP [fam 0 i, u] ++ rest
/-- The flag is set; or a last call faults or never replies (a refusal is an empty reply); or each session has a good party, the processes are distinct, and some replies do not align. -/
def astray (o : List (Nat × Octets × Octets)) (l : List (Proc σ × Bytes × List (Bytes × Bytes))) : Prop :=
  w.flag = true ∨ (∃ y ∈ l, y.2.2 = []) ∨ ¬ w.NoGood W ∧ (o.map (·.1)).Nodup ∧ ∃ r ns p, ¬ Aligns W l r ns p 1 ∨ ¬ Aligns W l r ns p 2
/-- The play ends with up to 128 calls that the adversary names. With the budgets of Secure, the chance is at most the terms of the store. -/
def Aligned (code : Entry → Lang.Proc) (red : (Num → Com) → Prog (Cmd XQ) Threshold.Ans (List (Nat × Octets × Octets)) → (n k r g : Nat) → KemAdv) : Prop :=
  ∀ (W : Num → Com) (A : Prog (Cmd XQ) Threshold.Ans (List (Nat × Octets × Octets))) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ →
    q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → A.Budget Cmd.isXof q → A.Budget Cmd.isCall n → A.Budget Cmd.isMake k → A.Budget Cmd.isKeyRun r →
    A.Budget Cmd.isKeygen g →
    (((A.via (step (codeMachine code) W) (start _)).bind fun s => (answers (codeMachine code) s.2 (s.1.take 128)).map fun l =>
      decide (astray W s.2 (s.1.take 128) l)).run (lazy (MM.univ Y)) []).Pr (·.1) ≤
      21 / 20 * (advKem k r (red W A n k r g) + delta γ (q + 2 ^ 33 * (n + 129)) (n + 128) (k * r)) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)
end Threshold.Moulin

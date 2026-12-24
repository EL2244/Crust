import MoulinTables.Proof.Moment.Program

/-! # Lists of runs -/
namespace MoulinTables.Moment
/-- `n` wide cells from `t` on, in narrow cells of width `2 v`, with the totals `T`. -/
structure Seg where (v n : Nat) (t : Int) (T : List Nat)
def Good (S : Setup) : List Seg → Prop
  | [] => True
  | s :: l => S.run s.v s.T s.n s.t (S.spans.map fun _ => 0) = true ∧ Good S l
/-- `Setup.run`, where the later cells are evaluated as a value of their own. -/
def Setup.runEach (S : Setup) (v : Nat) (T : List Nat) : Nat → Int → List Nat → Bool
  | 0, _, acc => Setup.below acc T
  | n + 1, t, acc => S.cell v t acc fun acc => forceI (t + S.wide) fun t => runEach S v T n t acc && true
theorem Setup.run_eq (S : Setup) (v : Nat) (T : List Nat) (n : Nat) : S.run v T n = S.runEach v T n := by
  induction n with
  | zero => rfl
  | succ n ih => funext t acc; simp only [Setup.run, Setup.runEach, ih, Bool.and_true]
end MoulinTables.Moment

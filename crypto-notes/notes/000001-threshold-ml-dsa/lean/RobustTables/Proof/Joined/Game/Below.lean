import RobustTables.Proof.Joined.Game.Plan
import RobustTables.Proof.Run.FoldKeeps
import RobustTables.Proof.Chain.Shown.Fold

/-! # One call of the game below, under fixed functions -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key) (a : Under J C)

variable (J C) in
/-- The seats of the tallies. -/
abbrev Seats := (J.R.tallying C).commits.State × Unit
/-- The true tools, with all oracles passed on. -/
def tools : (z : (Course.Oracle X ⊕ J.R.Extra C) ⊕ J.R.Tool C) → Seats J C → J.R.Below C (Course.Oracle X) Course.Oracle.Val
    (Two (Two Course.Oracle.Val Course.Extra.Val) Course.Tool.Reply z × Seats J C)
  | .inl z, s => (·, s) <$> call (R := Two Course.Oracle.Val Course.Extra.Val) z
  | .inr z, s => Course.trueTools w.1 w.2 z s
theorem below_eq (x : J.R.Calls C) (s : J.Inside C) :
    below U w Q key x s = (fun r => (r.1.1, r.1.2, r.2)) <$> (plainHost U Q key x s.1).serve (tools w) s.2 := by
  unfold below
  congr 2
theorem serve_lift {α : Type} (c : J.R.Below C (Course.Oracle X) Course.Oracle.Val α) (u : Seats J C) : (lift c).serve (tools w) u = (·, u) <$> c := by
  rw [lift, serve_via]
  simp only [serve_call, tools]
  rw [serve_still, via_self]
/-- One step of a run under the true tools. It gives the reply, the record of runs, the pass and the seats. -/
def turned (x : J.R.Turn C) (s : J.Inside C) : PMF ((x.Reply × J.R.Track × Option (p.Party × Name × J.R.Sight)) × Seats J C) :=
  fixed a ((Course.running U s.1.1.1 (Course.trueUnder key s.1.1.2.2) s.1.2.1 x).serve (tools w) s.2)
/-- The state of the holders and the flag after a step of a run. -/
def passed (s : J.Inside C) (T : J.R.Track) : Option (p.Party × Name × J.R.Sight) → X.State × J.R.Track × Prop
  | none => (s.1.1, T, s.1.2.2)
  | some y => ((s.1.1.1.note ∅ (.pass y.1 y.2.1 y.2.2.first.2), s.1.1.2), T, s.1.2.2 ∨ Course.Breaks s.1.1 y.2.1 y.2.2)

theorem below_hash (z : Bytes) (s : J.Inside C) : fixed a (below U w Q key (.inl z) s) = .pure (a (.inl (.inl (.inl (.inl z)))), s) := rfl
theorem below_move (x : X.Move) (s : J.Inside C) : fixed a (below U w Q key (.inr (.inl x)) s) =
    (fixed a.low (Course.shownMoved J.R (Firm.move C U.1 Q key) x s.1.1)).map fun r => (r.1, (r.2, s.1.2), s.2) := by
  have e : Course.shownMoved J.R (fun x s => (lift (lift (Firm.move C U.1 Q key x s)) : J.R.Over C (Course.Oracle X) Course.Oracle.Val _)) x s.1.1 =
      lift (lift (Course.shownMoved J.R (Firm.move C U.1 Q key) x s.1.1)) := by
    rcases Shown.moved_cases J.R x with ⟨j, b, K, rfl⟩ | ⟨y, f, -, h⟩
    · rfl
    · rw [h, h]; simp only [lift, via_map]
  rw [below_eq]
  simp only [plainHost]
  rw [e, serve_map, serve_lift, Functor.map_map, Functor.map_map, fixed_map, Pairs.fixed_lift]
  rfl
theorem below_turn (x : J.R.Turn C) (s : J.Inside C) : fixed a (below U w Q key (.inr (.inr x)) s) =
    (turned U w key a x s).map fun r => (r.1.1, passed s r.1.2.1 r.1.2.2, r.2) := by
  obtain ⟨⟨s, T, br⟩, u⟩ := s
  rw [below_eq]
  simp only [plainHost]
  rw [serve_seq, _root_.map_bind, fixed_bind, turned, ← PMF.bind_pure_comp]
  refine congrArg _ (funext ?_)
  rintro ⟨⟨r, T', _ | y⟩, u'⟩ <;> rfl
theorem below_ask (z : J.R.Extra C) (s : J.Inside C) : fixed a (below U w Q key (.inr (.inr (.ask z))) s) =
    .pure (if ∃ b x, z = .inl (.name (b, x)) ∧ s.1.2.1.offers b = none then none else some (a.links z), s) := by
  rw [below_turn, turned]
  simp only [Course.running]
  split_ifs <;> exact PMF.pure_map _ _
/-- A move that is passed on as it is. -/
theorem below_plain {x : X.Move} (s : J.Inside C) (h : Course.shownMoved J.R (Firm.move C U.1 Q key) x s.1.1 = Firm.move C U.1 Q key x s.1.1) {v s'}
    (e : fixed a.low (Firm.move C U.1 Q key x s.1.1) = .pure (v, s')) : fixed a (below U w Q key (.inr (.inl x)) s) = .pure (v, (s', s.1.2), s.2) := by
  rw [below_move, h, e, PMF.pure_map]

end RobustTables.Knitting

import RobustTables.Proof.Both.Plan
import RobustTables.Proof.Sworn.Feigned

/-! # One table for all oracles of the simulation, on each pair of streams of the run -/
noncomputable section
namespace RobustTables.Both
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open RobustTables.Ahead.Nesting (pass aside_serve aside_map)
open RobustTables.Sworn.Flat (lazy_aside aside_seq)

namespace Flat
theorem unnoted {α : Type} (c : Prog (J.Inner C) Inner.Val α) (N : Note J C) : Prod.fst <$> c.serve noting N = c := by
  induction c using Prog.induction_do generalizing N with
  | hp a => rfl
  | hs γ l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih =>
    rw [serve_seq, serve_call, _root_.map_bind]
    simp only [ih]
    rcases x with z | z | z <;> simp only [noting, bind_map_left]
variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key) {α : Type}
/-- The game below on fixed streams is one host, and the oracles of the simulator may stand below it. -/
theorem tooled_eq (c : Prog (J.Inner C) Inner.Val α) :
    Course.tooled (Course.trueTools w.1 w.2) (.start _, ()) ((aside Extra.law c).serve (Course.host U Q key) (({}, {}, {}), {}, False)) =
      aside Course.Extra.law (aside Extra.law ((fun r => (r.1, r.2.1)) <$> c.serve (playing U w Q key) (first J C))) := by
  have e : playing U w Q key = pass (V := Extra.Val) (below U w Q key) := by
    funext z s
    rcases z with x | z <;> rfl
  rw [Course.tooled, serve_serve_pair, Functor.map_map, e, aside_map Extra.law, ← aside_serve]
  congr 3
  funext x s
  unfold below
  congr 2
  funext z u
  rcases z with z | z <;> rfl
/-- The claim on fixed streams. -/
theorem fixed_streams (ν : Laws) (A : J.Player C α) (test : X.Test α) : drawn ν (Prod.fst <$> simRun U w Q key A test) = lazy ν.1 (do
    let r ← closed ν.2 (Course.tooled (Course.trueTools w.1 w.2) (.start _, ()) ((unsworn U A).serve (Course.host U Q key) (({}, {}, {}), {}, False)))
    pure ((← test r.1 r.2.1.2.1.toCore r.2.1.2.2) ∨ r.2.2.2)) fun _ => none := by
  rw [unsworn_eq, tooled_eq, closed, aside_seq, aside_seq, aside_seq, aside_seq, aside_seq, lazy_aside, lazy_aside, lazy_aside, lazy_aside, lazy_aside, drawn]
  congr 1
  · funext z
    rcases z with ((((z | z) | z) | z) | z) | z <;> rfl
  · conv_rhs => rw [← unnoted (core U A) []]
    simp only [simRun, serve_map, bind_map_left, _root_.map_bind, Functor.map_map, hashing, lift, via_via, via_call, bind_pure_comp, via_map]
end Flat
open Flat

theorem feigned : Feigned := fun p X J _ _ C U Q ν key α A test =>
  congrArg (PMF.bind _) (funext fun w₁ => congrArg (PMF.bind _) (funext fun w₂ => fixed_streams U (w₁, w₂) Q key ν A test))

end RobustTables.Both

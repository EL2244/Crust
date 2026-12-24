import RobustTables.Proof.Sworn.Plan
import RobustTables.Proof.Ahead.Flat
import RobustTables.Proof.Ahead.Nest

/-! # One table for all oracles of the simulation -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open RobustTables.Ahead.Flattening (kept kept_left kept_some kept_none)
open RobustTables.Ahead.Nesting (pass lift_keeps aside_serve)

namespace Flat
section General
variable {Q Z α β : Type} {R : Q → Type} {V : Z → Type} (μ : (x : Q) → PMF (R x)) (ν : (z : Z) → PMF (V z))
/-- The laws of two families. -/
def both : (z : Q ⊕ Z) → PMF (Two R V z) | .inl x => μ x | .inr z => ν z
theorem lazy_kept (c : Prog (Q ⊕ Z) (Two R V) α) (T : Tab R) (U : Tab V) : lazy μ (kept ν c U) T = lazy (both μ ν) c (join T U) := by
  induction c generalizing T U with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T U)
  | ask x k ih =>
    rcases x with x | z
    · rw [kept_left]
      rcases e : T x with _ | v
      · rw [lazy_ask_none _ e, lazy_ask_none _ (show join T U (.inl x) = none from e)]
        exact congrArg (μ x).bind (funext fun v => (ih v _ U).trans (congrArg _ (join_left ..)))
      · rw [lazy_ask_some _ e, lazy_ask_some _ (show join T U (.inl x) = some v from e)]; exact ih v T U
    · rcases e : U z with _ | v
      · rw [kept_none _ _ e, lazy_ask_none _ (show join T U (.inr z) = none from e)]
        exact congrArg (ν z).bind (funext fun v => (ih v T _).trans (congrArg _ (join_right ..)))
      · rw [kept_some _ _ e, lazy_ask_some _ (show join T U (.inr z) = some v from e)]; exact ih v T U
/-- A private table beside random oracles is one more family of random oracles. -/
theorem lazy_aside (c : Prog (Q ⊕ Z) (Two R V) α) : lazy μ (aside ν c) (fun _ => none) = lazy (both μ ν) c fun _ => none :=
  (lazy_kept μ ν c _ _).trans (congrArg _ (funext fun z => by cases z <;> rfl))
theorem aside_seq (c : Prog (Q ⊕ Z) (Two R V) α) (f : α → Prog Q R β) : aside ν c >>= f = aside ν (c >>= fun a => lift (f a)) := by
  simp only [aside, serve_seq, _root_.map_bind, bind_map_left, lift_keeps, Functor.map_map, id_map']
end General

theorem unnoted {α : Type} (c : Prog (Y.Inner C) Inner.Val α) (N : Note Y C) : Prod.fst <$> c.serve noting N = c := by
  induction c using Prog.induction_do generalizing N with
  | hp a => rfl
  | hs γ l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih =>
    rw [serve_seq, serve_call, _root_.map_bind]
    simp only [ih]
    rcases x with z | z | z <;> simp only [noting, bind_map_left]
theorem played_eq (C' Q key) {α : Type} (c : Prog (Y.Inner C) Inner.Val α) :
    played C C' Q key (aside Extra.law c) = aside Extra.law (c.serve (playing C' Q key) ({}, {}, {})) := by
  rw [Firm.played, aside_serve]
  congr 2
  funext z s
  rcases z with (z | x) | z <;> rfl
end Flat
open Flat

theorem feigned : Feigned := fun p X Y C C' Q ν key α A test => by
  rw [unsworn_eq, played_eq, closed, aside_seq, lazy_aside, lazy_aside, lazy_aside, lazy_aside, drawn]
  congr 1
  · funext z
    rcases z with (((z | z) | z) | z) | z <;> rfl
  · conv_rhs => rw [← unnoted (core C' A) []]
    simp only [simRun, serve_map, bind_map_left, _root_.map_bind, Functor.map_map, id_map']

end RobustTables.Sworn

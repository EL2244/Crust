import Refine.Nunatak.Statement.Whole
import Refine.Nunatak.Proof.Game.Sim
import Common.OracleGames.Proof.WholeTop
import Common.Threshold.Proof.Fixed
import Common.Threshold.Proof.Average
/-! # Private random oracles as means over tables -/
noncomputable section
namespace Refine.Nunatak.Whole
open Common _root_.Nunatak Classical Function MeasureTheory Refine.Nunatak.Wire
open _root_.Nunatak.Engine (Call)
open Refine.Nunatak.Code (odds)
open scoped ENNReal

section General
variable {Q Z α : Type} {R : Q → Type} {V : Z → Type}
/-- Answers for both families. -/
def onEither (f : (x : Q) → R x) (g : (z : Z) → V z) : (x : Q ⊕ Z) → Two R V x | .inl x => f x | .inr z => g z
/-- The calls of the first family answered by f. -/
def second (f : (x : Q) → R x) : (x : Q ⊕ Z) → Prog Z V (Two R V x) | .inl x => pure (f x) | .inr z => call z
theorem fixed_keeps (f : (x : Q) → R x) (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) (T) :
    fixed f (Prod.fst <$> p.serve (keeps ν) T) = lazy ν (p.via (second f)) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T)
  | ask x k ih =>
    rcases x with x | z
    · exact ih (f x) T
    · show fixed f (Prod.fst <$> (keeps ν (.inr z) T >>= fun r => (k r.1).serve (keeps ν) r.2)) =
        lazy ν (.ask z fun v => (k v).via (second f)) T
      simp only [keeps, lazy]
      split
      · exact ih _ T
      · exact congrArg (ν z).bind (funext fun v => ih v _)
theorem fixed_second (f : (x : Q) → R x) (g : (z : Z) → V z) (p : Prog (Q ⊕ Z) (Two R V) α) :
    fixed g (p.via (second f)) = fixed (onEither f g) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => rcases x with x | z <;> exact ih _
theorem fixed_aside [∀ z, MeasurableSpace (V z)] [∀ z, DiscreteMeasurableSpace (V z)] [∀ z, Countable (V z)]
    (f : (x : Q) → R x) (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) Prop) :
    fixed f (aside ν p) True = ∫⁻ g, fixed (onEither f g) p True ∂Measure.infinitePi fun z => (ν z).toMeasure := by
  have one (q : PMF Prop) : ∑' a, q a * (if a = True then 1 else 0) = q True := by
    rw [tsum_eq_single True fun b hb => by rw [if_neg hb, mul_zero]]; simp
  rw [aside, fixed_keeps, ← one, drawn]
  simp only [one, fixed_second]
theorem fixed_via {Q' : Type} {R' : Q' → Type} (f : (x : Q') → R' x) (g : (x : Q) → R x) (G : (x : Q) → Prog Q' R' (R x))
    (h : ∀ x β (k : R x → Prog Q' R' β), fixed f (G x >>= k) = fixed f (k (g x))) (p : Prog Q R α) :
    fixed f (p.via G) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact (h x _ _).trans (ih _)
end General

abbrev Calls := (world.Q ⊕ Call gfField etaMac) ⊕ Hash
abbrev Replies : Calls → Type := Two (Two world.R (Call.Reply gfField etaMac)) Nunatak.Engine.Wire.Hash.Reply
/-- The calls answered from the tables. -/
def answer (T : Tables) : (x : Calls) → world.Prog (Replies x)
  | .inl (.inl y) => call y
  | .inl (.inr z) => pure (T.1 z)
  | .inr y => pure (T.2 y)
def none' : (y : world.Q) → world.R y := fun _ => ()
theorem odds_fixed (p : world.Prog Prop) : odds p = fixed none' p True :=
  congrArg (· True) (Threshold.Witness.Env.law_fixed (g := none') p)
theorem odds_answer (T : Tables) (p : Prog Calls Replies Prop) :
    odds (p.via (answer T)) = fixed (onEither (onEither none' T.1) T.2) p True := by
  rw [odds_fixed, fixed_via none' (onEither (onEither none' T.1) T.2) (answer T)]
  rintro ((y | z) | y) β k
  exacts [y.elim, rfl, rfl]
instance (z : Call gfField etaMac) : DiscreteMeasurableSpace z.Reply := ⟨fun _ => trivial⟩
instance (y : Hash) : DiscreteMeasurableSpace y.Reply := ⟨fun _ => trivial⟩
instance (z : Call gfField etaMac) : Countable z.Reply := by cases z <;> exact Finite.to_countable
instance (y : Hash) : Countable y.Reply := by cases y <;> exact Finite.to_countable
theorem measurable_answer (p : Prog Calls Replies Prop) : Measurable fun T : Tables => odds (p.via (answer T)) := by
  simp only [odds_answer]
  letI : ∀ x : Calls, MeasurableSpace (Replies x) := fun _ => ⊤
  haveI : ∀ x : Calls, DiscreteMeasurableSpace (Replies x) := fun _ => ⟨fun _ => trivial⟩
  haveI : ∀ x : Calls, Countable (Replies x) := fun
    | .inl (.inl y) => y.elim
    | .inl (.inr z) => inferInstanceAs (Countable z.Reply)
    | .inr y => inferInstanceAs (Countable y.Reply)
  refine (Threshold.Witness.measurable_fixed p True).comp (Measurable.of_eval ?_)
  rintro ((y | z) | y)
  exacts [y.elim, (measurable_pi_apply z).comp measurable_fst, (measurable_pi_apply y).comp measurable_snd]
/-- With random oracles, the chance is the mean over uniform tables. -/
theorem odds_aside (p : Prog Calls Replies Prop) :
    odds (aside (Nunatak.Engine.ν gfField etaMac) (aside Nunatak.Engine.Wire.Hash.ν p)) =
      ∫⁻ T, odds (p.via (answer T)) ∂uniform := by
  rw [uniform, lintegral_prod _ (measurable_answer p).aemeasurable, odds_fixed, fixed_aside]
  simp only [fixed_aside, odds_answer]
/-- A mean from above is at most the sum of two chances that bound it at each table. -/
theorem above_le (f : Tables → ℝ) (p p' : Prog Calls Replies Prop)
    (h : ∀ T, f T ≤ world.Pr (p.via (answer T)) + world.Pr (p'.via (answer T))) :
    (⨅ (u : Tables → ℝ≥0∞) (_ : Measurable u) (_ : ∀ T, .ofReal (f T) ≤ u T), ∫⁻ T, u T ∂uniform).toReal ≤
      world.Pr (aside (Nunatak.Engine.ν gfField etaMac) (aside Nunatak.Engine.Wire.Hash.ν p)) +
      world.Pr (aside (Nunatak.Engine.ν gfField etaMac) (aside Nunatak.Engine.Wire.Hash.ν p')) := by
  refine toReal_le_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) ?_
  refine (iInf_le _ fun T => odds (p.via (answer T)) + odds (p'.via (answer T))).trans
    ((iInf_le _ ((measurable_answer p).add (measurable_answer p'))).trans ((iInf_le _ fun T => ?_).trans ?_))
  · refine (ENNReal.ofReal_le_ofReal (h T)).trans (ENNReal.ofReal_add_le.trans (le_of_eq ?_))
    exact congrArg₂ (· + ·) (Env.ofReal_pr _ _) (Env.ofReal_pr _ _)
  · rw [lintegral_add_left (measurable_answer p), ← odds_aside, ← odds_aside]; rfl

end Refine.Nunatak.Whole

import Gyre.Records.Proof.TypedDefs
import Common.OracleGames.Proof.Mean
import Common.OracleGames.Proof.WholeTop
/-! # A host beside random oracles, and beside fixed tables

Random oracles that sit beside a host and are drawn as they are read give the same means as tables drawn whole at the
start, once the test ignores the table. Private oracles of `aside` are the same oracles, seen from the host. -/
noncomputable section
namespace Gyre.Records.Typed
open Common Classical Function MeasureTheory
open scoped ENNReal
variable {Q Z σ α : Type} {R : Q → Type} {V : Z → Type}

/-- The host's draws as draws of a program whose only calls are those of the oracles. -/
def drawing (h : (x : Q) → σ → PMF (R x × σ)) : (x : Q ⊕ Z) → σ → Prog Z V (Two R V x × σ)
  | .inl x, s => sample (h x s)
  | .inr z, s => (·, s) <$> call z

theorem under_drawing (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → PMF (R x × σ)) :
    under (ro ν) (drawing (V := V) h) = lazily ν h := by
  funext x u
  rcases x with x | z
  · show (lawWith (ro ν) (sample (h x u.1)) u.2).map _ = (h x u.1).map _
    rw [lawWith_sample, PMF.map_comp]; rfl
  · show (lawWith (ro ν) ((·, u.1) <$> call (R := V) z) u.2).map _ = (ro ν z u.2).map _
    rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl

theorem fixed_drawing (g : (z : Z) → V z) (h : (x : Q) → σ → PMF (R x × σ)) :
    (fun x t => fixed g (drawing (V := V) h x t)) = fixedly g h := by
  funext x t
  rcases x with x | z
  · exact PMF.bind_pure _
  · rfl

/-- From any table, the mean of a test that ignores the table is the integral over whole tables laid under it. -/
theorem drawnLazilyFrom [∀ z, MeasurableSpace (V z)] [∀ z, DiscreteMeasurableSpace (V z)] [∀ z, Countable (V z)]
    (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → PMF (R x × σ)) (P : Prog (Q ⊕ Z) (Two R V) α) (s : σ) (T : Tab V)
    (φ : α × σ → ℝ≥0∞) :
    mean (lawWith (lazily ν h) P (s, T)) (fun r => φ (r.1, r.2.1)) =
      ∫⁻ g, mean (lawWith (fixedly (cover T g) h) P s) φ ∂Measure.infinitePi fun z => (ν z).toMeasure := by
  have e := lazy_eq_integral ν (P.serve (drawing h) s) φ T
  have e2 := mean_lawWith_serve (ro ν) (drawing (V := V) h) P s T (fun r => φ r.1)
  rw [under_drawing] at e2
  rw [lazy_eq_lawWith, avg_eq_mean, mean_map] at e
  refine e2.symm.trans (e.trans (lintegral_congr fun g => ?_))
  rw [avg_eq_mean, fixed_serve, fixed_drawing]

/-- The mean under random oracles beside a host, from an empty table, of a test that ignores the table, is the integral
over whole tables of the mean under those tables. -/
theorem drawnLazily [∀ z, MeasurableSpace (V z)] [∀ z, DiscreteMeasurableSpace (V z)] [∀ z, Countable (V z)]
    (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → PMF (R x × σ)) (P : Prog (Q ⊕ Z) (Two R V) α) (s : σ)
    (φ : α × σ → ℝ≥0∞) :
    mean (lawWith (lazily ν h) P (s, fun _ => none)) (fun r => φ (r.1, r.2.1)) =
      ∫⁻ g, mean (lawWith (fixedly g h) P s) φ ∂Measure.infinitePi fun z => (ν z).toMeasure :=
  drawnLazilyFrom ν h P s _ φ

/-- A run with private oracles, under a host, is the run beside oracles with a table, with the table dropped. -/
theorem asideLazilyFrom (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → PMF (R x × σ)) (P : Prog (Q ⊕ Z) (Two R V) α)
    (s : σ) (T : Tab V) :
    lawWith h (P.serve (keeps ν) T) s = (lawWith (lazily ν h) P (s, T)).map fun r => ((r.1, r.2.2), r.2.1) := by
  induction P generalizing s T with
  | ret a => exact (PMF.pure_map (fun r : α × σ × Tab V => ((r.1, r.2.2), r.2.1)) (a, s, T)).symm
  | draw l k ih => simp only [Prog.serve, lawWith, PMF.map_bind, ih]
  | ask x k ih =>
    show lawWith h (keeps ν x T >>= fun r => (k r.1).serve (keeps ν) r.2) s = _
    rw [lawWith_seq]
    show _ = ((lazily ν h x (s, T)).bind fun r => lawWith (lazily ν h) (k r.1) r.2).map _
    rw [PMF.map_bind]
    rcases x with x | z
    · show (lawWith h ((·, T) <$> call x) s).bind _ = ((h x s).map _).bind _
      rw [lawWith_map, lawWith_call, PMF.bind_map, PMF.bind_map]
      exact congrArg _ (funext fun r => ih r.1 r.2 T)
    · show (lawWith h (keeps ν (.inr z) T) s).bind _ = ((ro ν z T).map _).bind _
      rcases hz : T z with _ | v
      · rw [ro_none ν hz]
        simp only [keeps, hz, lawWith_map, lawWith_sample, PMF.map_comp, PMF.bind_map]
        exact congrArg _ (funext fun v => ih v _ _)
      · rw [ro_some ν hz]
        simp only [keeps, hz, lawWith_pure, PMF.pure_bind, PMF.pure_map]
        exact ih v s T

/-- The law under a host of a program with private oracles is the image of its law beside oracles with an empty table. -/
theorem asideLazily (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → PMF (R x × σ)) (P : Prog (Q ⊕ Z) (Two R V) α) (s : σ) :
    lawWith h (aside ν P) s = (lawWith (lazily ν h) P (s, fun _ => none)).map fun r => (r.1, r.2.1) := by
  rw [aside, lawWith_map, asideLazilyFrom, PMF.map_comp]; rfl
end Gyre.Records.Typed

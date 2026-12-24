import MoulinTables.Proof.Two.Wire.Locks.Defs
import Common.OracleGames.Proof.WholeTop

/-! # From each function in place of the kept tables to drawn tables -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks
open Common Common.KeyOnly Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α : Type}
attribute [-instance] instDecidableEqSum

/-- The cells as draws. -/
def inner (x : Wide R α) (K : Cells R) : Prog (Table R) Table.Val (α × Cells R) :=
  x.serve (σ := Cells R) (fun | .inl c, K => sample (ro Slot.law c K) | .inr z, K => (·, K) <$> call z) K
theorem fixed_inner (ω : Kept R) (x : Wide R α) (K : Cells R) : fixed ω (inner x K) = lawWith (ro Slot.law) (fix ω x) K := by
  rw [inner, fixed_serve, fix, lawWith_via]
  refine congrArg (fun h => lawWith h x K) (funext fun z => funext fun K => ?_)
  cases z with
  | inl c => exact (PMF.bind_pure _).trans (lawWith_call _ _ _).symm
  | inr z => rfl
def join (K : Cells R) (T : Tab (Table.Val (R := R))) : Tab (Two (Slot.Val (R := R)) (Table.Val (R := R))) | .inl c => K c | .inr z => T z
theorem lazy_some {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {z} {k : V z → Prog Z V α} {T : Tab V} {y} (h : T z = some y) :
    lazy ν (.ask z k) T = lazy ν (k y) T := by rw [lazy, h]
theorem lazy_none {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {z} {k : V z → Prog Z V α} {T : Tab V} (h : T z = none) :
    lazy ν (.ask z k) T = (ν z).bind fun y => lazy ν (k y) (update T z (some y)) := by rw [lazy, h]
theorem lazy_inner (x : Wide R α) (K : Cells R) (T) : lazy wideLaw x (join K T) = (lazy Table.law (inner x K) T).map Prod.fst := by
  induction x generalizing K T with
  | ret a => exact (PMF.pure_map Prod.fst (a, K)).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b K T)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    cases z with
    | inl c =>
      have e : lazy Table.law (inner (.ask (.inl c) k) K) T = (ro Slot.law c K).bind fun r => lazy Table.law (inner (k r.1) r.2) T := rfl
      rw [e]
      rcases h : K c with _ | y
      · rw [lazy_none (show join K T (.inl c) = none from h), ro_none _ h, PMF.bind_map, PMF.map_bind]
        refine congrArg c.law.bind (funext fun y => (congrArg (lazy wideLaw (k y)) (funext fun z => ?_)).trans (ih y (update K c (some y)) T))
        rcases z with z | z
        · by_cases q : z = c
          · subst q; exact (update_self ..).trans (update_self z (some y) K).symm
          · exact (update_of_ne (by simpa using q) ..).trans (show K z = update K c (some y) z from (update_of_ne q ..).symm)
        · exact update_of_ne (by simp) ..
      · rw [lazy_some (show join K T (.inl c) = some y from h), ro_some _ h, PMF.pure_bind]; exact ih y K T
    | inr c =>
      have e : inner (.ask (.inr c) k) K = .ask c fun y => inner (k y) K := rfl
      rw [e]
      rcases h : T c with _ | y
      · rw [lazy_none (show join K T (.inr c) = none from h), lazy_none h, PMF.map_bind]
        refine congrArg c.law.bind (funext fun y => (congrArg (lazy wideLaw (k y)) (funext fun z => ?_)).trans (ih y K (update T c (some y))))
        rcases z with z | z
        · exact update_of_ne (by simp) ..
        · by_cases q : z = c
          · subst q; exact (update_self ..).trans (update_self z (some y) T).symm
          · exact (update_of_ne (by simpa using q) ..).trans (show T z = update T c (some y) z from (update_of_ne q ..).symm)
      · rw [lazy_some (show join K T (.inr c) = some y from h), lazy_some h]; exact ih y K T
instance (l : Label p) : Finite (l.Msg R) := match l with | .commit _ | .list _ | .step _ => inferInstance
instance (z : Table R) : Countable z.Val := by
  rcases z with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> exact Finite.to_countable

theorem lifts : Lifts := fun p R x y z h => by
  let _ : ∀ z : Table R, MeasurableSpace z.Val := fun _ => ⊤
  have _ : ∀ z : Table R, DiscreteMeasurableSpace z.Val := fun _ => ⟨fun _ => trivial⟩
  have a (x : Wide R Prop) : Odds x = mean (lazy Table.law (inner x fun _ => none) fun _ => none) fun r => ind r.1 := by
    rw [Odds, show (fun _ => none : Tab _) = join (fun _ => none) fun _ => none from funext fun z => by cases z <;> rfl, lazy_inner, ← mean_ind_true, mean_map]
  have b (ω) (x : Wide R Prop) : odds ω x = mean (fixed ω (inner x fun _ => none)) fun r => ind r.1 := by
    rw [odds, fixed_inner, MoulinCores.Blur.lazy_ro, ← mean_ind_true, mean_map]
  simp only [a, b] at h ⊢
  unfold mean at *
  rw [Common.drawn _ _ _ Table.law, Common.drawn _ _ _ Table.law, Common.drawn _ _ _ Table.law]
  refine (MeasureTheory.lintegral_mono h).trans_eq ?_
  have m (x : Wide R Prop) := Common.measurable_fixed (inner x fun _ => none) fun r => ind r.1
  exact (MeasureTheory.lintegral_add_left (m y) _).trans (congrArg _ (MeasureTheory.lintegral_const_mul _ (m z)))

end MoulinTables.Two.Wire.Locks

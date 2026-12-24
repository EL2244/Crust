import Sylvanite.Spec.Math.Quantum.Raise
/-! The local form of a `Bridge` meets `Law`. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Bridge
open Sylvanite.Comp Quantum Final
variable {Bq A Q : Type} {R : Q → Type} (β : Bridge Bq A Q R) {α : Type}
instance [Nonempty A] (q : Q ⊕ Bq) : Nonempty (β.SideR q) := by cases q <;> infer_instance

variable [Fintype A] [Nonempty A]

variable [DecidableEq Bq] [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem toLocal_law : β.toLocal.Law := fun α c => by
  have h := β.law (liftL c)
  have e : (liftL c).subst β.lower = c := by
    rw [liftL, subst_subst]; exact subst_ask_id c
  rw [e, liftL, sim_subst, run_sim, PMF.map_comp] at h
  rw [Sylvanite.out, h, run_subst]
  refine run_fst_eq (fun s t => s.1 = t.2 ∧ s.2.left = t.1.1 ∧ s.2.right = t.1.2) ?_ c
    ⟨rfl, rfl, rfl⟩
  rintro b ⟨L, T⟩ ⟨⟨T₁, T₂⟩, L'⟩ ⟨rfl, rfl, rfl⟩
  have split := fun x => run_ro_split (unif β.SideR) (ask x) T
  cases e : β.dec b with
  | none =>
    have := split (.inr b)
    simp only [run_ask, prodH] at this
    simp only [toLocal, e, Option.elim, compose, sim_ask, raise, run_ask, prodH, run_sample,
      run_pure]
    have h2 := congrArg (PMF.map fun o => (o.1, (o.2.1, o.2.2), L)) this
    simp only [PMF.map_comp, Function.comp_def] at h2
    rw [PMF.map_bind]
    simp only [PMF.pure_map]
    erw [PMF.bind_pure_comp, ← h2]
    exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
  | some x =>
    obtain ⟨q, i⟩ := x
    have := split (.inl q)
    simp only [run_ask, prodH] at this
    simp only [toLocal, e, Option.elim, compose, sim_ask, raise, run_ask, prodH, run_sample,
      run_pure, run_bind, run_map, run_query, PMF.bind_map, PMF.map_bind, Function.comp_def,
      PMF.pure_map, PMF.map_comp]
    refine .bind_same _ fun o _ => ?_
    have h2 := congrArg (PMF.map fun t => ((β.split q).symm (o.1, t.1) i, (t.2.1, t.2.2), o.2)) this
    simp only [PMF.map_comp, Function.comp_def] at h2
    erw [PMF.bind_pure_comp, ← h2]
    exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl, rfl, rfl⟩

end Sylvanite.Bridge

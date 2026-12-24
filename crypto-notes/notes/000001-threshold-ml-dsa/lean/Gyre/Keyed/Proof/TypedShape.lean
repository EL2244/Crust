import Gyre.Keyed.Proof.TypedDefs
import Gyre.Engine.Proof.Natural
import Gyre.Engine.Proof.Run
import Gyre.Engine.Proof.GyreGood
/-! # The lock and the number of an opening read no share -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup}

/-- Two programs with one skeleton count openings alike. -/
theorem opens_congr {c c' : Plan Fq} (h : c.map (fun _ => PUnit.unit) = c'.map fun _ => PUnit.unit) (V : View p) :
    opens c V = opens c' V := by
  unfold opens
  refine (List.foldl_rel (a := ((c, false), 0)) (b := ((c', false), 0)) (r := fun x x' : (Plan Fq × Bool) × ℕ => x.1.1.map (fun _ => PUnit.unit) = x'.1.1.map (fun _ => PUnit.unit) ∧
    x.1.2 = x'.1.2 ∧ x.2 = x'.2) ⟨h, rfl, rfl⟩ fun e _ x x' ⟨h₁, h₂, h₃⟩ => ?_).2.2
  obtain ⟨e₂, e₃⟩ := Prod.mk.inj ((Plan.after_map (fun _ => PUnit.unit) x.1.1 e).symm.trans
    ((congrArg (·.after e) h₁).trans (Plan.after_map _ x'.1.1 e)))
  refine ⟨e₂, by dsimp only; rw [h₂, e₃], ?_⟩
  dsimp only
  rw [h₂, h₃, e₃]
  generalize (x.1.1.after e).1 = a, (x'.1.1.after e).1 = a' at e₂
  cases a <;> cases a' <;> first | rfl | cases e₂ | skip
  cases (Plan.show.inj e₂).2.1; rfl
theorem shaped_of {Γ : Suite} (G : Γ.Good) : Shaped Γ := fun p H E n s1 τ task V => by
  have h : (program Γ H E n s1 τ task).map (fun _ => PUnit.unit) = (program Γ H E n 0 0 task).map fun _ => PUnit.unit := by
    rw [program_eq, program_eq]
    exact (programIn_map (forget Fq) G H E n s1 τ task).symm.trans (programIn_map (forget Fq) G H E n 0 0 task)
  exact ⟨(Prod.mk.inj ((Plan.run_map _ _ V).symm.trans ((congrArg (·.run V) h).trans (Plan.run_map _ _ V)))).2, opens_congr h V⟩
theorem shaped : Shaped gyre := shaped_of gyreGood
end Gyre.Keyed.Typed

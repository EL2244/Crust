import SeedEngine.Specified.Statement.Layer
import SeedEngine.Keyed.Proof.Base
import Common.Tools.OracleTable
/-! # The engine as specified: tools for controls -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Finset Function Classical Common Setting
open scoped ENNReal

variable {Z α : Type} {V : Z → Type}

/-- The program with its calls answered by the function f. -/
def realFixed (f : (z : Z) → V z) (p : Prog Z V α) : Prog Empty (fun _ => Unit) α := p.via fun z => pure (f z)

/-- Each result over a random oracle is a result under some function that extends the table. -/
theorem real_support [∀ z, Nonempty (V z)] (ν : (z : Z) → PMF (V z)) {E : α → Prop} (p : Prog Z V α) (T : Tab V)
    (h : ∀ f, (∀ z v, T z = some v → f z = v) → Common.Leaves E (realFixed f p)) : ∀ r ∈ (lawWith (ro ν) p T).support, E r.1 := by
  induction p generalizing T with
  | ret a =>
    intro r hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact h (fun z => (T z).getD (Classical.arbitrary _)) fun z v e => by rw [e]; rfl
  | draw l k ih =>
    intro r hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b T (fun f e => h f e b) r hr
  | ask z k ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨e₁, e₂⟩ := mem_ro ν ha
    refine ih a.1 a.2 (fun f e => ?_) r hr
    have here : f z = a.1 := e z a.1 (by rw [e₁, update_self])
    have := h f fun y v t => by
      by_cases c : y = z
      · subst c; exact here.trans (e₂ v t)
      · exact e y v (by rw [e₁, update_of_ne c, t])
    rw [← here]
    exact this

/-- An event that is sure under each function is sure over a random oracle. -/
theorem real_sure [∀ z, Nonempty (V z)] (ν : (z : Z) → PMF (V z)) {p : Prog Z V Prop}
    (h : ∀ f, Common.Leaves id (realFixed f p)) : (Env.random ν).law p True = 1 := by
  rw [Env.law_true]
  refine le_antisymm (mean_le _ fun _ _ => mean_ind_le_one _ _) (le_mean _ fun T _ => le_mean _ fun r hr => (ind_pos ?_).ge)
  exact real_support ν p T (fun f _ => h f) r hr

end SeedEngine.Specified.Witness

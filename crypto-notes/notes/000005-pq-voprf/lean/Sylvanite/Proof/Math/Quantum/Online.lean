import Sylvanite.Spec.Lemmas.Math.Quantum.Online
import Sylvanite.Proof.Math.Quantum.Search
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Extract
/-!
Rules for the hypotheses of online extraction: `Insens` is monotone, holds for constants and is kept under
composition, and `drop` undoes `toE` and commutes with bind.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum
open Function Privacy
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α α' β β' E : Type}

/-! ### Functions that depend little on each entry -/
namespace Insens
variable {rel : Q → Prop} {e e' : ℝ≥0∞} {g : Part R → β} {g' : Part R → β'}

theorem mono (h : Insens rel e g) (he : e ≤ e') : Insens rel e' g :=
  ⟨fun p c hc => (h.rel p c hc).trans he, h.off⟩

theorem const (b : β) : Insens rel 0 fun _ : Part R => b :=
  ⟨fun _ _ _ => (pr_eq_zero fun _ _ h => h rfl).le, fun _ _ _ _ => rfl⟩

theorem comp (h : Insens rel e g) (φ : β → β') : Insens rel e fun p => φ (g p) :=
  ⟨fun p c hc => (Pr_mono _ fun _ _ hu he => hu (congrArg φ he)).trans (h.rel p c hc),
    fun p c u hc => congrArg φ (h.off p c u hc)⟩

end Insens

variable {g : E → Part R → β} {ok : E → β → Prop}

@[simp] theorem drop_toE (c : GameX R M β α) : drop g (toE c) = c := by
  simp [drop, toE, Comp.subst_subst, Comp.subst_ask_id]
@[simp] theorem drop_bind (c : GameE R M β E α) (k : α → GameE R M β E α') :
    drop g (c >>= k) = drop g c >>= fun a => drop g (k a) := Comp.subst_bind ..

end Sylvanite.Quantum

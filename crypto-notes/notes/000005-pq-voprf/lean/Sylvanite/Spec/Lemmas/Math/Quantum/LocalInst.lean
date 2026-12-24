import Sylvanite.Spec.Math.Quantum.LocalInst
/-!
Splitting a lazy uniform random oracle along an embedding: the `Joined` log relation and `keep_law`, that serving
embedded queries from a separate oracle preserves output laws.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp
variable {Q Q₁ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {α : Type}
namespace Emb
variable (E : Emb R₁ R)

variable [DecidableEq Q] [DecidableEq Q₁]

/-- The table `L` is `L₁` on the embedded inputs and `L'` elsewhere. -/
def Joined (L₁ : Log Q₁ R₁) (L' L : Log Q R) : Prop :=
  ∀ q, L.get q = (E.dec q).elim (L'.get q) fun a => (L₁.get a.1).map a.2

theorem joined_nil : E.Joined [] [] [] := fun q => by cases E.dec q <;> rfl

variable [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]

theorem step_rest {L₁ L' L} (h : E.Joined L₁ L' L) {q} (e : E.dec q = none) :
    Lift (fun o o' => o.1 = o'.1 ∧ E.Joined L₁ o.2 o'.2) 0 (ro (unif R) q L') (ro (unif R) q L) := by
  have h1 := h q
  simp only [e, Option.elim] at h1
  cases e' : L'.get q with
  | some r => rw [ro_of_some _ e', ro_of_some _ (h1.trans e')]; exact .pure ⟨rfl, h⟩
  | none =>
    rw [ro_of_none _ e', ro_of_none _ (h1.trans e')]
    refine .of_map _ _ _ fun r _ => ⟨rfl, fun x => ?_⟩
    by_cases ex : x = q
    · subst ex; simp [e]
    · simp only [Log.get_cons_ne ex]; exact h x

theorem step_emb {L₁ L' L} (h : E.Joined L₁ L' L) {q a} (e : E.dec q = some a) :
    Lift (fun o o' => a.2 o.1 = o'.1 ∧ E.Joined o.2 L' o'.2) 0 (ro (unif R₁) a.1 L₁)
      (ro (unif R) q L) := by
  have h1 := h q
  simp only [e, Option.elim] at h1
  cases e' : L₁.get a.1 with
  | some r =>
    rw [ro_of_some _ e', ro_of_some _ (h1.trans (by rw [e']; rfl))]; exact .pure ⟨rfl, h⟩
  | none =>
    rw [ro_of_none _ e', ro_of_none _ (h1.trans (by rw [e']; rfl)), ← unif_map a.2, PMF.map_comp]
    refine .of_map _ _ _ fun r _ => ⟨rfl, fun x => ?_⟩
    by_cases ex : x = q
    · subst ex; simp [e]
    · have := h x
      simp only [Function.comp, Log.get_cons_ne ex, this]
      cases e'' : E.dec x with
      | none => rfl
      | some b =>
        have : b.1 ≠ a.1 := fun hb => ex (E.inj _ _ _ _ e'' e hb)
        simp [Log.get_cons_ne this]

theorem keep_law' (c : Comp Q R α) {L₁ L' L} (h : E.Joined L₁ L' L) :
    ((c.subst E.keep.link).run (prodH (ro (unif R₁)) (ro (unif R))) (L₁, L')).map Prod.fst =
      Sylvanite.out (unif R) c L := by
  rw [run_subst]
  refine run_fst_eq (fun s L => E.Joined s.1 s.2 L) (fun q s L h => ?_) c h
  cases e : E.dec q with
  | none => simpa [keep, e, prodH] using (E.step_rest h e).map_left
  | some a => simpa [keep, e, prodH, PMF.map_comp, Function.comp_def] using (E.step_emb h e).map_left

theorem keep_law : E.keep.Law := fun _ c => E.keep_law' c E.joined_nil
end Emb

end Sylvanite.Quantum

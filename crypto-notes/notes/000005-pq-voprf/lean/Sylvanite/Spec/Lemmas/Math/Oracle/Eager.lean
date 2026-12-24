import Sylvanite.Spec.Lemmas.Math.Oracle.SplitMore
/-! Logs that answer every query alike (`Log.Same`) give the same law of outputs under the lazy oracle `ro`. -/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp Privacy
variable {Q : Type} {R : Q → Type} [DecidableEq Q] {α : Type} (D : ∀ q, PMF (R q))
/-- Tables with the same answers. -/
def Log.Same (L L' : Log Q R) : Prop := ∀ q, L.get q = L'.get q

theorem Log.Same.cons {L L' : Log Q R} (h : L.Same L') (q : Q) (r : R q) :
    Log.Same (⟨q, r⟩ :: L) (⟨q, r⟩ :: L') := fun q' => by
  by_cases e : q' = q
  · subst e; simp
  · rw [Log.get_cons_ne e, Log.get_cons_ne e, h]

theorem Log.same_swap {q q' : Q} (h : q ≠ q') (r : R q) (r' : R q') (L : Log Q R) :
    Log.Same (⟨q, r⟩ :: ⟨q', r'⟩ :: L) (⟨q', r'⟩ :: ⟨q, r⟩ :: L) := fun x => by
  by_cases e : x = q
  · subst e; rw [Log.get_cons_self, Log.get_cons_ne h, Log.get_cons_self]
  by_cases e' : x = q'
  · subst e'; rw [Log.get_cons_self, Log.get_cons_ne e, Log.get_cons_self]
  · simp only [Log.get_cons_ne e, Log.get_cons_ne e']

theorem ro_same (q : Q) (L L' : Log Q R) (h : L.Same L') :
    Lift (fun o o' => o.1 = o'.1 ∧ o.2.Same o'.2) 0 (ro D q L) (ro D q L') := by
  cases e : L.get q with
  | some r => rw [ro_of_some D e, ro_of_some D ((h q).symm.trans e)]; exact .pure ⟨rfl, h⟩
  | none =>
    rw [ro_of_none D e, ro_of_none D ((h q).symm.trans e)]
    exact .of_map _ _ _ fun r _ => ⟨rfl, h.cons q r⟩

theorem run_ro_same (c : Comp Q R α) {L L' : Log Q R} (h : L.Same L') :
    (c.run (ro D) L).map Prod.fst = (c.run (ro D) L').map Prod.fst :=
  run_fst_eq _ (ro_same D) c h

end Sylvanite

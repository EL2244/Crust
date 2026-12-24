import Sylvanite.Spec.Math.Oracle.Eager
/-!
Equations for `out` in the pure, sample and query cases; a discarded `ro` query leaves `out` unchanged; `Log.overlay`
on nil and on cons of an unlogged query.
-/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp Privacy
variable {Q : Type} {R : Q → Type} [DecidableEq Q] {α β : Type} (D : ∀ q, PMF (R q))
theorem out_query (q : Q) (k : R q → Comp Q R α) (L : Log Q R) :
    out D (.query q k) L = (ro D q L).bind fun o => out D (k o.1) o.2 := by
  simp [out, PMF.map_bind]

theorem out_sample (p : PMF β) (k : β → Comp Q R α) (L : Log Q R) :
    out D (.sample p k) L = p.bind fun b => out D (k b) L := by
  simp [out, PMF.map_bind]

@[simp] theorem out_pure (a : α) (L : Log Q R) : out D (.pure a) L = PMF.pure a := by
  simp [out, PMF.pure_map]

/-- A query whose answer is dropped changes nothing. -/
theorem out_ro (q : Q) (c : Comp Q R α) (L : Log Q R) :
    ((ro D q L).bind fun o => out D c o.2) = out D c L := by
  induction c generalizing L with
  | pure a => simp
  | sample p k ih => simp only [out_sample]; rw [PMF.bind_comm]; simp only [ih]
  | query q' k ih =>
    cases e : L.get q with
    | some r => rw [ro_of_some D e, PMF.pure_bind]
    | none =>
      by_cases hq : q' = q
      · subst hq
        simp only [out_query, ro_of_none D e, PMF.bind_map, Function.comp_def]
        congr 1; funext r
        rw [ro_of_some D (Log.get_cons_self _ _ _), PMF.pure_bind]
      cases e' : L.get q' with
      | some r' =>
        rw [out_query, ro_of_some D e', PMF.pure_bind, ← ih r' L]
        refine bind_congr_support _ fun o ho => ?_
        rw [out_query, ro_of_some D (ro_le D ho _ _ e'), PMF.pure_bind]
      | none =>
        have h1 : ∀ r, ro D q' (⟨q, r⟩ :: L) = _ := fun r =>
          ro_of_none D ((Log.get_cons_ne hq r L).trans e')
        have h2 : ∀ r', ro D q (⟨q', r'⟩ :: L) = _ := fun r' =>
          ro_of_none D ((Log.get_cons_ne (Ne.symm hq) r' L).trans e)
        simp only [out_query, ro_of_none D e, ro_of_none D e', PMF.bind_map, Function.comp_def, h1]
        rw [PMF.bind_comm]; congr 1; funext r'
        rw [← ih r' (⟨q', r'⟩ :: L), h2, PMF.bind_map]; congr 1; funext r
        exact run_ro_same D _ (Log.same_swap hq _ _ _)

@[simp] theorem Log.overlay_nil (H : ∀ q, R q) : Log.overlay [] H = H := rfl

theorem Log.overlay_cons {L : Log Q R} {q : Q} (h : L.get q = none) (r : R q) (H : ∀ q, R q) :
    Log.overlay (⟨q, r⟩ :: L) H = L.overlay (Function.update H q r) := by
  funext x
  by_cases e : x = q
  · subst e; simp [Log.overlay, h]
  · simp [Log.overlay, Log.get_cons_ne e, e]

end Sylvanite

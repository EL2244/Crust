import Sylvanite.Spec.Math.Quantum.Closure
/-!
Expectations of [0,1]-valued functions under the programmable oracle `roP` are a `Mean` over fixed oracle functions;
hence `(qrom R M).run c = law (toGame c)`.
-/
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp
variable {Q : Type} {R : Q → Type} {M : Reg Q} {α : Type}
variable [DecidableEq Q] [∀ q, Nonempty (R q)]

omit [∀ q, Nonempty (R q)] in
theorem eval_patch (c : Comp (AP R) APR α) (P : Log Q R) (H : ∀ q, R q) :
    (Prod.fst <$> c.sim patch P).eval H = (c.run tabP (P.overlay H)).map Prod.fst := by
  rw [eval_map, eval_sim, ← run_map_state' (h := fun q s => (patch q s).eval H) (Log.overlay · H),
    PMF.map_comp]
  · rfl
  rintro (q | ⟨q, r⟩) P
  · cases e : P.get q <;> simp [patch, tabP, e, Log.overlay, PMF.pure_map]
  · simp [patch, tabP, PMF.pure_map, overlay_cons']

variable [∀ q, Fintype (R q)]

theorem out_patch (c : Comp (AP R) APR α) (L : Log Q R) :
    Sylvanite.out (unif R) (Prod.fst <$> c.sim patch L) [] = (c.run roP L).map Prod.fst := by
  have get_append : ∀ (P L : Log Q R) q, Log.get (P ++ L) q = (P.get q).or (L.get q) :=
    fun P L q => List.dlookup_append _ _ _
  rw [Sylvanite.out, run_map, run_sim, PMF.map_comp, PMF.map_comp]
  refine (run_fst_eq (h' := roP) (fun s L => Log.Same (s.1 ++ s.2) L) ?_ c (by simp [Log.Same]))
  rintro (q | ⟨q, r⟩) ⟨P, T⟩ L h
  · have h1 := h q
    rw [get_append] at h1
    cases e : P.get q with
    | some r =>
      rw [e] at h1
      simp only [compose, patch, e, roP, ro_of_some _ h1.symm, run_pure, PMF.pure_map]
      exact .pure ⟨rfl, h⟩
    | none =>
      rw [e] at h1
      simp only [compose, patch, e, roP, run_map, run_ask, PMF.map_comp]
      cases e' : T.get q with
      | some r =>
        rw [ro_of_some _ e', ro_of_some _ (h1.symm.trans e'), PMF.pure_map]
        exact .pure ⟨rfl, h⟩
      | none =>
        rw [ro_of_none _ e', ro_of_none _ (h1.symm.trans e'), PMF.map_comp]
        refine .of_map _ _ _ fun r _ => ⟨rfl, fun x => ?_⟩
        have := h x
        by_cases ex : x = q
        · subst ex; simp [get_append, e]
        · simpa [get_append, Log.get_cons_ne ex] using this
  · simp only [compose, patch, roP, run_pure, PMF.pure_map]
    exact .pure ⟨trivial, h.cons q r⟩

/-- A classical program on the programmable oracle is a mean over functions. -/
theorem mean_roP (c : Comp (AP R) APR α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (L : Log Q R) :
    Mean (fun H => Ex ((c.run tabP (L.overlay H)).map Prod.fst) g)
      (Ex ((c.run roP L).map Prod.fst) g) := by
  simpa only [out_patch, Log.overlay_nil, eval_patch] using
    mean_out (Prod.fst <$> c.sim patch L) hg []

/-- The law of a game is the mean of its laws on fixed functions. -/
theorem mean_law (c : Game R M α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (L : Log Q R) :
    Mean (fun H => Ex (lawAt c (L.overlay H)) g) (Ex (law c L) g) := by
  simpa only [den_tabP, law] using mean_roP (den askP c) hg L

open Final

theorem qrom_run_eq_law (c : Prog R M Q R α) : (qrom R M).run c = law (toGame c) :=
  pmf_ext_ex fun _ hg => (mean_qrom c hg).unique
    ((mean_law (toGame c) hg []).congr fun H => by rw [Log.overlay_nil, lawAt_toGame])

end Sylvanite.Quantum

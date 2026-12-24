import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
/-!
Deferred sampling: simulation through a kernel, and independent answers for a list of queries.
-/
open PMF
namespace Sylvanite
variable {Q : Type} {R : Q → Type} {α σ τ : Type}

/-- Under an invariant `I`: if completing the state by `κ` commutes with one query, it commutes with every program. -/
theorem Comp.run_kernel {h : ∀ q, σ → PMF (R q × σ)} {h' : ∀ q, τ → PMF (R q × τ)}
    (κ : σ → PMF τ) (I : σ → Prop) (hI : ∀ q s, I s → ∀ o ∈ (h q s).support, I o.2)
    (step : ∀ q s, I s →
      ((h q s).bind fun o => (κ o.2).map fun t => (o.1, t)) = (κ s).bind (h' q))
    (c : Comp Q R α) (s : σ) (hs : I s) :
    ((c.run h s).bind fun o => (κ o.2).map fun t => (o.1, t)) = (κ s).bind (c.run h') := by
  induction c generalizing s with
  | pure a => simp only [Comp.run_pure, PMF.pure_bind]; rfl
  | query q k ih =>
    have e : (κ s).bind ((Comp.query q k).run h') =
        ((κ s).bind (h' q)).bind fun o => (k o.1).run h' o.2 := by
      rw [PMF.bind_bind]; rfl
    rw [e, ← step q s hs, Comp.run_query, PMF.bind_bind, PMF.bind_bind]
    refine bind_congr_support _ fun o ho => ?_
    rw [ih _ _ (hI q s hs o ho), PMF.bind_map]; rfl
  | sample p k ih =>
    have e : (κ s).bind ((Comp.sample p k).run h') =
        (κ s).bind fun t => p.bind fun b => (k b).run h' t := rfl
    rw [e, PMF.bind_comm, Comp.run_sample, PMF.bind_bind]
    congr 1; funext b; exact ih b s hs

/-- The same for a function of the state. -/
theorem Comp.run_proj {h : ∀ q, σ → PMF (R q × σ)} {h' : ∀ q, τ → PMF (R q × τ)} (f : σ → τ)
    (step : ∀ q s, ((h q s).map fun o => (o.1, f o.2)) = h' q (f s)) (c : Comp Q R α) (s : σ) :
    ((c.run h s).map fun o => (o.1, f o.2)) = c.run h' (f s) := by
  have := Comp.run_kernel (h := h) (h' := h') (fun s => PMF.pure (f s)) (fun _ => True)
    (fun _ _ _ _ _ => trivial)
    (fun q s _ => by simpa [PMF.pure_map, PMF.map, Function.comp_def] using step q s) c s trivial
  simpa [PMF.pure_map, PMF.map, Function.comp_def] using this

variable [DecidableEq Q]

/-- A table with an independent answer from `p q` for each `q` of a list. -/
noncomputable def prodLog (p : ∀ q, PMF (R q)) : List Q → PMF (Log Q R)
  | [] => PMF.pure []
  | q :: qs => (p q).bind fun w => (prodLog p qs).map fun L => ⟨q, w⟩ :: L

omit [DecidableEq Q] in
theorem prodLog_congr {p p' : ∀ q, PMF (R q)} {qs : List Q} (h : ∀ q ∈ qs, p q = p' q) :
    prodLog p qs = prodLog p' qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [prodLog]
    rw [h q (by simp), ih fun q' hq => h q' (by simp [hq])]

omit [DecidableEq Q] in
theorem prodLog_keys {p : ∀ q, PMF (R q)} {qs : List Q} :
    ∀ L ∈ (prodLog p qs).support, L.keys = qs := by
  induction qs with
  | nil => simp [prodLog]
  | cons q qs ih =>
    simp only [prodLog, support_bind, support_map, Set.mem_iUnion, Set.mem_image]
    rintro _ ⟨w, -, L, hL, rfl⟩
    simp [ih L hL]

theorem prodLog_get {p : ∀ q, PMF (R q)} {qs : List Q} :
    ∀ L ∈ (prodLog p qs).support, ∀ q w, L.get q = some w → w ∈ (p q).support := by
  induction qs with
  | nil => simp [prodLog]
  | cons q qs ih =>
    simp only [prodLog, support_bind, support_map, Set.mem_iUnion, Set.mem_image]
    rintro _ ⟨w, hw, L, hL, rfl⟩ q' w' e
    by_cases hq : q' = q
    · subst hq; simp at e; exact e ▸ hw
    · rw [Log.get_cons_ne hq] at e; exact ih L hL _ _ e

/-- Looking at `f` of an answer in the table is the same as drawing that value first. -/
theorem prodLog_old {β} (D : ∀ q, PMF (R q)) {p : ∀ q, PMF (R q)} {q : Q} (f : R q → β)
    (μ : PMF β) (p' : β → ∀ q, PMF (R q))
    (h : ((p q).map fun w => (f w, w)) = μ.bind fun a => (p' a q).map fun w => (a, w))
    (hne : ∀ a q', q' ≠ q → p' a q' = p q') {qs : List Q} (hq : q ∈ qs) (hn : qs.Nodup) :
    ((prodLog p qs).bind fun L => (ro D q L).map fun o => (f o.1, o.2)) =
      μ.bind fun a => (prodLog (p' a) qs).map fun L => (a, L) := by
  induction qs with
  | nil => simp at hq
  | cons q' qs ih =>
    rw [List.nodup_cons] at hn
    by_cases e : q = q'
    · subst e
      have e1 : ∀ a, prodLog (p' a) qs = prodLog p qs := fun a =>
        prodLog_congr fun q' hq' => hne a q' fun e => hn.1 (e ▸ hq')
      have := congrArg (fun x : PMF (β × R q) => x.bind fun o =>
        (prodLog p qs).map fun L => (o.1, (⟨q, o.2⟩ :: L : Log Q R))) h
      simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def] at this
      simp only [prodLog, e1, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
        Function.comp_def, ro_of_some D (Log.get_cons_self _ _ _), PMF.pure_map]
      rw [← this]; rfl
    · have hq' : q ∈ qs := by simpa [e] using hq
      have ih := ih hq' hn.2
      simp only [prodLog, hne _ q' (Ne.symm e), PMF.bind_bind, PMF.bind_map, PMF.map_bind,
        PMF.map_comp, Function.comp_def]
      rw [PMF.bind_comm μ]
      congr 1; funext w
      have := congrArg (PMF.map fun o : β × Log Q R => (o.1, (⟨q', w⟩ :: o.2 : Log Q R))) ih
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at this
      rw [← this]
      refine bind_congr_support _ fun L hL => ?_
      obtain ⟨w', hw'⟩ : ∃ w', Log.get L q = some w' := by
        rw [← Option.ne_none_iff_exists', Ne, Log.get_eq_none, prodLog_keys L hL]; simpa
      rw [ro_of_some D hw', ro_of_some D ((Log.get_cons_ne e _ _).trans hw')]
      simp [PMF.pure_map]

/-- The same for a query that is not in the table yet. -/
theorem prodLog_new {β} (D : ∀ q, PMF (R q)) {p : ∀ q, PMF (R q)} {q : Q} (f : R q → β)
    (μ : PMF β) (p' : β → ∀ q, PMF (R q))
    (h : ((D q).map fun w => (f w, w)) = μ.bind fun a => (p' a q).map fun w => (a, w))
    (hne : ∀ a q', q' ≠ q → p' a q' = p q') {qs : List Q} (hq : q ∉ qs) :
    ((prodLog p qs).bind fun L => (ro D q L).map fun o => (f o.1, o.2)) =
      μ.bind fun a => (prodLog (p' a) (q :: qs)).map fun L => (a, L) := by
  have e1 : ∀ a, prodLog (p' a) qs = prodLog p qs := fun a =>
    prodLog_congr fun q' hq' => hne a q' fun e => hq (e ▸ hq')
  have := congrArg (fun x : PMF (β × R q) => x.bind fun o =>
    (prodLog p qs).map fun L => (o.1, (⟨q, o.2⟩ :: L : Log Q R))) h
  simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def] at this
  simp only [prodLog, e1, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [← this]
  simp only [PMF.map, Function.comp_def]
  rw [PMF.bind_comm]
  refine bind_congr_support _ fun L hL => ?_
  rw [ro_of_none D (Log.get_eq_none.2 (by rwa [prodLog_keys L hL]))]
  simp [PMF.map, Function.comp_def]

end Sylvanite

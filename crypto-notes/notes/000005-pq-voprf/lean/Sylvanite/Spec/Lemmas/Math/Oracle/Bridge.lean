import Sylvanite.Spec.Lemmas.Math.Oracle.BridgeA
import Sylvanite.Spec.Lemmas.Math.Sampler.BasicMore
import Sylvanite.Spec.Lemmas.Eqns.Spec.Bridge
/-!
Facts about the random oracle `ro`, and a coupling of a computation run through `Bridge.lower` with its run through
`Bridge.raise`, so outputs agree in law.
-/
open PMF
namespace Sylvanite
open Privacy

theorem ro_fst {Q : Type} {R : Q → Type} [DecidableEq Q] (D : ∀ q, PMF (R q)) (q : Q)
    (L : Log Q R) : (ro D q L).map Prod.fst = (D q).map fun r => (L.get q).getD r := by
  cases h : L.get q with
  | none => simp [ro_of_none D h, PMF.map_comp, Function.comp_def]
  | some r => simp [ro_of_some D h, PMF.map, Function.comp_def]

theorem ro_get_ne {Q : Type} {R : Q → Type} [DecidableEq Q] (D : ∀ q, PMF (R q)) {q q' : Q}
    {L : Log Q R} {o : R q × Log Q R} (ho : o ∈ (ro D q L).support) (h : q' ≠ q) :
    o.2.get q' = L.get q' := by
  rcases mem_support_ro D ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> rw [e]
  exact Log.get_cons_ne h _ _

theorem prodLog_map {Q : Type} {R R' : Q → Type} {p : ∀ q, PMF (R q)} (g : ∀ q, R q → R' q)
    (T : Log Q R') (h : ∀ e ∈ T, ∀ w ∈ (p e.1).support, g e.1 w = e.2) :
    ∀ L ∈ (prodLog p T.keys).support, (L.map fun e => (⟨e.1, g e.1 e.2⟩ : Σ q, R' q)) = T := by
  induction T with
  | nil => simp [prodLog]
  | cons e T ih =>
    obtain ⟨q, r⟩ := e
    simp only [List.keys_cons, prodLog, support_bind, support_map, Set.mem_iUnion, Set.mem_image]
    rintro _ ⟨w, hw, L, hL, rfl⟩
    rw [List.map_cons, ih (fun e he => h e (by simp [he])) L hL, h ⟨q, r⟩ (by simp) w hw]

namespace Bridge
variable {Bq A Q : Type} {R : Q → Type} (β : Bridge Bq A Q R)
variable [DecidableEq Bq] [DecidableEq Q] [Fintype A] [Nonempty A]

theorem readList_run {q : Q} {w : β.W q} {s : β.S3} (h : s.1.get q = some w) (is : List (β.I q)) :
    (β.readList q is).run β.h3 s =
      PMF.pure (fun j => if j ∈ is then w j else Classical.arbitrary A, s) := by
  induction is with
  | nil => simp [readList]
  | cons i is ih =>
    simp only [readList, Comp.run_query, h3, dec_enc, ro_of_some _ h, PMF.pure_map, PMF.pure_bind,
      Comp.run_map, ih]
    congr 2; funext j
    by_cases e : j = i <;> simp [Function.update, e]

theorem read_run (q : Q) (s : β.S3) : (β.read q).run β.h3 s =
    (ro (unif β.W) q s.1).map fun o => ((β.split q o.1).1, (o.2, s.2)) := by
  obtain ⟨i, is, e⟩ := List.exists_cons_of_ne_nil
    (Finset.toList_eq_nil.not.2 (Finset.univ_nonempty (α := β.I q)).ne_empty)
  have hm : ∀ j, j = i ∨ j ∈ is := fun j => by rw [← List.mem_cons, ← e]; simp
  simp only [read, e, readList, Comp.run_map, Comp.run_query, h3, dec_enc, PMF.bind_map,
    PMF.map_bind, Function.comp_def]
  refine bind_congr_support _ fun o ho => ?_
  rw [β.readList_run (s := (o.2, s.2)) (ro_get _ ho)]
  simp only [PMF.pure_map, Function.comp]
  congr 4; funext j
  by_cases e : j = i
  · subst e; simp
  · simp [Function.update, e, (hm j).resolve_left e]

variable [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

noncomputable def cond₂ (T : Log Q R) (S : Log Q β.Rest) (q : Q) : PMF (β.W q) :=
  (unif β.W q).map fun w =>
    (β.split q).symm ((T.get q).getD (β.split q w).1, (S.get q).getD (β.split q w).2)

omit [DecidableEq Bq] [DecidableEq Q] in
theorem unif_W (q : Q) : unif β.W q =
    (unif R q).bind fun r => (unif β.Rest q).map fun s => (β.split q).symm (r, s) := by
  rw [unif, ← uniform_map_equiv (β.split q).symm, uniform_prod]
  simp [PMF.map_bind, PMF.map_comp, Function.comp_def]

omit [DecidableEq Bq] in
theorem cond₂_eq (T : Log Q R) (S : Log Q β.Rest) (q : Q) : β.cond₂ T S q =
    (unif R q).bind fun r => (unif β.Rest q).map fun s =>
      (β.split q).symm ((T.get q).getD r, (S.get q).getD s) := by
  rw [cond₂, unif_W]
  simp [PMF.map_bind, PMF.map_comp, Function.comp_def]

omit [DecidableEq Bq] in
theorem cond₂_ro (T : Log Q R) (S : Log Q β.Rest) (q : Q) : β.cond₂ T S q =
    (ro (unif R) q T).bind fun o => (ro (unif β.Rest) q S).map fun o' =>
      (β.split q).symm (o.1, o'.1) := by
  have : ((ro (unif R) q T).bind fun o => (ro (unif β.Rest) q S).map fun o' =>
      (β.split q).symm (o.1, o'.1)) = ((ro (unif R) q T).map Prod.fst).bind fun r =>
        ((ro (unif β.Rest) q S).map Prod.fst).map fun s => (β.split q).symm (r, s) := by
    simp [PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [this, ro_fst, ro_fst, cond₂_eq]
  simp [PMF.bind_map, PMF.map_comp, Function.comp_def]

noncomputable def κ₂ (s : β.Tab × Log Q R) : PMF β.S3 :=
  (prodLog (β.cond₂ s.2 s.1.1) s.2.keys).map fun LW => (LW, s.1.2)

def Inv₂ (s : β.Tab × Log Q R) : Prop :=
  s.2.NodupKeys ∧ ∀ q, s.2.get q = none → s.1.1.get q = none

/-- The typed world as one handler. -/
noncomputable abbrev g₂ := Comp.compose β.raise (ro (unif R))

theorem g₂_inr (q : Q) (s : β.Tab × Log Q R) :
    β.g₂ (.inr q) s = (ro (unif R) q s.2).map fun o => (o.1, s.1, o.2) := by
  simp [g₂, Comp.compose, raise, PMF.map_bind, PMF.pure_map]; rfl

theorem g₂_none {b : Bq} (h : β.dec b = none) (s : β.Tab × Log Q R) :
    β.g₂ (.inl b) s =
      (ro (unif (RB Bq A)) b s.1.2).map fun o => (o.1, (s.1.1, o.2), s.2) := by
  simp [g₂, Comp.compose, raise, h, PMF.map_bind, PMF.pure_map]; rfl

theorem g₂_some (q : Q) (i : β.I q) (s : β.Tab × Log Q R) :
    β.g₂ (.inl (β.enc ⟨q, i⟩)) s = (ro (unif R) q s.2).bind fun o =>
      (ro (unif β.Rest) q s.1.1).map fun o' =>
        ((β.split q).symm (o.1, o'.1) i, (o'.2, s.1.2), o.2) := by
  simp [g₂, Comp.compose, raise, dec_enc, PMF.map_bind, PMF.pure_map]; rfl

theorem inv₂ (x : Bq ⊕ Q) (s : β.Tab × Log Q R) (hs : β.Inv₂ s) :
    ∀ o ∈ (β.g₂ x s).support, β.Inv₂ o.2 := by
  have nd : ∀ q, ∀ o ∈ (ro (unif R) q s.2).support, o.2.NodupKeys := fun q o ho =>
    run_ro_nodup (unif R) (Comp.ask q) s.2 hs.1 o (by simpa using ho)
  have le : ∀ q, ∀ o ∈ (ro (unif R) q s.2).support, ∀ q', o.2.get q' = none → s.2.get q' = none :=
    fun q o ho q' h => by
      cases e : s.2.get q' with
      | none => rfl
      | some r => rw [ro_le _ ho q' r e] at h; cases h
  rcases x with b | q
  · cases hd : β.dec b with
    | none =>
      rw [β.g₂_none hd]; simp only [support_map]; rintro _ ⟨o, -, rfl⟩; exact hs
    | some x =>
      obtain ⟨q, i⟩ := x
      obtain rfl := β.dec_eq_some hd
      rw [g₂_some]; simp only [support_bind, support_map, Set.mem_iUnion]
      rintro _ ⟨o, ho, o', ho', rfl⟩
      refine ⟨nd q o ho, fun q' h => ?_⟩
      have : q' ≠ q := fun e => by subst e; rw [ro_get _ ho] at h; cases h
      exact (ro_get_ne _ ho' this).trans (hs.2 q' (le q o ho q' h))
  · rw [g₂_inr]; simp only [support_map]; rintro _ ⟨o, ho, rfl⟩
    exact ⟨nd q o ho, fun q' h => hs.2 q' (le q o ho q' h)⟩

theorem step₂ (x : Bq ⊕ Q) (s : β.Tab × Log Q R) (hs : β.Inv₂ s) :
    ((β.g₂ x s).bind fun o => (β.κ₂ o.2).map fun t => (o.1, t)) =
      (β.κ₂ s).bind fun t => (β.lower x).run β.h3 t := by
  obtain ⟨⟨S, J⟩, T⟩ := s
  have nd : T.keys.Nodup := hs.1
  rcases x with b | q
  · cases hd : β.dec b with
    | none =>
      simp only [β.g₂_none hd, κ₂, lower, Comp.run_ask, h3, hd, PMF.bind_map, PMF.map_comp,
        Function.comp_def]
      simp only [PMF.map, Function.comp_def]
      rw [PMF.bind_comm]
    | some x =>
      obtain ⟨q, i⟩ := x
      obtain rfl := β.dec_eq_some hd
      let p' (w : β.W q) := Function.update (β.cond₂ T S) q (PMF.pure w)
      have hne : ∀ a q', q' ≠ q → p' a q' = β.cond₂ T S q' := fun a q' h =>
        Function.update_of_ne h _ _
      have hh : ((β.cond₂ T S q).map fun w => (id w, w)) =
          (β.cond₂ T S q).bind fun a => (p' a q).map fun w => (a, w) := by
        simp [p', PMF.pure_map]; rfl
      have rhs : ((β.κ₂ ((S, J), T)).bind fun t => (β.lower (.inl (β.enc ⟨q, i⟩))).run β.h3 t) =
          ((prodLog (β.cond₂ T S) T.keys).bind fun LW =>
            (ro (unif β.W) q LW).map fun o => (id o.1, o.2)).map
            fun o => (o.1 i, (o.2, J)) := by
        simp only [κ₂, lower, Comp.run_ask, h3, hd, PMF.bind_map, PMF.map_bind, PMF.map_comp,
          Function.comp_def, id]
      have lhs : ∀ ks, (∀ o ∈ (ro (unif R) q T).support, o.2.keys = ks) →
          ((β.g₂ (.inl (β.enc ⟨q, i⟩)) ((S, J), T)).bind fun o =>
            (β.κ₂ o.2).map fun t => (o.1, t)) =
          ((β.cond₂ T S q).bind fun a => (prodLog (p' a) ks).map fun L => (a, L)).map
            fun o => (o.1 i, (o.2, J)) := by
        intro ks hks
        rw [g₂_some]
        conv_rhs => rw [cond₂_ro]
        simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, κ₂]
        refine bind_congr_support _ fun o ho => bind_congr_support _ fun o' ho' => ?_
        have : β.cond₂ o.2 o'.2 = p' ((β.split q).symm (o.1, o'.1)) := by
          funext q'
          by_cases e : q' = q
          · subst e
            simp [p', cond₂, ro_get _ ho, ro_get _ ho', PMF.map, Function.comp_def]
          · rw [hne _ _ e, cond₂, cond₂, ro_get_ne _ ho e, ro_get_ne _ ho' e]
        rw [this, hks o ho]
      rw [rhs]
      cases hg : T.get q with
      | some r =>
        have hq : q ∈ T.keys := by
          by_contra h; rw [Log.get_eq_none.2 h] at hg; cases hg
        rw [prodLog_old (unif β.W) id _ p' hh hne hq nd]
        exact lhs _ fun o ho => by
          rw [ro_of_some _ hg] at ho; simp at ho; rw [ho]
      | none =>
        have e3 : β.cond₂ T S q = unif β.W q := by
          simp [cond₂, hg, show S.get q = none from hs.2 q hg, PMF.map, Function.comp_def]
        rw [prodLog_new (unif β.W) id (β.cond₂ T S q) p' (e3 ▸ hh) hne (Log.get_eq_none.1 hg)]
        exact lhs _ fun o ho => by
          rw [ro_of_none _ hg] at ho; simp at ho; obtain ⟨r, rfl⟩ := ho; rfl
  · have rhs : ((β.κ₂ ((S, J), T)).bind fun t => (β.lower (.inr q)).run β.h3 t) =
        ((prodLog (β.cond₂ T S) T.keys).bind fun LW =>
          (ro (unif β.W) q LW).map fun o => ((β.split q o.1).1, o.2)).map
          fun o => (o.1, (o.2, J)) := by
      simp only [κ₂, lower, read_run, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [rhs, g₂_inr]
    cases hg : T.get q with
    | some r =>
      have hq : q ∈ T.keys := by
        by_contra h; rw [Log.get_eq_none.2 h] at hg; cases hg
      rw [prodLog_old (unif β.W) (fun w => (β.split q w).1) (PMF.pure r) (fun _ => β.cond₂ T S) ?_
        (fun _ _ _ => rfl) hq nd]
      · simp [κ₂, ro_of_some _ hg, PMF.map_comp, Function.comp_def, PMF.pure_map]
      · simp [cond₂, PMF.map_comp, Function.comp_def, hg]
    | none =>
      rw [prodLog_new (unif β.W) (fun w => (β.split q w).1) (unif R q)
        (fun r => β.cond₂ (⟨q, r⟩ :: T) S) ?_ ?_ (Log.get_eq_none.1 hg)]
      · simp [κ₂, ro_of_none _ hg, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
      · conv_lhs => rw [unif_W]
        simp [cond₂_eq, show S.get q = none from hs.2 q hg, PMF.map_bind, PMF.map_comp,
          Function.comp_def]
      · intro r q' h; rw [cond₂, cond₂, Log.get_cons_ne h]

/-- The typed answers that a table of full answers holds. -/
def typed (LW : Log Q β.W) : Log Q R := LW.map fun e => ⟨e.1, (β.split e.1 e.2).1⟩

omit [DecidableEq Bq] [Fintype A] [Nonempty A] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem get_typed (LW : Log Q β.W) (q : Q) :
    (β.typed LW).get q = (LW.get q).map fun w => (β.split q w).1 := by
  induction LW with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨q', w⟩ := e
    by_cases h : q = q'
    · subst h; simp [typed]
    · rw [Log.get_cons_ne h, ← ih]; exact Log.get_cons_ne h _ _

omit [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem link_of_κ₁ {L : Log Bq (RB Bq A)} {t} (ht : t ∈ (β.κ₁ L).support) :
    t.2 = L ∧ β.Link L (β.typed t.1.1) := by
  simp only [κ₁, support_map] at ht
  obtain ⟨LW, hLW, rfl⟩ := ht
  have key : ∀ q, LW.get q = none ↔ ¬ ∃ i, L.get (β.enc ⟨q, i⟩) ≠ none := fun q => by
    rw [Log.get_eq_none, prodLog_keys LW hLW, β.mem_qs]
  refine ⟨rfl, fun q w hw => ?_, fun q hq => ?_⟩
  · rw [get_typed]
    cases e : LW.get q with
    | none => exact absurd ⟨Classical.arbitrary _, by simp [hw]⟩ ((key q).1 e)
    | some w' =>
      have := prodLog_get LW hLW q w' e
      simp only [cond, support_map] at this
      obtain ⟨w'', -, rfl⟩ := this
      have : β.merge L q w'' = w := by funext i; simp [merge, hw]
      rw [this]; rfl
  · by_contra h
    exact hq (by rw [get_typed, (key q).2 h]; rfl)

/-- The run in the real world and the run in the typed world have a joint law in which the
outputs are equal and the tables agree. -/
theorem couple {α} (c : Comp (Bq ⊕ Q) (SumR (RB Bq A) R) α) :
    ∃ μ : PMF (α × Log Bq (RB Bq A) × Log Q R),
      (μ.map fun o => (o.1, o.2.1)) = (c.subst β.lower).run (ro (unif (RB Bq A))) [] ∧
      (μ.map fun o => (o.1, o.2.2)) =
        ((c.sim β.raise ([], [])).run (ro (unif R)) []).map (fun o => (o.1.1, o.2)) ∧
      ∀ o ∈ μ.support, β.Link o.2.1 o.2.2 := by
  refine ⟨((c.subst β.lower).run β.h4 (([], []), [])).map
    fun o => (o.1, o.2.2, β.typed o.2.1.1), ?_, ?_, ?_⟩
  · rw [← run₁]
    simp only [PMF.map_comp, PMF.map_bind, Function.comp_def, κ₁]
    conv_rhs => rw [← PMF.bind_pure (Comp.run _ _ _)]
    congr 1; funext o
    exact PMF.map_const _ _
  · have e1 := Comp.run_proj (h := β.h4) (h' := β.h3) Prod.fst
      (fun b s => by simp only [h4, PMF.map_comp]; exact PMF.map_id _) (c.subst β.lower)
      (([], []), [])
    have e2 := Comp.run_kernel β.κ₂ β.Inv₂ β.inv₂ β.step₂ c (([], []), [])
      ⟨List.nodupKeys_nil, fun _ _ => rfl⟩
    have e3 : β.κ₂ (([], []), []) = PMF.pure ([], []) := by simp [κ₂, prodLog, PMF.pure_map]
    rw [e3, PMF.pure_bind, ← Comp.run_subst, ← e1] at e2
    have e4 := congrArg (PMF.map fun o : α × β.S3 => (o.1, β.typed o.2.1)) e2
    simp only [PMF.map_comp, PMF.map_bind, Function.comp_def] at e4
    simp only [PMF.map_comp, Function.comp_def, ← e4, Comp.run_sim]
    refine bind_congr_support _ fun o ho => ?_
    have hi := Comp.run_inv β.g₂ β.Inv₂ β.inv₂ c _ ⟨List.nodupKeys_nil, fun _ _ => rfl⟩ o ho
    simp only [κ₂, PMF.map_comp, Function.comp_def]
    rw [← PMF.map_const (prodLog (β.cond₂ o.2.2 o.2.1.1) o.2.2.keys)]
    refine map_congr_support _ fun LW hLW => ?_
    refine congrArg (Prod.mk o.1) (prodLog_map (fun q w => (β.split q w).1) o.2.2 ?_ LW hLW)
    intro e he w hw
    simp only [cond₂, support_map] at hw
    obtain ⟨w', -, rfl⟩ := hw
    simp [Log.get_of_mem hi.1 (q := e.1) (r := e.2) he]
  · rw [← run₁]
    simp only [support_map, support_bind, Set.mem_iUnion, Set.mem_image]
    rintro _ ⟨_, ⟨o, -, t, ht, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := β.link_of_κ₁ ht
    exact h1.symm ▸ h2

/-- The output has the same law in both worlds. -/
theorem law {α} (c : Comp (Bq ⊕ Q) (SumR (RB Bq A) R) α) :
    ((c.subst β.lower).run (ro (unif (RB Bq A))) []).map Prod.fst =
      ((c.sim β.raise ([], [])).run (ro (unif R)) []).map fun o => o.1.1 := by
  obtain ⟨μ, h1, h2, -⟩ := β.couple c
  have := congrArg (PMF.map Prod.fst) h2
  simp only [PMF.map_comp, Function.comp_def] at this
  rw [← h1, ← this, PMF.map_comp]; rfl

end Bridge

end Sylvanite

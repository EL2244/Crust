import Sylvanite.Proof.Math.Cost.Law
import Sylvanite.Proof.Math.Protocol.Bytes.Kid
import Sylvanite.Proof.Math.Protocol.Bytes.Full
/-! The bridge from a table that is not empty, and programmed answers. -/
open PMF
namespace Sylvanite
open _root_.Sylvanite.Comp

section
variable {Q : Type} {R : Q → Type} [DecidableEq Q] {α : Type}

/-- Answers from `E` where it has an entry. -/
def patch (E : Log Q R) (q : Q) : Comp Q R (R q) := (E.get q).elim (ask q) .pure

theorem Log.get_app (E L : Log Q R) (q : Q) : Log.get (E ++ L) q = (E.get q).or (L.get q) := by
  induction E with
  | nil => simp
  | cons e E ih =>
    obtain ⟨q', r⟩ := e
    by_cases h : q = q'
    · subst h; simp
    · rw [List.cons_append, Log.get_cons_ne h, Log.get_cons_ne h, ih]

theorem out_patch (D : ∀ q, PMF (R q)) (E : Log Q R) (c : Comp Q R α) (L : Log Q R) :
    out D (c.subst (patch E)) L = out D c (E ++ L) := by
  rw [out, out, run_subst]
  refine run_fst_eq (fun L L' : Log Q R => ∀ q, L'.get q = (E.get q).or (L.get q)) ?_ c
    (Log.get_app E L)
  intro q L L' h
  cases e : E.get q with
  | some r =>
    simp only [patch, e, Option.elim, run_pure]
    rw [ro_of_some D (r := r) (by simp [h, e])]
    exact Lift.pure ⟨rfl, h⟩
  | none =>
    simp only [patch, e, Option.elim, run_ask]
    refine (lift_ro D D id (PMF.map_id _) (by simp [h, e])).mono ?_ le_rfl
    rintro ⟨r, M⟩ ⟨r', M'⟩ ⟨e1, ⟨-, e2, e3⟩ | ⟨-, e2, e3⟩⟩ <;> dsimp only [id] at e1 e2 e3 <;>
      subst e1 e2 e3
    · exact ⟨rfl, h⟩
    · refine ⟨rfl, fun q' => ?_⟩
      by_cases k : q' = q
      · subst k; simp [e]
      · simp only [Log.get_cons_ne k, h]

theorem eval_patch (E : Log Q R) (H : ∀ q, R q) (q : Q) :
    (patch E q).eval H = PMF.pure (E.overlay H q) := by
  unfold patch Log.overlay; cases E.get q <;> rfl
end

namespace Bridge
variable {Bq A Q : Type} {R : Q → Type} (β : Bridge Bq A Q R)
variable [DecidableEq Bq] [DecidableEq Q] [Fintype A] [Nonempty A] [∀ q, Fintype (R q)]
  [∀ q, Nonempty (R q)]

/-- The remainders that a table of full answers holds. -/
def rests (LW : Log Q β.W) : Log Q β.Rest := LW.map fun e => ⟨e.1, (β.split e.1 e.2).2⟩

omit [DecidableEq Bq] [Fintype A] [Nonempty A] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem get_rests (LW : Log Q β.W) (q : Q) :
    (β.rests LW).get q = (LW.get q).map fun w => (β.split q w).2 := by
  induction LW with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨q', w⟩ := e
    by_cases h : q = q'
    · subst h; simp [rests]
    · rw [Log.get_cons_ne h, ← ih]; exact Log.get_cons_ne h _ _

omit [DecidableEq Bq] [DecidableEq Q] [Fintype A] [Nonempty A] [∀ q, Fintype (R q)]
  [∀ q, Nonempty (R q)] in
theorem keys_typed (LW : Log Q β.W) : (β.typed LW).keys = LW.keys := by
  simp [typed, List.keys, Function.comp_def]

omit [DecidableEq Q] in
theorem prodLog_pure {R : Q → Type} {p : ∀ q, PMF (R q)} (L : Log Q R)
    (h : ∀ e ∈ L, p e.1 = PMF.pure e.2) : prodLog p L.keys = PMF.pure L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨q, r⟩ := e
    rw [List.keys_cons, prodLog, h ⟨q, r⟩ (by simp), ih fun e he => h e (by simp [he])]
    simp [PMF.pure_map]

theorem run_h3 {α} (c : Comp (Bq ⊕ Q) (SumR (RB Bq A) R) α) {LW : Log Q β.W} (hn : LW.NodupKeys)
    (J) : ((c.subst β.lower).run β.h3 (LW, J)).map Prod.fst =
      out (unif R) (Prod.fst <$> c.sim β.raise (β.rests LW, J)) (β.typed LW) := by
  have hn' : (β.typed LW).NodupKeys := by rwa [List.NodupKeys, keys_typed]
  have e2 := Comp.run_kernel β.κ₂ β.Inv₂ β.inv₂ β.step₂ c ((β.rests LW, J), β.typed LW)
    ⟨hn', fun q h => by
      rw [get_typed, Option.map_eq_none_iff] at h; simp [get_rests, h]⟩
  have e3 : β.κ₂ ((β.rests LW, J), β.typed LW) = PMF.pure (LW, J) := by
    rw [κ₂, keys_typed, prodLog_pure LW, PMF.pure_map]
    rintro ⟨q, w⟩ he
    have := Log.get_of_mem hn he
    simp only [cond₂, get_typed, get_rests, this, Option.map_some, Option.getD_some,
      Prod.mk.eta, Equiv.symm_apply_apply]
    exact PMF.map_const _ _
  rw [e3, PMF.pure_bind, ← Comp.run_subst] at e2
  rw [← e2, out, run_map, run_sim]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  conv_rhs => rw [PMF.map]
  congr 1; funext o
  exact PMF.map_const _ _

/-- The typed tables that a table of strings stands for. -/
noncomputable def lift (L : Log Bq (RB Bq A)) : PMF (Log Q R × β.Tab) :=
  (β.κ₁ L).map fun x => (β.typed x.1.1, β.rests x.1.1, x.1.2)

theorem law_from {α} (c : Comp (Bq ⊕ Q) (SumR (RB Bq A) R) α) (L : Log Bq (RB Bq A)) :
    out (unif _) (c.subst β.lower) L = (β.lift L).bind fun x =>
      out (unif R) (Prod.fst <$> c.sim β.raise x.2) x.1 := by
  have e := congrArg (PMF.map Prod.fst) (Comp.run_kernel β.κ₁ (fun _ => True)
    (fun _ _ _ _ _ => trivial) (fun b L _ => β.step₁ b L) (c.subst β.lower) L trivial)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at e
  rw [lift, PMF.bind_map, out, PMF.map]
  refine Eq.trans ?_ (e.trans (bind_congr_support _ fun x hx => ?_))
  · congr 1; funext o; exact (PMF.map_const _ _).symm
  · simp only [κ₁, support_map] at hx
    obtain ⟨LW, hLW, rfl⟩ := hx
    have e1 := congrArg (PMF.map Prod.fst) (Comp.run_proj (h := β.h4) (h' := β.h3) Prod.fst
      (fun b s => by simp only [h4, PMF.map_comp]; exact PMF.map_id _) (c.subst β.lower)
      ((LW, β.junk L), L))
    rw [PMF.map_comp] at e1
    refine e1.trans (β.run_h3 c ?_ _)
    rw [List.NodupKeys, prodLog_keys LW hLW]; exact β.qs_nodup L

omit [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem lift_support {L : Log Bq (RB Bq A)} {x} (hx : x ∈ (β.lift L).support) :
    x.1.length ≤ L.length ∧ ∀ e ∈ x.1, ∃ i, β.enc ⟨e.1, i⟩ ∈ L.keys := by
  simp only [lift, κ₁, support_map] at hx
  obtain ⟨_, ⟨LW, hLW, rfl⟩, rfl⟩ := hx
  have hk : (β.typed LW).keys = β.qs L := by rw [keys_typed, prodLog_keys LW hLW]
  refine ⟨?_, fun e he => ?_⟩
  · have : (β.qs L).length ≤ L.length := by
      clear hk hLW
      induction L with
      | nil => simp [qs]
      | cons e L ih => unfold qs; split <;> [split; skip] <;> simp <;> omega
    rw [← hk] at this; simpa [List.keys] using this
  · obtain ⟨i, hi⟩ := β.mem_qs.1 (hk ▸ List.mem_keys_of_mem he)
    exact ⟨i, by simpa [Log.get_eq_none] using hi⟩

/-! ### Programmed answers -/

/-- The function after the answers in `E` are set. -/
noncomputable def patchFn (E : Log Q R) (O : Bq → A) (b : Bq) : A :=
  match β.dec b with
  | some ⟨q, i⟩ => (β.split q).symm
      (E.overlay (β.typedFn O) q, (β.split q fun j => O (β.enc ⟨q, j⟩)).2) i
  | none => O b

/-- The same, as seen by a program over strings and typed queries. -/
noncomputable def patchC (E : Log Q R) :
    ∀ x : Bq ⊕ Q, Comp (Bq ⊕ Q) (SumR (RB Bq A) R) (SumR (RB Bq A) R x)
  | .inr q => liftR (patch E q)
  | .inl b => match β.dec b with
    | some ⟨q, i⟩ => do
      let w ← liftL (β.readList q Finset.univ.toList)
      (fun r => (β.split q).symm (r, (β.split q w).2) i) <$> liftR (patch E q)
    | none => ask (Q := Bq ⊕ Q) (R := SumR (RB Bq A) R) (.inl b)

omit [DecidableEq Bq] [DecidableEq Q] [Fintype A] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem eval_readAll (O : Bq → A) (q : Q) : (β.readList q Finset.univ.toList).eval O =
    PMF.pure fun j => O (β.enc ⟨q, j⟩) := by
  have : ∀ is, (β.readList q is).eval O =
      PMF.pure fun j => if j ∈ is then O (β.enc ⟨q, j⟩) else Classical.arbitrary A := by
    intro is
    induction is with
    | nil => simp [readList]
    | cons i is ih =>
      simp only [readList, eval_query, eval_map, ih, PMF.pure_map]
      congr 1; funext j
      by_cases e : j = i <;> simp [Function.update, e]
  simp [this]

omit [DecidableEq Bq] [Fintype A] [Nonempty A] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem typedFn_patchFn (E : Log Q R) (O : Bq → A) :
    β.typedFn (β.patchFn E O) = E.overlay (β.typedFn O) := by
  funext q; simp [typedFn, patchFn, dec_enc]

omit [DecidableEq Bq] [DecidableEq Q] [Fintype A] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem eval_lower {α} (c : Comp (Bq ⊕ Q) (SumR (RB Bq A) R) α) (O : Bq → A) :
    (c.subst β.lower).eval O = c.eval fun | .inl b => O b | .inr q => β.typedFn O q :=
  eval_subst_of _ O _ (by rintro (b | q); exacts [rfl, β.eval_read O q]) c

omit [DecidableEq Bq] [Fintype A] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem eval_patchC {α} (E : Log Q R) (c : Comp (Bq ⊕ Q) (SumR (RB Bq A) R) α) (O : Bq → A) :
    ((c.subst (β.patchC E)).subst β.lower).eval O = (c.subst β.lower).eval (β.patchFn E O) := by
  rw [eval_lower, eval_lower]
  refine eval_subst_of _ _ _ ?_ c
  have hR : ∀ q, (liftR (patch E q) : Comp (Bq ⊕ Q) (SumR (RB Bq A) R) _).eval
      (fun | .inl b => O b | .inr q => β.typedFn O q) = PMF.pure (E.overlay (β.typedFn O) q) :=
    fun q => (eval_subst_of (β.typedFn O) _ _ (fun _ => rfl) _).trans (eval_patch ..)
  rintro (b | q)
  · simp only [patchC, patchFn]
    split
    · rw [eval_bind, liftL, eval_subst_of O _ _ (fun _ => rfl), eval_readAll, PMF.pure_bind,
        eval_map, hR, PMF.pure_map]
    · rfl
  · simp only [patchC, hR, typedFn_patchFn]

omit [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem raise_readAll (H : ∀ q, R q) (q : Q) (t : β.Tab) :
    ((liftL (β.readList q Finset.univ.toList)).sim β.raise t).eval H =
      (ro (unif β.Rest) q t.1).map fun o => ((β.split q).symm (H q, o.1), o.2, t.2) := by
  have h1 : ∀ (is) (t : β.Tab) s, t.1.get q = some s →
      ((liftL (β.readList q is)).sim β.raise t).eval H = PMF.pure
        (fun j => if j ∈ is then (β.split q).symm (H q, s) j else Classical.arbitrary A, t) := by
    intro is t s h
    induction is with
    | nil => simp [readList, liftL]
    | cons i is ih =>
      simp only [liftL] at ih
      simp only [readList, liftL, subst_query, subst_map, sim_bind, sim_ask, sim_map, raise, dec_enc,
        eval_bind, eval_query, eval_sample, ro_of_some _ h, PMF.pure_bind, eval_pure, eval_map, ih,
        PMF.pure_map]
      congr 2; funext j
      by_cases e : j = i <;> simp [Function.update, e]
  obtain ⟨i, is, e⟩ := List.exists_cons_of_ne_nil
    (Finset.toList_eq_nil.not.2 (Finset.univ_nonempty (α := β.I q)).ne_empty)
  have hm : ∀ j, j = i ∨ j ∈ is := fun j => by rw [← List.mem_cons, ← e]; simp
  simp only [liftL] at h1
  simp only [e, readList, liftL, subst_query, subst_map, sim_bind, sim_ask, sim_map, raise, dec_enc,
    eval_bind, eval_query, eval_sample, eval_pure, eval_map, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.map]
  refine bind_congr_support _ fun o ho => ?_
  rw [h1 is (o.2, t.2) o.1 (ro_get _ ho), PMF.pure_map]
  simp only [Function.comp]
  congr 2; funext j
  by_cases e : j = i
  · subst e; simp
  · simp [Function.update, e, (hm j).resolve_left e]

omit [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem raise_liftR {α} (c : Comp Q R α) (t : β.Tab) : (liftR c).sim β.raise t = (·, t) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg _ (funext ih)
  | sample p k ih => exact congrArg _ (funext ih)

omit [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem raise_patchC {α} (E : Log Q R) (c : Comp (Bq ⊕ Q) (SumR (RB Bq A) R) α) (t : β.Tab)
    (H : ∀ q, R q) : ((c.subst (β.patchC E)).sim β.raise t).eval H =
      ((c.sim β.raise t).subst (patch E)).eval H := by
  rw [eval_subst_of (E.overlay H) H _ (eval_patch E H), sim_subst, eval_sim, eval_sim]
  congr 1; funext x t
  rcases x with b | q
  · simp only [patchC, raise]
    split
    · rename_i h
      simp only [h, sim_bind, sim_map, raise_liftR, eval_bind, eval_map, raise_readAll, eval_patch,
        PMF.pure_map, PMF.bind_map, eval_query, eval_sample, eval_pure, Function.comp_def,
        Equiv.apply_symm_apply]
    · rename_i h
      simp only [sim_ask, raise, h, eval_sample, eval_pure]
  · simp only [patchC, raise, raise_liftR, eval_map, eval_patch, PMF.pure_map, eval_query, eval_pure]

end Bridge
end Sylvanite

import Refine.Aggregate.Proof.Table.EvalRun
import Refine.Aggregate.Proof.Table.EvalTabs
import Refine.Aggregate.Proof.Table.EvalTpl
open Refine.Aggregate.Field aggregate_verify.table aggregate_verify.table.eval

namespace Refine.Aggregate.Table.Eval
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop aggregate_verify
open Aggregate.Iop.Fields (K E2 E4)
open Refine.Aggregate.Terms hiding pt

set_option linter.unusedSectionVars false

variable {N : Usize}

theorem add_weighed_spec (L : TermList E4) (P : ℕ → ℕ → E4) (kp g : Array Wd N) (tb : Array (Tables 4#usize) N)
    (ty : Usize) (f h : ℕ → E4) (ht : TabsOk L P tb) (hty : ty.val < L.types.length) (hf : Holds kp.val f)
    (hg : Holds g.val h) :
    add_weighed kp g tb ty ⦃ a => Holds a.val fun k => f k + h k * L.tyEq (P k) ty.val ⦄ := by
  unfold add_weighed add_weighed_loop
  refine range_loop _ N.val (fun i (v : Array Wd N) => Holds v.val (upTo i f fun k => f k + h k * L.tyEq (P k) ty.val))
    _ _ _ rfl rfl hf.start ?_ ?_
  · intro i it it' v hi e hv
    unfold add_weighed_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step as ⟨w, back, hw, hback⟩
    step as ⟨y, hy⟩
    have h1 := hv.here (by simpa using hi)
    have h2 := hg i.val (by simpa using hi)
    rw [← hw] at h1
    rw [← hy] at h2
    step with Wide_reduce_spec _ h2.1 as ⟨x, hx⟩
    step as ⟨u, hu⟩
    have u0 : TabOk L (P i.val) u := hu ▸ ht.2 i.val _
    have := u0.ty.1
    step as ⟨z, hz⟩
    step with Wide_add_mul_spec _ _ _ h1.1 as ⟨w', hw1, hw2⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, Array.set_val_eq]
    exact hv.next ⟨hw1, by rw [hw2, h1.2, hx, h2.2, hz, u0.ty.get]⟩
  · intro it v e hv
    unfold add_weighed_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv.done (by simp)⟩

theorem add_products_spec (acc kp : Array Wd N) (x : Array El N) (f g h : ℕ → E4) (hf : Holds acc.val f)
    (hg : Holds kp.val g) (hx : Reads x.val h) :
    add_products acc kp x ⦃ a => Holds a.val fun k => f k + g k * h k ⦄ := by
  unfold add_products add_products_loop
  refine range_loop _ N.val (fun i (v : Array Wd N) => Holds v.val (upTo i f fun k => f k + g k * h k))
    _ _ _ rfl rfl hf.start ?_ ?_
  · intro i it it' v hi e hv
    unfold add_products_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step as ⟨w, back, hw, hback⟩
    step as ⟨y, hy⟩
    have h1 := hv.here (by simpa using hi)
    have h2 := hg i.val (by simpa using hi)
    have h3 := hx i.val (by simpa using hi)
    rw [← hw] at h1
    rw [← hy] at h2
    step with Wide_reduce_spec _ h2.1 as ⟨r, hr⟩
    step as ⟨z, hz⟩
    rw [← hz] at h3
    step with Wide_add_mul_spec _ _ _ h1.1 as ⟨w', hw1, hw2⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, Array.set_val_eq]
    exact hv.next ⟨hw1, by rw [hw2, h1.2, hr, h2.2, h3]⟩
  · intro it v e hv
    unfold add_products_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv.done (by simp)⟩

theorem kappas_spec (P : ℕ → ℕ → E4) (t : terms.Terms 4#usize) (tb : Array (Tables 4#usize) N)
    (hL : (absTerms t).Formed) (ht : TabsOk (absTerms t) P tb) :
    Terms.kappas t tb ⦃ r => ∃ v, r = .Ok v ∧ Rows IsW v.val t.templates.length
      fun u k => (absTerms t).kappa (P k) (absTerms t).terms.length u ⦄ := by
  have hN := ht.1
  have ets := absTerms_terms t
  have etp := absTerms_tpls t
  generalize absTerms t = L at *
  have ln : L.terms.length = t.terms.length := by simp [ets]
  have lp : L.tpls.length = t.templates.length := by simp [etp]
  unfold Terms.kappas Terms.kappas_loop
  step as ⟨z, hz1, _, hz⟩
  have hc : (core.clone.CloneArray N (field.Wide.Insts.CoreCloneClone 4#usize)).clone (Array.repeat N z) =
      ok (Array.repeat N z) := by
    obtain ⟨a, h1, h2⟩ := spec_imp_exists (core.array.CloneArray.clone_spec (field.Wide.Insts.CoreCloneClone 4#usize)
      (Array.repeat N z) fun x _ => by
        obtain ⟨y, e, rfl⟩ := spec_imp_exists (Wide_clone_spec x)
        exact e)
    exact h2 ▸ h1
  step with alloc.vec.from_elem_spec _ _ _ hc as ⟨k0, hk0, _⟩
  refine loop.spec_decr_nat (fun x => t.terms.length - x.2.val)
    (fun x => x.2.val ≤ t.terms.length ∧ Rows IsW x.1.val t.templates.length fun u k => L.kappa (P k) x.2.val u) _ _ _ ?_
    ⟨by simp, by simp [hk0], fun u hu => ?_⟩
  swap
  · simp only [hk0, List.getElem_replicate, Array.repeat_val]
    exact Each.replicate _ ⟨hz1, hz⟩
  rintro ⟨kp, i⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold Terms.kappas_loop.body
  dsimp only
  split_ifs with c
  swap
  · exact (spec_ok _).2 ⟨_, rfl, by rw [ln, show t.terms.length = i.val by scalar_tac]; exact h2⟩
  have hi : i.val < t.terms.val.length := by scalar_tac
  step as ⟨x, hx⟩
  step as ⟨ty, hty⟩
  step as ⟨x', hx'⟩
  obtain rfl : x' = x := hx'.trans hx.symm
  step as ⟨tpl, htpl⟩
  have ei : L.term i.val = absTerm x' := by rw [term_eq ets hi, hx]
  have ety : ty.val = (L.term i.val).ty := by rw [hty, cast32, ei]; rfl
  have etpl : tpl.val = (L.term i.val).tpl := by rw [htpl, cast32, ei]; rfl
  have hf := hL.2.2.2.2.2.2 _ (L.term_mem (x := i.val) (ln ▸ hi))
  have hlt : tpl.val < t.templates.val.length := by have := hf.2.1; scalar_tac
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (terms.Template 4#usize))
      (alloc.vec.Vec.deref t.templates) tpl = ok (some t.templates.val[tpl.val]) := by
    simp [core.slice.Slice.get, core.slice.index.Usize.get, deref_val, hlt]
  rw [hget]
  simp only [bind_tc_ok, core.option.Option.ok_or_some, branch_ok]
  have eof : L.tplOf (L.term i.val) = absTpl t.templates.val[tpl.val] := by
    simp [TermList.tplOf, ← etpl, etp, hlt]
  have hrb := (hL.2.2.2.2.2.1 _ (by rw [etp]; exact List.mem_map_of_mem (List.getElem_mem hlt))).1
  refine spec_bind (row_table_spec _ hrb) ?_
  rintro _ ⟨kr, rfl, hk, erb⟩
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (stretch_spec L P _ i tb kr hL (by rw [deref_val]; exact ets) ht (by simpa [deref_val] using hi) hk
    (by rw [eof]; exact erb)) ?_
  rintro _ ⟨g, j, rfl, j1, j2, same, hg⟩
  simp only [branch_ok, bind_tc_ok]
  have j3 : j.val ≤ t.terms.length := by simpa [deref_val] using j2
  step as ⟨u, hu⟩
  have u0 : TabOk L (P 0) u := hu ▸ ht.2 0 _
  have := u0.ty.1
  have hty' : ty.val < L.types.length := ety ▸ hf.1
  rw [if_neg (by scalar_tac)]
  have := h2.1
  step as ⟨a, back, ha, hback⟩
  have a0 := h2.2 tpl.val (by omega)
  rw [← ha] at a0
  step with add_weighed_spec L P a g tb ty _ _ ht hty' a0 hg as ⟨a', ha'⟩
  refine ⟨j3, ⟨by simp [hback, h2.1], fun v hv => ?_⟩, by omega⟩
  simp only [hback, alloc.vec.Vec.set_val_eq, List.getElem_set]
  have key (k) := L.kappa_stretch (P k) j1.le same v
  split_ifs with e
  · subst e
    exact ha'.congr fun k _ => by rw [key, if_pos etpl.symm, ety]
  · exact (h2.2 v _).congr fun k _ => by rw [key, if_neg (etpl ▸ e), add_zero]

theorem eval_n_spec (P : ℕ → ℕ → E4) (t : terms.Terms 4#usize) (tb : Array (Tables 4#usize) N)
    (hL : (absTerms t).Formed) (ht : TabsOk (absTerms t) P tb) :
    Terms.eval_n t tb ⦃ r => ∃ v, r = .Ok v ∧ Reads v.val fun k => value t (P k) ⦄ := by
  unfold Terms.eval_n Terms.eval_n_loop
  refine spec_bind (template_values_spec P t tb hL ht) ?_
  rintro _ ⟨tv, rfl, htv⟩
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (kappas_spec P t tb hL ht) ?_
  rintro _ ⟨kp, rfl, hkp⟩
  simp only [branch_ok, bind_tc_ok]
  step as ⟨z, hz1, _, hz⟩
  refine spec_bind (range_loop _ t.templates.length
    (fun i (v : Array Wd N) => Holds v.val fun k => (absTerms t).total (P k) i)
    (fun v => Holds v.val fun k => value t (P k)) _ _ (by simp [hkp.1]) rfl
    (by rw [Array.repeat_val]; exact Each.replicate _ ⟨hz1, hz⟩) ?_ ?_) fun acc hacc => ?_
  · intro i it it' v hi e hv
    unfold Terms.eval_n_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    have := hkp.1
    have := htv.1
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have a0 := hkp.2 i.val (by omega)
    have b0 := htv.2 i.val (by omega)
    rw [← ha] at a0
    rw [← hb] at b0
    step with add_products_spec v a b _ _ _ hv a0 b0 as ⟨w, hw⟩
    exact ⟨_, rfl, hw.congr fun k _ => (TermList.total_succ _ _ _).symm⟩
  · intro it v e hv
    unfold Terms.eval_n_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hv.congr fun k _ => ?_⟩
    have lp : (absTerms t).tpls.length = t.templates.length := by simp [absTerms_tpls]
    rw [← lp]
    exact TermList.total_eq_value _ _ fun x hx => (hL.2.2.2.2.2.2 x hx).2.1
  · step with reduced_spec acc _ hacc as ⟨v, hv⟩
    exact ⟨_, rfl, hv⟩

theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl

theorem residual_err {T : Type} (e : base.Error) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
      (core.convert.FromSame base.Error) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Refine.Aggregate.Table.Eval

namespace Refine.Aggregate.Table
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop aggregate_verify Refine.Aggregate.Table.Eval

@[step] theorem eval_spec (t : terms.Terms 4#usize) (p : Slice (field.E 4#usize))
    (hL : (absTerms t).Formed) :
    Terms.eval t p ⦃ r =>
      if p.length = t.mu_max.val + t.m_max.val + 2 + t.lty.val then ∃ v, r = .Ok v ∧ toE4 v = value t (pt4 p.val)
      else ∃ e, r = .Err e ⦄ := by
  unfold Terms.eval
  refine spec_bind (tables_spec t p hL) fun r hr => ?_
  split_ifs at hr ⊢ with c
  · obtain ⟨tb, rfl, htb⟩ := hr
    simp only [branch_ok, bind_tc_ok]
    refine spec_bind (eval_n_spec (fun _ => pt4 p.val) t _ hL ⟨by simp, fun k hk => ?_⟩) ?_
    · obtain rfl : k = 0 := by simpa using hk
      exact htb
    rintro _ ⟨v, rfl, hv⟩
    simp only [branch_ok, bind_tc_ok]
    step as ⟨e, he⟩
    exact ⟨_, rfl, he ▸ hv 0 _⟩
  · obtain ⟨e, rfl⟩ := hr
    simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨_, rfl⟩

end Refine.Aggregate.Table

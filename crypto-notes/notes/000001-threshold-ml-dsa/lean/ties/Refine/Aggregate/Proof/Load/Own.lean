import Refine.Aggregate.Proof.Regroup.Base
import Refine.Aggregate.Proof.Table.MathParts
open Aggregate.Iop.Fields aggregate_verify.table
namespace Refine.Aggregate.Load.Lanes
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow aggregate_verify Finset

attribute [-step] Array.index_usize_spec Slice.index_usize_spec alloc.vec.Vec.index_usize_spec
attribute [local step] word_spec slice_spec vec_spec
attribute [local irreducible] mSum rSum cw runW

open Refine.Aggregate.Packed Refine.Aggregate.Terms Aggregate.Iop Aggregate.Iop.CompileOuter

instance : Inhabited (terms.Template 4#usize) := ⟨⟨0#u32, alloc.vec.Vec.new _⟩⟩

noncomputable def rs (tps : List (terms.Template 4#usize)) (x : terms.Term 4#usize) : ℕ × Template V × Run × V :=
  (x.ty.val, (tps[x.tpl.val]?.map fun p =>
      ⟨p.rb.val, p.entries.val.map fun x => (x.1.val, x.2.1.val, x.2.2.1.val, toE4 x.2.2.2)⟩).getD ⟨0, []⟩,
    ⟨x.run.r0.val, x.run.sr.val, x.run.c0.val, x.run.sc.val, x.run.len.val⟩, toE4 x.coef)
theorem res_abs (t : terms.Terms 4#usize) : (absTerms t).res = t.terms.val.map (rs t.templates.val) := by
  simp [TermList.res, absTerms, TermList.tplOf, rs]
abbrev Ts := terms.Terms 4#usize
abbrev Tm := terms.Term 4#usize
abbrev Tp := terms.Template 4#usize
theorem rs_push {tps : List Tp} {l : List Tm} (p : List Tp)
    (h : ∀ x ∈ l, x.tpl.val < tps.length) : l.map (rs (tps ++ p)) = l.map (rs tps) :=
  List.map_congr_left fun x hx => by simp only [rs, List.getElem?_append_left (h x hx)]
theorem option_clone : (core.option.Option.Insts.CoreCloneClone core.clone.CloneU32).clone none = ok none := rfl
def Placed (old new : List (terms.Template 4#usize)) (place : List (Option U32)) (i : ℕ) : Prop :=
  ∀ j < i, ∀ k, place[j]? = some (some k) → k.val < new.length ∧ new[k.val]? = old[j]?

theorem of_type_zero_spec (t : terms.Terms 4#usize) (h : t.terms.val.length ≤ 2 ^ 22) :
    own.of_type_zero t ⦃ r => ∀ L, r = .Ok L → L.mu_max = t.mu_max ∧ L.m_max = t.m_max ∧ L.lty = t.lty ∧
      L.types = t.types ∧ (∀ x ∈ L.terms.val, x.ty.val = 0) ∧
      (absTerms L).res = (absTerms t).res.filter fun x => x.1 = 0 ⦄ := by
  unfold own.of_type_zero own.of_type_zero_loop
  have := usize_max
  step with alloc.vec.from_elem_spec _ _ _ option_clone as ⟨place, e1, _⟩
  refine range_loop _ (fun i x => x.1.val.length = t.templates.val.length ∧ x.2.1.val.length ≤ i ∧ x.2.2.val.length ≤ i ∧
    Placed t.templates.val x.2.1.val x.1.val x.1.val.length ∧
    (∀ y ∈ x.2.2.val, y.ty.val = 0 ∧ y.tpl.val < x.2.1.val.length) ∧ x.2.2.val.map (rs x.2.1.val) =
      ((t.terms.val.take i).map (rs t.templates.val)).filter fun x => x.1 = 0) _ _ _ _ ?_ ?_ ?_
  · refine ⟨by simp [e1], by simp, by simp, fun j _ k hk => ?_, by simp, by simp⟩
    simp [e1, List.getElem?_replicate] at hk
  · rintro it it' ⟨pl, tp, ts⟩ i e - hi ⟨q1, q2, q3, q4, q5, q6⟩
    dsimp only at q1 q2 q3 q4 q5 q6
    have hi' : i.val < t.terms.val.length := by simpa using hi
    simp only [own.of_type_zero_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have tk : t.terms.val.take (i.val + 1) = t.terms.val.take i.val ++ [x] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi', ex, getElem!_pos t.terms.val _ hi']; rfl
    split
    · have h0 : x.ty.val = 0 := by scalar_tac
      step as ⟨old, eo⟩
      have eo : old.val = x.tpl.val := by rw [eo, cast_usize]; scalar_tac
      split
      · exact done_spec (by simp)
      have ho : old.val < pl.val.length := by scalar_tac
      step as ⟨o1, e2⟩
      have e2 : pl.val[old.val]? = some o1 := by rw [e2, getElem!_pos pl.val _ ho, List.getElem?_eq_getElem ho]
      refine spec_bind (Pₘ := fun z => (∃ p, z.1.val = tp.val ++ p ∧ p.length ≤ 1) ∧
        z.2.val < z.1.val.length ∧ z.1.val[z.2.val]? = t.templates.val[old.val]?) ?_ ?_
      · cases o1 with
        | some k => exact (spec_ok _).2 ⟨⟨[], by simp⟩, q4 _ ho k e2⟩
        | none =>
          step as ⟨nx, en⟩
          have en : nx.val = tp.val.length := by rw [en, cast_u32] <;> scalar_tac
          step as ⟨t1, et⟩
          simp only [template_clone, bind_tc_ok]
          step as ⟨tp2, e3⟩
          refine ⟨⟨_, e3, by simp⟩, by simp [e3, en], ?_⟩
          have ho' : old.val < t.templates.val.length := q1 ▸ ho
          rw [e3, en, et, getElem!_pos t.templates.val _ ho', List.getElem?_eq_getElem ho']; simp
      rintro ⟨tp', k⟩ ⟨⟨p, u1, u2⟩, u3, u4⟩
      dsimp only at u1 u2 u3 u4
      step as ⟨_, back, _, eb⟩
      step as ⟨ts2, e4⟩
      simp only [turn_cont, true_and, eb, alloc.vec.Vec.set_val_eq, List.length_set, e4]
      have hl : tp'.val.length = tp.val.length + p.length := by simp [u1]
      refine ⟨q1, by omega, by simp; omega, fun j hj k' hk => ?_, fun y hy => ?_, ?_⟩
      · by_cases c : old.val = j
        · subst c
          rw [List.getElem?_set_self ho] at hk
          obtain rfl : k = k' := by simpa using hk
          exact ⟨u3, u4⟩
        · rw [List.getElem?_set_ne c] at hk
          obtain ⟨a, b⟩ := q4 j hj k' hk
          exact ⟨by omega, by rw [u1, List.getElem?_append_left a, b]⟩
      · rcases List.mem_append.1 hy with hy | hy
        · exact ⟨(q5 y hy).1, by have := (q5 y hy).2; omega⟩
        · rw [List.mem_singleton.1 hy]; exact ⟨rfl, u3⟩
      · rw [tk, List.map_append, List.map_append, List.filter_append, ← q6, u1, rs_push p fun y hy => (q5 y hy).2, ← u1]
        simp [rs, h0, u4, eo]
    · have h0 : x.ty.val ≠ 0 := by scalar_tac
      refine (spec_ok _).2 ⟨rfl, q1, by dsimp only; omega, by dsimp only; omega, q4, q5, ?_⟩
      rw [tk, List.map_append, List.filter_append, ← q6]
      simp [rs, h0]
  · rintro it ⟨pl, tp, ts⟩ e ⟨q1, q2, q3, q4, q5, q6⟩
    simp only [own.of_type_zero_loop.body, e, bind_tc_ok]
    step with vec_clone_spec terms.TypeDims.Insts.CoreCloneClone t.types (fun _ => rfl) as ⟨v, ev⟩
    rintro L ⟨rfl⟩
    exact ⟨rfl, rfl, rfl, ev, fun x hx => (q5 x hx).1, by simpa [res_abs] using q6⟩

theorem side_by_side_spec (hF : FormSpec) (S : Sys K E2 E4) (t : terms.Terms 4#usize) (h : Good t)
    (hU : t.mu_max.val = S.MU) (hM : t.m_max.val = S.M) (hl : t.lty.val = S.lty) (hv : ∀ P, value t P = S.tab P) :
    own.Own.side_by_side t ⦃ r => ∀ o, r = .Ok o → OwnOk S o ⦄ := by
  have hF' : ∀ t : terms.Terms 4#usize, terms.Terms.check_form t ⦃ r => r = .Ok () → Good t ⦄ := hF
  unfold own.Own.side_by_side own.Own.made
  step with of_type_zero_spec t h.terms as ⟨r, hr⟩
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok L =>
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hr L rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, if_true]
    step with hF' as ⟨r1, G⟩
    cases r1 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok u =>
      have G := G rfl
      have val : ∀ P, TypeZero S P → value L P = S.tab P := fun P hP => by
        rw [← hv]
        exact Terms.own_value h.stacked (by simp [absTerms, l1]) (by simp [absTerms, l2]) (by simp [absTerms, l3]) l6
          (by simpa [absTerms, hU, hM, hl, TypeZero] using hP)
      have fm : Formed L S.MU S.M S.lty := ⟨G.stacked.1, l1 ▸ hU, l2 ▸ hM, l3 ▸ hl⟩
      simp only [bind_tc_ok]
      step as ⟨b, b1, b2⟩
      have mid : (if b > 0#u32 then regroup.regrouped L b else ok none) ⦃ o => ∀ R, o = some R →
          Good R ∧ Regroups b.val (absTerms L) (absTerms R) ⦄ := by
        split
        · obtain ⟨c1, c2, c3⟩ := b2 (by scalar_tac)
          exact regrouped_spec hF L b G l5 c1 b1 (by omega) (by omega)
        · simp
      step with mid as ⟨o, ho⟩
      cases o with
      | none => simpa [own.Own.planning, OwnOk] using ⟨fm, val⟩
      | some R =>
        obtain ⟨GR, rg⟩ := ho R rfl
        obtain ⟨-, f1, f2, f3⟩ := id fm
        have s := rg.stack
        simp only [absTerms, f1, f2] at s
        simp only [own.Own.planning, bind_tc_ok, spec_ok]
        rintro o ⟨rfl⟩
        refine ⟨fm, f1 ▸ rg.mu, f2 ▸ rg.m, ⟨GR.stacked.1, s⟩, fun P hP => ?_⟩
        rw [← val P hP, ← f1, ← f2]
        exact regroups_lanePt rg P (by simpa [absTerms, f1, f2, f3, TypeZero] using hP)

end Refine.Aggregate.Load.Lanes

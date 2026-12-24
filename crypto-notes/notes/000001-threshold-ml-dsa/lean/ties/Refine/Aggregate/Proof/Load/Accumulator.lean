import Refine.Aggregate.Proof.Load.Own
import Rust.AggregateVerify.Funs.TableAccumulator
open Aggregate.Iop.Fields aggregate_verify.table aggregate_verify.table.accumulator
namespace Refine.Aggregate.Load.Lanes
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow aggregate_verify Finset

attribute [-step] Array.index_usize_spec Slice.index_usize_spec alloc.vec.Vec.index_usize_spec
attribute [local step] word_spec slice_spec vec_spec
attribute [local irreducible] mSum rSum cw runW

open Refine.Aggregate.Terms Aggregate.Iop Aggregate.Iop.CompileOuter

theorem first_spec : FIRST ⦃ x => x.val = 8 ⦄ := by
  unfold FIRST
  step as ⟨x, hx⟩
  · simp [TYPE_BITS]
  simpa [TYPE_BITS, U32.size, U32.numBits] using hx
attribute [local step] first_spec

theorem min_spec (a b : U32) : core.cmp.Ord.min.trait_default core.cmp.OrdU32 a b ⦃ _ => True ⦄ := by
  simp only [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body, liftFun2,
    bind_tc_ok]
  split <;> simp
attribute [local step] min_spec

theorem cut_types_spec (t : terms.Terms 4#usize) (cols : U32) : cut_types t cols ⦃ _ => True ⦄ := by
  unfold cut_types cut_types_loop
  step as ⟨f, hf⟩
  step as ⟨a, ha⟩
  refine range_loop _ (fun i o => o.val.length ≤ i) _ _ _ _ (by simp) ?_ ?_
  · intro it it' o i e _ hi q
    simp only [cut_types_loop.body, e, bind_tc_ok, TABLES]
    step as ⟨d, _⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have : i2.val = 8 := by rw [h2, cast_usize] <;> omega
    step*
    all_goals first | exact trivial | exact ⟨rfl, by simp [*]⟩
  · intro it o e _
    simp only [cut_types_loop.body, e, bind_tc_ok]
    exact done_spec trivial

theorem key (a n : ℕ) : a >>> n = 0 ↔ a < 2 ^ n := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]

theorem weighs_spec (t : Ts) (cols : Usize) (x : Tm) (h : Good t) (hx : x ∈ t.terms.val)
    (h6 : 6 ≤ cols.val) (h7 : cols.val ≤ 29) :
    accumulator.weighs t cols x ⦃ b => b = Terms.weighs cols.val (rs t.templates.val x) ⦄ := by
  obtain ⟨d, hd, p, hp, e⟩ := h.typed x hx
  have h56 := (h.stacked.1.2.2.2.2.2.1 _ (List.mem_map_of_mem (List.mem_of_getElem? hp))).1
  dsimp only at h56
  obtain ⟨hl, hd⟩ := List.getElem?_eq_some_iff.1 hd
  have c : (UScalar.cast .Usize x.ty).val = x.ty.val := cast_usize _ (by scalar_tac)
  have c2 : (UScalar.cast .U32 ROWS).val = 18 := by rw [cast_u32] <;> simp [ROWS]
  unfold accumulator.weighs
  simp only [lift, bind_tc_ok]
  rw [if_pos (by scalar_tac)]
  step with alloc.vec.Vec.index_usize_spec as ⟨td, et⟩
  obtain rfl : td = d := by simp [et, c, hd]
  have w : Terms.weighs cols.val (rs t.templates.val x) =
      (decide (8 ≤ x.ty.val) && decide (x.run.r0.val < 2 ^ (18 - td.rb.val)) && decide (x.run.c0.val < 2 ^ (cols.val - 6))) := by
    simp [Terms.weighs, rs, Option.mem_def.1 hp, e]
  rw [w]
  clear w h hx hp c hd et
  step as ⟨f, hf⟩
  split
  · have : td.rb.val ≤ (UScalar.cast .U32 ROWS).val := by omega
    step as ⟨i4, e4⟩
    step as ⟨i5, e5, _⟩
    rw [e4, c2] at e5
    split
    · step as ⟨i6, e6⟩
      step as ⟨i7, e7, _⟩
      have a1 : 8 ≤ x.ty.val := by scalar_tac
      have a2 := (key _ _).1 (e5 ▸ show i5.val = 0 by scalar_tac)
      simp only [a1, a2, decide_true, Bool.true_and, decide_eq_decide, ← key, ← e6, ← e7]
      constructor <;> intro <;> scalar_tac
    · have a2 := mt (key _ _).2 (e5 ▸ show ¬ i5.val = 0 by scalar_tac)
      simp [a2]
  · have : ¬ 8 ≤ x.ty.val := by scalar_tac
    simp only [this, decide_false, Bool.false_and, spec_ok]

theorem used_spec (t : terms.Terms 4#usize) (cols : Usize) (h : Good t) (h6 : 6 ≤ cols.val) (h7 : cols.val ≤ 29) :
    used t cols ⦃ r => ∀ v, r = .Ok v → v.val.length = t.templates.val.length ⦄ := by
  unfold used used_loop
  step with alloc.vec.from_elem_spec _ _ _ option_clone as ⟨place, e1, _⟩
  refine range_loop _ (fun _ v => v.val.length = t.templates.val.length) _ _ _ _ (by simp [e1]) ?_ ?_
  · intro it it' v i e _ hi q
    simp only [used_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    step with weighs_spec t cols x h (ex ▸ mem_get (by simpa using hi)) h6 h7 as ⟨b, _⟩
    step*
    all_goals first | (simp; done) | exact ⟨rfl, by simp [*]⟩
  · intro it v e q
    simp only [used_loop.body, e, bind_tc_ok]
    exact done_spec (by simpa using q)

theorem placed_spec (t : terms.Terms 4#usize) (place : Slice (Option U32)) (h : t.templates.val.length ≤ 2 ^ 22)
    (hl : place.val.length = t.templates.val.length) :
    placed t place ⦃ o p => Placed t.templates.val o.val p.val p.val.length ⦄ := by
  unfold placed placed_loop
  have := usize_max
  refine range_loop _ (fun i x => x.1.val.length = t.templates.val.length ∧ x.2.val.length ≤ i ∧
    Placed t.templates.val x.2.val x.1.val i) _ _ _ _ ⟨hl, by simp, by simp [Placed]⟩ ?_ ?_
  · rintro it it' ⟨pl, o⟩ j e - hj ⟨q1, q2, q3⟩
    dsimp only at q1 q2 q3
    have hj' : j.val < t.templates.val.length := by simpa using hj
    simp only [placed_loop.body, e, bind_tc_ok, template_clone]
    step as ⟨o1, e1⟩
    split
    · step as ⟨n, en⟩
      have en : n.val = o.val.length := by rw [en, cast_u32] <;> scalar_tac
      step as ⟨s, es⟩
      step as ⟨p, ep⟩
      step as ⟨o2, e2⟩
      simp only [turn_cont, true_and, es, Slice.set_val_eq, List.length_set, e2]
      refine ⟨q1, by simp; omega, fun i hi k hk => ?_⟩
      by_cases c : j.val = i
      · subst c
        rw [List.getElem?_set_self (by omega)] at hk
        obtain rfl : n = k := by simpa using hk
        rw [en, ep, getElem!_pos t.templates.val _ hj', List.getElem?_eq_getElem hj']; simp
      · rw [List.getElem?_set_ne c] at hk
        obtain ⟨a, b⟩ := q3 i (by omega) k hk
        exact ⟨by simp; omega, by rw [List.getElem?_append_left a, b]⟩
    · refine (spec_ok _).2 ⟨rfl, q1, by dsimp only; omega, fun i hi k hk => ?_⟩
      by_cases c : j.val = i
      · subst c
        simp_all
      · exact q3 i (by omega) k hk
  · rintro it ⟨pl, o⟩ e ⟨q1, _, q3⟩
    simp only [placed_loop.body, e, bind_tc_ok]
    refine done_spec ?_
    dsimp only at q1
    simpa [q1] using q3

theorem kept_spec (t : terms.Terms 4#usize) (cols : Usize) (place : Slice (Option U32)) (new) (h : Good t)
    (h6 : 6 ≤ cols.val) (h7 : cols.val ≤ 29) (hp : Placed t.templates.val new place.val place.val.length) :
    kept t cols place ⦃ r => ∀ v, r = .Ok v → v.val.map (rs new) =
      ((absTerms t).res.filter (Terms.weighs cols.val)).map fun x => (x.1 - 8, x.2) ⦄ := by
  unfold kept kept_loop
  refine range_loop _ (fun i o => o.val.length ≤ i ∧ o.val.map (rs new) =
    (((t.terms.val.take i).map (rs t.templates.val)).filter (Terms.weighs cols.val)).map fun x => (x.1 - 8, x.2)) _ _ _ _
    (by simp) ?_ ?_
  · rintro it it' o i e - hi ⟨q1, q2⟩
    have hi' : i.val < t.terms.val.length := by simpa using hi
    simp only [kept_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have tk : t.terms.val.take (i.val + 1) = t.terms.val.take i.val ++ [x] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi', ex, getElem!_pos t.terms.val _ hi']; rfl
    step with weighs_spec t cols x h (ex ▸ mem_get hi') h6 h7 as ⟨b, hb⟩
    have c : (UScalar.cast .Usize x.tpl).val = x.tpl.val := cast_usize _ (by scalar_tac)
    split
    · have hw : Terms.weighs cols.val (rs t.templates.val x) = true := by rw [← hb]; assumption
      have h8 : 8 ≤ x.ty.val := by simp [Terms.weighs, rs] at hw; exact of_decide_eq_true hw.1
      simp only [lift, bind_tc_ok]
      have mid : (if UScalar.cast .Usize x.tpl < place.len then place.index_usize (UScalar.cast .Usize x.tpl) else ok none)
          ⦃ f => ∀ k, f = some k → new[k.val]? = t.templates.val[x.tpl.val]? ⦄ := by
        split
        · have a : x.tpl.val < place.val.length := by scalar_tac
          step with Slice.index_usize_spec as ⟨f, hf⟩
          rename_i k hk
          exact (hp _ a k (by simp [← hk, hf, c])).2
        · simp
      step with mid as ⟨f, hf⟩
      cases f with
      | none => exact done_spec (by simp)
      | some k =>
        have := hf k rfl
        step*
        simp only [turn_cont, true_and, out1_post]
        refine ⟨by simp; omega, ?_⟩
        rw [tk, List.map_append, List.map_append, List.filter_append, List.map_append, ← q2]
        simp only [List.map_cons, List.map_nil, List.filter_cons, hw, if_true, List.filter_nil]
        simp [rs, *]
    · refine (spec_ok _).2 ⟨rfl, by dsimp only; omega, ?_⟩
      have hw : Terms.weighs cols.val (rs t.templates.val x) = false := by rw [← hb]; simpa using ‹¬ b = true›
      rw [tk, List.map_append, List.filter_append, List.map_append, ← q2]
      simp [hw]
  · rintro it o e ⟨_, q⟩
    simp only [kept_loop.body, e, bind_tc_ok]
    refine done_spec ?_
    rintro v ⟨rfl⟩
    simpa [res_abs] using q

theorem at_spec (hF : FormSpec) (S : Sys K E2 E4) (t : terms.Terms 4#usize) (st : layout.Stack)
    (cols : Usize) (h : Good t) (hU : t.mu_max.val = S.MU) (hM : t.m_max.val = S.M) (hl : t.lty.val = S.lty)
    (hv : ∀ P, value t P = S.tab P) (hs : StackOk S st) (h6 : 6 ≤ cols.val) :
    Accumulator.«at» t st cols ⦃ r => ∀ a, r = .Ok a → AccumulatorOk S cols.val a ⦄ := by
  obtain ⟨s1, s2, s3⟩ := id hs
  have h29 : S.MU ≤ 29 := hU ▸ h.stacked.1.2.1
  have no : ∀ e : base.Error, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Accumulator (core.convert.FromSame base.Error) (.Err e) ⦃ r => ∀ a, r = .Ok a → AccumulatorOk S cols.val a ⦄ := by
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  have hF' : ∀ t : terms.Terms 4#usize, terms.Terms.check_form t ⦃ r => r = .Ok () → Good t ⦄ := hF
  unfold Accumulator.«at»
  step with hF' as ⟨r, _⟩
  rcases r with u | e
  swap; · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]; exact no e
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift]
  split; · simp
  split; · simp
  step as ⟨i, hi⟩
  · simp [TYPE_BITS]; scalar_tac
  split; · simp
  have a1 : cols.val ≤ S.MU := by scalar_tac
  have a2 : 18 ≤ S.M := by have : ROWS.val = 18 := by simp [ROWS]
                           scalar_tac
  have a3 : S.lty = 4 := by simp [TYPE_BITS] at hi; scalar_tac
  step with cut_types_spec as ⟨r1⟩
  rcases r1 with ty | e
  swap; · simp only [bind_tc_ok]; exact no e
  simp only [bind_tc_ok]
  step with used_spec t cols h h6 (by omega) as ⟨r2, h2⟩
  rcases r2 with pl | e
  swap; · simp only [bind_tc_ok]; exact no e
  simp only [bind_tc_ok, alloc.vec.Vec.deref_mut]
  step with placed_spec t pl.slice h.tpls (h2 pl rfl) as ⟨tp, s, h3⟩
  step with kept_spec t cols (alloc.vec.Vec.deref ⟨s⟩) tp.val h h6 (by omega) (by rw [deref_val]; exact h3) as ⟨r3, h4⟩
  rcases r3 with ts | e
  swap; · simp only [bind_tc_ok]; exact no e
  simp only [bind_tc_ok]
  step with hF' as ⟨r4, G⟩
  rcases r4 with u | e
  swap; · simp only [bind_tc_ok]; exact no e
  simp only [bind_tc_ok]
  refine (spec_ok _).2 ?_
  rintro a ⟨rfl⟩
  have G := G rfl
  have c1 : (UScalar.cast .U32 cols).val = cols.val := cast_u32 _ (by omega)
  have c2 : (UScalar.cast .U32 ROWS).val = 18 := by rw [cast_u32] <;> simp [ROWS]
  have c3 : (UScalar.cast .U32 TYPE_BITS).val = 3 := by rw [cast_u32] <;> simp [TYPE_BITS]
  refine ⟨hs, rfl, a1, a2, a3, ⟨G.stacked.1, c1, c2, c3⟩, fun P hP => ?_⟩
  rw [← hv]
  revert P
  rw [← hU, ← hM]
  intro P hP
  refine accumulator_value h.stacked (hl.trans a3) (a1.trans hU.ge) (a2.trans hM.ge) G.stacked.1 c1 c2 c3 ?_ hP
  rw [res_abs]; exact h4 ts rfl

end Refine.Aggregate.Load.Lanes

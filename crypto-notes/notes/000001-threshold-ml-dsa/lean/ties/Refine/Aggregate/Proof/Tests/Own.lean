import Refine.Aggregate.Proof.Table.Own
import Refine.Aggregate.Proof.Tests.Point
import Rust.AggregateVerify.Funs.FormsTwoLayer
open Aggregate.Iop.Fields Aggregate.Reader Refine.Aggregate.Field aggregate_verify.forms.two_layer aggregate_verify.table aggregate_verify.table.own

namespace Refine.Aggregate.Load.Tie
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_verify Refine.Aggregate.Messages ControlFlow

theorem drawn_point_spec (w : Slice U64) (free n : Usize) (hw : 2 * free.val ≤ w.length) (hn : n.val ≤ 2 ^ 16) :
    own.drawn_point w free n ⦃ v => ∀ i, free.val ≤ i → pt2 v.val i = 0 ⦄ := by
  unfold own.drawn_point own.drawn_point_loop
  refine Messages.range_loop _ n (fun k v => v.val.length = k ∧ ∀ i, free.val ≤ i → pt2 v.val i = 0) _ ?_ ?_ _ _
    ⟨by simp, by simp [pt2, pt]⟩
  · rintro i it it' v hi ⟨hv, hz⟩ e
    unfold own.drawn_point_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (Pₘ := fun x => free.val ≤ i.val → toE2 x = 0) ?_ fun x hx => ?_
    · split
      · step*
      · refine (spec_ok _).2 fun _ => ?_
        simp [toE2, of2, word]
    · step as ⟨y, hy⟩
      refine .inl ⟨y, rfl, by simp [hy, hv], fun j hj => ?_⟩
      have := hz j hj
      simp only [pt2, pt, hy, List.map_append, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD] at this ⊢
      rcases Nat.lt_trichotomy j i.val with c | c | c
      · rw [List.getElem?_append_left (by simpa [hv] using c)]; exact this
      · rw [List.getElem?_append_right (by simp [hv, c])]; simp [hv, c, hx (c ▸ hj)]
      · rw [List.getElem?_eq_none (by simp [hv]; omega)]; rfl
  · rintro it it' v k hk ⟨h1, h2⟩ e
    unfold own.drawn_point_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2⟩

end Refine.Aggregate.Load.Tie

namespace Refine.Aggregate.Load
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_verify Refine.Aggregate.Load.Tie Aggregate.Iop
open Aggregate.Iop.Fields (K E2 E4)

theorem own_test_spec (S : Sys K E2 E4) (o : own.Own) (key : Slice U64) (whole : terms.Terms 4#usize)
    (h : OwnOk S o) (h0 : S.p₀ = p0L) (h1 : S.p₁ = p1L) (hw : Formed whole S.MU S.M S.lty)
    (hk : key.length ≤ 2 ^ 16) : Own.test o key whole ⦃ _ => True ⦄ := by
  unfold Own.test own.Own.planned
  obtain ⟨⟨-, f1, -, f2, f3, -⟩, e1, e2, e3⟩ := id hw
  replace f1 : whole.mu_max.val ≤ 29 := f1
  replace f2 : whole.m_max.val ≤ 30 := f2
  replace f3 : whole.lty.val ≤ 16 := f3
  simp only [deref_eq]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have hb' : b.val = a.val := by simp [hb]
  step as ⟨free, hf⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  refine spec_bind (drawn_words_spec key _ d hk (by unfold own.TAG; simp)) fun w hw' => ?_
  step as ⟨l, hl⟩
  have hl' : l.val = whole.lty.val := by simp [hl]
  step as ⟨n, hn⟩
  refine spec_bind (drawn_point_spec _ free n (by show _ ≤ w.val.length; omega) (by omega)) fun p hp => ?_
  step as ⟨i, hi⟩
  step as ⟨x, hx⟩
  step as ⟨j, hj⟩
  step as ⟨j', hj'⟩
  step as ⟨y, hy⟩
  refine spec_bind (Lam_new_spec _) fun lam hlam => ?_
  refine spec_bind (Table.own_lifted_spec _) fun v _ => ?_
  refine spec_bind (Table.eval_spec whole _ hw.1) fun r _ => ?_
  rcases r with u | e <;> simp only [core.result.Result.ok, br_some, br_none, res_none, bind_tc_ok, spec_ok]
  refine spec_bind (Lam_of_spec _ _) fun want _ => ?_
  refine spec_bind (Table.own_listed_spec S o _ lam _ h h0 h1 hlam fun k _ => hp _ (by omega)) fun r _ => ?_
  rcases r with u | e <;> simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok]
  refine spec_bind (S2_ne_default_spec _ _) fun z _ => ?_
  split <;> simp

theorem above_spec (kinds : Slice outer.params.Params) (ln : U8)
    (h : ∀ k ∈ kinds.val, k.lay.mu.val ≤ 30 ∧ k.lay.sl.val ≤ 30 ∧ k.lay.cut.val ≤ 2 ^ k.lay.mu.val) :
    forms.two_layer.above kinds ln ⦃ _ => True ⦄ := by
  unfold forms.two_layer.above above_loop
  refine Messages.range_scan _ kinds.len (fun _ => True) _ ?_ ?_ _ trivial
  · intro i it it' hi _ e
    unfold above_loop.body
    rw [e]; simp only [bind_tc_ok]
    have : i.val < kinds.length := by scalar_tac
    step as ⟨k, hk⟩
    obtain ⟨a, b, c⟩ := h k (by rw [hk]; exact List.getElem_mem _)
    refine spec_bind (Pₘ := fun _ => True) ?_ fun t _ => ?_
    · unfold base.Layout.top
      step as ⟨x, hx⟩
      have : 2 ^ k.lay.mu.val ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) a
      have : x.val = 2 ^ k.lay.mu.val := by
        rw [hx, Nat.shiftLeft_eq]; simp only [U64.size_eq]
        exact (congrArg (· % _) (Nat.one_mul _)).trans (Nat.mod_eq_of_lt (by omega))
      step*
    · step as ⟨x, hx⟩
      simp only [lift, bind_tc_ok]
      step as ⟨m, hm⟩
      have : m.val ≤ 32 := by simp [hm]
      step as ⟨z, hz⟩
      split <;> simp
  · intro it it' k _ _ e
    unfold above_loop.body
    rw [e]; simp

end Refine.Aggregate.Load

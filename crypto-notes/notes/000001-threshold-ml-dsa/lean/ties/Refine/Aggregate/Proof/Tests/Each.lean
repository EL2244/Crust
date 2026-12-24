import Refine.Aggregate.Proof.Check.Address
import Refine.Aggregate.Proof.Tests.Msgs
import Refine.Aggregate.Proof.Tests.Own
open Aggregate.Iop.Fields aggregate_verify.forms.two_layer aggregate_verify.header aggregate_verify.layout aggregate_verify.pins.fields aggregate_verify.table.accumulator

namespace Refine.Aggregate.Load.Tie
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_verify Refine.Aggregate.Messages ControlFlow

def Small (st : Stack) : Prop := st.mu_max.val ≤ 2 ^ 10 ∧ st.m_max.val ≤ 2 ^ 10 ∧ st.lty.val ≤ 2 ^ 10

theorem coordinates_ok (st : Stack) (h : Small st) : coordinates st ⦃ n => n.val ≤ 2 ^ 12 ⦄ := by
  unfold coordinates
  obtain ⟨a, b, c⟩ := h
  step*

theorem constant_ok (st : Stack) (cols k : Usize) (h : Small st) :
    constant st cols k ⦃ _ => True ⦄ := by
  unfold constant TYPE_BITS ROWS
  obtain ⟨a, b, c⟩ := h
  step*

theorem put_ok (a : Accumulator) (p : Slice (field.E 4#usize)) (h : Small a.stack) (hp : p.length ≤ 2 ^ 12) :
    Accumulator.put a p ⦃ v => v.val.length ≤ 2 ^ 12 ⦄ := by
  unfold Accumulator.put Accumulator.put_loop
  refine range_loop _ p.len (fun k v => v.val.length = k ∧ k ≤ 2 ^ 12) _ ?_ ?_ _ _ ⟨by simp, by simp⟩
  · rintro i it it' v hi ⟨hv, -⟩ e
    unfold Accumulator.put_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    have : i.val < p.length := by scalar_tac
    refine spec_bind (constant_ok _ _ _ h) fun o _ => ?_
    cases o
    · step as ⟨x, hx⟩
      step as ⟨w, hw⟩
      exact .inl ⟨w, rfl, by simp [hw, hv], by omega⟩
    · step as ⟨w, hw⟩
      exact .inl ⟨w, rfl, by simp [hw, hv], by omega⟩
  · rintro it it' v k _ ⟨h1, h2⟩ e
    unfold Accumulator.put_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by omega⟩

theorem free_ok (a : Accumulator) (p : Slice (field.E 4#usize)) (h : Small a.stack) :
    Accumulator.free a p ⦃ _ => True ⦄ := by
  unfold Accumulator.free Accumulator.free_loop
  refine spec_bind (coordinates_ok _ h) fun n _ => ?_
  step as ⟨m, hm⟩
  have hm' : m.val ≤ p.length := by simp [hm]
  refine range_loop _ m (fun k v => v.val.length ≤ k) _ ?_ ?_ _ _ (by simp)
  · rintro i it it' v hi hv e
    unfold Accumulator.free_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (constant_ok _ _ _ h) fun o _ => ?_
    split
    · step as ⟨x, hx⟩
      step as ⟨w, hw⟩
      exact .inl ⟨w, rfl, by simp [hw, hv]⟩
    · exact (spec_ok _).2 (.inl ⟨_, rfl, by omega⟩)
  · intro it it' v k _ _ e
    unfold Accumulator.free_loop.body
    dsimp only; rw [e]; simp

theorem from_byte_ok (b : U8) : ∃ o, Version.from_byte b = ok o := by
  unfold Version.from_byte
  split <;> simp

theorem spare_ok (s : Version) : Version.spare s ⦃ v => v.val ≤ 64 ⦄ := by
  cases s <;> simp [Version.spare, RING_SPARE, Address.module_spare]

theorem value_ok (a : Accumulator) (p : Slice (field.E 4#usize)) (h : Small a.stack)
    (ht : (absTerms a.terms).Formed) : Accumulator.value a p ⦃ _ => True ⦄ := by
  unfold Accumulator.value Accumulator.planned
  refine spec_bind (coordinates_ok _ h) fun n _ => ?_
  split
  · simp
  refine spec_bind (free_ok a p h) fun v _ => ?_
  simp only [bind_tc_ok]
  exact spec_mono (Table.eval_spec _ _ ht) fun _ _ => trivial

end Refine.Aggregate.Load.Tie

namespace Refine.Aggregate.Load
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_verify Refine.Aggregate.Load.Tie Aggregate.Iop
open Aggregate.Iop.Fields (K E2 E4)

theorem accumulator_test_spec (a : Accumulator) (whole : table.terms.Terms 4#usize) (key : Slice U64) (h : Tie.Small a.stack)
    (ht : (absTerms a.terms).Formed) (hw : (absTerms whole).Formed) (hk : key.length ≤ 2 ^ 16) :
    Accumulator.test a whole key ⦃ _ => True ⦄ := by
  unfold Accumulator.test
  simp only [deref_eq, lift, bind_tc_ok]
  refine spec_bind (coordinates_ok _ h) fun n hn => ?_
  refine spec_bind (table_point_spec key n _ hk (by unfold TIE_TAG; simp) (by omega)) fun q hq => ?_
  refine spec_bind (put_ok a _ h (by show q.val.length ≤ _; omega)) fun p hp => ?_
  refine spec_bind (Table.eval_spec whole _ hw) fun r _ => ?_
  rcases r with u | e <;> simp only [core.result.Result.ok, br_some, br_none, res_none, bind_tc_ok, spec_ok]
  refine spec_bind (free_ok a _ h) fun v _ => ?_
  refine spec_bind (Table.eval_spec _ _ ht) fun r _ => ?_
  rcases r with x | e <;>
    simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok, Bool.false_eq_true, if_false]
  refine spec_bind (Field.E_ne_default_spec _ _) fun b _ => ?_
  split
  · simp
  refine spec_bind (value_ok a _ h ht) fun r _ => ?_
  rcases r with y | e <;> simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok]
  exact spec_bind (eq_ok _ _) fun _ _ => then_some_ok _

theorem each_test_spec (S : Sys K E2 E4) (cols : ℕ) (p : pins.SystemPin) (sys : systems.system.System 4#usize)
    (h8 : 8 ≤ p.pin.ln.val) (p0 : S.p₀ = p0L) (p1 : S.p₁ = p1L)
    (hw : Formed sys.terms S.MU S.M S.lty)
    (hf : ∀ k ∈ sys.params.val, k.lay.mu.val ≤ 30 ∧ k.lay.sl.val ≤ 30 ∧ k.lay.cut.val ≤ 2 ^ k.lay.mu.val)
    (ho : ∀ o ∈ sys.own, OwnOk S o.val) (ha : ∀ a ∈ sys.accumulator, AccumulatorOk S cols a.val) :
    test p sys ⦃ _ => True ⦄ := by
  have hk : p.pin.key.to_slice.length ≤ 2 ^ 16 := by simp
  unfold test
  simp only [Pin.key, Pin.ln, Pin.version, deref_eq, bind_tc_ok, core.option.Option.as_ref,
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
  refine spec_bind (above_spec _ _ hf) fun b _ => ?_
  have (w : base.Check) : base.check b w ⦃ _ => True ⦄ := by
    cases b <;> simp [base.check]
  refine spec_bind (this _) fun r _ => ?_
  rcases r with u | e <;> simp only [core.result.Result.ok, br_some, br_none, res_none, bind_tc_ok, spec_ok]
  rcases eo : sys.own with _ | o <;> simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok]
  refine spec_bind (own_test_spec S _ _ _ (ho o eo) p0 p1 hw hk) fun r _ => ?_
  rcases r with _ | u <;> simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok]
  rcases ea : sys.accumulator with _ | a <;> simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok]
  obtain ⟨⟨s1, s2, s3⟩, -, -, -, -, ⟨tf, -⟩, -⟩ := ha a ea
  obtain ⟨⟨-, f1, -, f2, f3, -⟩, e1, e2, e3⟩ := id hw
  replace f1 : sys.terms.mu_max.val ≤ 29 := f1
  replace f2 : sys.terms.m_max.val ≤ 30 := f2
  replace f3 : sys.terms.lty.val ≤ 16 := f3
  refine spec_bind (accumulator_test_spec _ _ _ ⟨by omega, by omega, by omega⟩ tf hw.1 hk) fun r _ => ?_
  rcases r with _ | u <;> simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok]
  obtain ⟨o, eo⟩ := from_byte_ok p.pin.version
  rw [eo]
  rcases o with _ | s <;> simp only [br_some, br_none, res_none, bind_tc_ok, spec_ok]
  exact spec_bind (spare_ok s) fun i hi => messages_test_spec _ _ _ hi hk h8

end Refine.Aggregate.Load

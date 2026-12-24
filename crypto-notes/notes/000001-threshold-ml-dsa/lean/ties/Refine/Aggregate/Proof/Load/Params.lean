import Refine.Aggregate.Proof.Load.Parts
import Refine.Aggregate.Proof.Load.Pin
import Refine.Aggregate.Proof.Load.Sys
open aggregate_verify.systems aggregate_verify.systems.system.System4 aggregate_verify.table aggregate_verify.table.accumulator

namespace Refine.Aggregate.Load.Sys
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop aggregate_verify Refine.Aggregate.Load Refine.Aggregate.Packed
open Aggregate.Iop.Fields (K E2 E4)

def Parts (S : Sys K E2 E4) (cols : ℕ) (s : system.System 4#usize) : Prop :=
  (∃ o ∈ s.own, OwnOk S o.val) ∧ ∃ a ∈ s.accumulator, AccumulatorOk S cols a.val

theorem own_of_spec (w : Option (system.System 4#usize)) :
    system.System4.own_of w ⦃ r => r = w.bind (·.own) ⦄ := by
  unfold system.System4.own_of
  rcases w with _ | ⟨s⟩
  · simp
  · rcases h : s.own with _ | o
    · simp [h]
    · simp [h, alloc.sync.Arc.Insts.CoreCloneClone.clone]

theorem accumulator_of_spec (w : Option (system.System 4#usize)) :
    accumulator_of w ⦃ r => r = w.bind (·.accumulator) ⦄ := by
  unfold accumulator_of
  rcases w with _ | ⟨s⟩
  · simp
  · rcases h : s.accumulator with _ | a
    · simp [h]
    · simp [h, alloc.sync.Arc.Insts.CoreCloneClone.clone]

theorem params_by_spec (S : Sys K E2 E4) (kw : Slice (alloc.vec.Vec U64)) (v : alloc.vec.Vec U64) (hv : kw.val = [v])
    (t : terms.Terms 4#usize) (w : Option (system.System 4#usize)) (ht : Good t) (hL : Lists S t)
    (hf : FitsAt v.val) (hw : ∀ s ∈ w, ∀ o ∈ s.own, OwnOk S o.val) :
    with_params kw t w true ⦃ r => OkThen r fun s => s.terms = t ∧ StackOk S s.stack ∧ s.accumulator = none ∧
      (∃ k, s.params.val = [k] ∧ absKind k = kindOfWords (v.val.map (·.val))) ∧ ∃ o ∈ s.own, OwnOk S o.val ⦄ := by
  have m30 : t.m_max.val ≤ 30 := by have := ht.stacked.1.2.2.2.1; simpa [absTerms] using this
  unfold with_params
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have e0 : i.val = t.mu_max.val := by rw [hi, castSmall _ (by scalar_tac)]
  have e1 : i1.val = t.m_max.val := by rw [hi1, castSmall _ (by scalar_tac)]
  have e2 : i2.val = t.lty.val := by rw [hi2, castSmall _ (by scalar_tac)]
  have st : StackOk S { mu_max := i, m_max := i1, lty := i2 } := ⟨e0.trans hL.mu, e1.trans hL.m, e2.trans hL.lty⟩
  refine spec_bind (kinds5_spec kw v hv _ (by simpa using e1 ▸ m30) hf) ?_
  rintro (ks | er) hk
  swap
  · simp
  obtain ⟨k, hk1, hk2⟩ := hk ks rfl
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (own_of_spec w) ?_
  rintro o rfl
  rcases ho : w.bind (·.own) with _ | o
  · simp only [if_true]
    refine spec_bind (side_by_side_ok S t ht hL.mu hL.m hL.lty hL.value) ?_
    rintro (ow | er) h
    swap
    · simp
    simp only [branch_ok, bind_tc_ok, alloc.sync.Arc.new]
    exact spec_ok _ |>.2 ((okThen_ok _ _).2 ⟨rfl, st, rfl, ⟨k, hk1, hk2⟩, _, rfl, h ow rfl⟩)
  · refine spec_ok _ |>.2 ((okThen_ok _ _).2 ⟨rfl, st, rfl, ⟨k, hk1, hk2⟩, o, rfl, ?_⟩)
    obtain ⟨s, hs, hs'⟩ := Option.bind_eq_some_iff.1 ho
    exact hw s hs o hs'

theorem columns_spec (ln : U8) : columns ln ⦃ c => c.val = if 10 < ln.val then ln.val + 9 else 19 ⦄ := by
  unfold columns COLS
  split
  · step as ⟨i, hi⟩
    step as ⟨c, hc⟩
    rw [if_pos (by scalar_tac)]
    rw [hc, hi, castSmall _ (by scalar_tac)]
  · simp only [spec_ok]
    rw [if_neg (by scalar_tac)]
    rfl

theorem params_accumulator_spec (S : Sys K E2 E4) (kw : Slice (alloc.vec.Vec U64)) (v : alloc.vec.Vec U64) (hv : kw.val = [v])
    (t : terms.Terms 4#usize) (w : Option (system.System 4#usize)) (ln : U8) (cols : ℕ)
    (hc : cols = if 10 < ln.val then ln.val + 9 else 19) (ht : Good t) (hL : Lists S t)
    (hf : FitsAt v.val) (hw : ∀ s ∈ w, Parts S cols s) :
    with_accumulator kw t w ln ⦃ r => OkThen r fun s => s.terms = t ∧ StackOk S s.stack ∧
      (∃ k, s.params.val = [k] ∧ absKind k = kindOfWords (v.val.map (·.val))) ∧ Parts S cols s ⦄ := by
  unfold with_accumulator
  refine spec_bind (params_by_spec S kw v hv t w ht hL hf fun s hs o ho => ?_) ?_
  · obtain ⟨⟨o', h1, h2⟩, -⟩ := hw s hs
    rw [ho] at h1; cases h1; exact h2
  rintro (s | er) hs
  swap
  · simp
  obtain ⟨s1, s2, s3, s4, s5⟩ := hs s rfl
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (accumulator_of_spec w) ?_
  rintro a rfl
  rcases ha : w.bind (·.accumulator) with _ | a
  · refine spec_bind (columns_spec ln) fun c hc' => ?_
    refine spec_bind (accumulator_at_ok S s.terms s.stack c (s1 ▸ ht) (s1 ▸ hL.mu) (s1 ▸ hL.m) (s1 ▸ hL.lty)
      (s1 ▸ hL.value) s2 (by rw [hc']; split <;> omega)) ?_
    rintro (ap | er) h
    swap
    · simp
    simp only [branch_ok, bind_tc_ok, alloc.sync.Arc.new]
    refine spec_ok _ |>.2 ((okThen_ok _ _).2 ⟨s1, s2, s4, s5, _, rfl, ?_⟩)
    rw [hc, ← hc']
    exact h ap rfl
  · obtain ⟨s', hs', hs''⟩ := Option.bind_eq_some_iff.1 ha
    refine spec_ok _ |>.2 ((okThen_ok _ _).2 ⟨s1, s2, s4, s5, a, rfl, ?_⟩)
    obtain ⟨-, a', h1, h2⟩ := hw s' hs'
    rw [hs''] at h1; cases h1; exact h2

end Refine.Aggregate.Load.Sys

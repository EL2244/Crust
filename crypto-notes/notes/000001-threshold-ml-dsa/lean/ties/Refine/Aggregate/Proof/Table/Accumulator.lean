import Refine.Aggregate.Proof.Table.Own
import Refine.Aggregate.Proof.Table.Stmt
open Aggregate.Iop.ClaimFold Refine.Aggregate.Terms aggregate_verify.table.accumulator

namespace Refine.Aggregate.Table
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop aggregate_verify
open Aggregate.Iop.Fields (K E2 E4)
open Refine.Aggregate.Terms (freeList freePt constAt)

@[step] theorem accumulator_free_spec (a : Accumulator) (p : Slice (field.E 4#usize)) (h : SmallStack a.stack)
    (hp : p.val.length = a.stack.mu_max.val + a.stack.m_max.val + 2 + a.stack.lty.val) :
    Accumulator.free a p ⦃ v => v.val = freeList a.stack.mu_max.val a.stack.m_max.val a.cols.val p.val ⦄ := by
  unfold Accumulator.free Accumulator.free_loop
  step as ⟨n, hn⟩
  step as ⟨m, hm⟩
  have hm' : m.val = p.val.length := by
    rw [hm]; simp only [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
  have hmax : p.val.length ≤ Usize.max := p.property
  refine range_loop _ p.val.length (fun i v => v.val.length ≤ i ∧
    v.val = freeList a.stack.mu_max.val a.stack.m_max.val a.cols.val (p.val.take i)) _ _ _ hm' (by simp) (by simp)
    (fun i it it' v hi hx ⟨hl, hv⟩ => ?_) fun it v hx hv => ?_
  · have ht : p.val.take (i.val + 1) = p.val.take i.val ++ [p.val[i.val]] := by simp
    have hlen : (p.val.take i.val).length = i.val := by simp; omega
    simp only [Accumulator.free_loop.body, hx, bind_tc_ok]
    step as ⟨c, hc⟩
    rw [ht, freeList_concat, hlen, ← hc, ← hv]
    cases c with
    | none =>
      simp only [Option.isNone_none, if_true, Option.map_none]
      step as ⟨e, he⟩
      step as ⟨w, hw⟩
      exact ⟨w, rfl, by rw [hw]; simp; omega, by rw [hw, he]⟩
    | some x => simp; omega
  · simp only [Accumulator.free_loop.body, hx, bind_tc_ok]
    exact ⟨_, rfl, by simpa using hv.2⟩

@[step] theorem accumulator_value_spec (S : Sys K E2 E4) (cols : ℕ) (a : Accumulator)
    (p : Slice (field.E 4#usize)) (h : AccumulatorOk S cols a) (hs : S.MU + S.M ≤ 2 ^ 10) :
    Accumulator.value a p ⦃ r => if p.length = S.MU + S.M + 6 then ∃ v, r = .Ok v ∧
      (Held (zOf S.MU S.M cols) (fun k => pt4 p.val k) → toE4 v = S.tab (pt4 p.val))
      else ∃ e, r = .Err e ⦄ := by
  obtain ⟨⟨s1, s2, s3⟩, hcols, hc, hm, hl, ⟨tf, t1, t2, t3⟩, h⟩ := h
  have hsm : SmallStack a.stack := by unfold SmallStack; omega
  unfold Accumulator.value
  step as ⟨n, hn⟩
  split
  · have : ¬ p.length = S.MU + S.M + 6 := by scalar_tac
    simp [this]
  · have hp : p.val.length = S.MU + S.M + 6 := by scalar_tac
    step with accumulator_free_spec a p hsm (by omega) as ⟨v, hv⟩
    rw [s1, s2, hcols] at hv
    simp only [Accumulator.planned, bind_tc_ok]
    refine spec_mono (eval_spec a.terms v.deref tf) fun r hr => ?_
    have hp4 : (p.val.map toE4).length = S.MU + S.M + 6 := by rw [List.length_map, hp]
    rw [if_pos (by simp only [Slice.length, deref_val]; rw [hv, freeList_length hc hm hp, t1, t2, t3]),
      deref_val] at hr
    obtain ⟨x, rfl, hx⟩ := hr
    rw [if_pos hp]
    refine ⟨_, rfl, fun held => ?_⟩
    rw [hx, ← h _ held]
    refine tf.value_congr fun k hk => ?_
    simp only [absTerms, t1, t2, t3] at hk
    have := pt_freeList hc hm hp4 k hk
    rwa [freeList_map, ← hv] at this

end Refine.Aggregate.Table

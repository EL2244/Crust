import Refine.Pingo.Proof.Bodies
import Refine.PingoHelped.Proof.Ahead.Pool
import Refine.PingoHelped.Proof.Ahead.Commit
import Refine.PingoHelped.Proof.Ahead.Prove
import Refine.PingoHelped.Proof.Ahead.Open
import Refine.PingoHelped.Proof.Ahead.Answer
/-! # Helpers ahead: all calls of a holder -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
variable {Γ : Family}

theorem name_step [glaze_helped.Ext] (hw : Words64) (key : alloc.sync.Arc glaze_helped.key.Key) {K : Signer Γ} (hk : IsKey key.val K) (τ π counts O live)
    (x : Slice U8) (most : Std.Array Usize 3#usize) (fresh) : Runs (pool.Pool.name key x most fresh)
      (Holder.opens K key.val.group.val.plan.forms.val ((most.val[0]!).val, (most.val[1]!).val, (most.val[2]!).val) (bytes fresh.val) (bytes x.val)).run
      (Res fun r y => bytes r.2.val = y.1.1 ∧ (K.named = true ∧ y.1.2.1.Fine) ∧ Stands key.val ⟨K, τ, π, counts, y.1.2.1⟩ O live r.1 y.1.2.2) := by
  have f := hk.group.facts
  have sl := hk.group.signers_length
  have m64 := hw.max
  have len : key.val.set.val.length = Γ.row.T := by rw [← sl.1, ← hk.set.1, nats_length]
  have len' : key.val.active.val.length = K.active.length := by rw [← hk.set.2.1, nats_length]
  have t1 := hk.group.row.1.1.T
  have t2 := hk.group.row.1.1.active
  unfold pool.Pool.name Holder.opens
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, run_bind, run_get, Option.bind_eq_bind, Option.bind_some, glaze_helped.rows.Plan.impl.forms]
  refine Runs.step ?_; step with reader_new_spec as ⟨r, _, l0⟩
  refine Runs.step ?_; step as ⟨i0, h0⟩
  refine Runs.step ?_; step as ⟨i1, h1⟩
  rw [show 2 * (Γ.row.T + Γ.row.active) = i1.val by omega]
  refine (take_reads l0 i1).bind (fun _ r2 _ s2 _ _ l2 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, map_eq_pure_bind, run_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine (array_reads l2 1#usize).bind (fun w r3 _ s3 _ ew l3 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  subst ew
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_pure, Option.bind_some]
  refine Runs.step ?_; step as ⟨form, hf⟩
  have ef : number (bytes w.val) = form.val := by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (show w.val.length = 1 by simp)
    simp only [ha, List.getElem_cons_zero] at hf
    simp [ha, hf, bytes, number, byte]
  rw [ef]
  refine (number_reads l3).bind (fun a r4 _ s4 _ ⟨ea, la⟩ l4 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine (number_reads l4).bind (fun b r6 _ s6 _ ⟨eb, lb⟩ l6 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine (number_reads l6).bind (fun n r8 _ s8 _ ⟨en, ln⟩ l8 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  subst ea eb en
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done]
  refine Runs.step ?_; step with done_spec l8 as ⟨d, hd⟩
  subst hd
  split
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, Option.bind_some, run_need]
  have two : decide (form = 2#u8) = decide (form.val = 2) := decide_eq_decide.2 (by constructor <;> intro _ <;> scalar_tac)
  refine Runs.step (spec_mono (request_spec hw key.val.set.deref key.val.active.deref (by simp [len]; omega) (by simp [len']; omega) _) fun v hv => ?_)
  rw [deref_val, deref_val, hk.set.1, hk.set.2.1] at hv
  dsimp only at hv
  have ne : Shared0Slice.Insts.CoreCmpPartialEqVec.ne Global core.cmp.PartialEqU8 x v = ok (!decide (x.val = v.val)) := by
    unfold Shared0Slice.Insts.CoreCmpPartialEqVec.ne core.cmp.sameList
    split
    · rw [core.cmp.listEq_lawful _ (fun x y => by simp [core.cmp.impls.PartialEqU8.eq, liftFun2])]; simp
    · have : x.val ≠ v.val := fun e => by simp_all
      simp [this]
  rw [ne, bind_tc_ok, ← two, ← hv]
  split
  · rename_i k
    rw [if_neg fun h => by simp [bytes_inj.1 h.1] at k]; exact Runs.ok rfl
  have same : x.val = v.val := by rename_i k; simpa using k
  simp only [lift, bind_tc_ok]
  have and : (key.val.group.val.plan.forms &&& form).val = key.val.group.val.plan.forms.val &&& form.val := by simp
  split
  · rw [if_neg fun h => h.2.1 (by rw [← and]; scalar_tac)]; exact Runs.ok rfl
  have nz : key.val.group.val.plan.forms.val &&& form.val ≠ 0 := by rw [← and]; scalar_tac
  refine Runs.step (spec_mono (fine_spec hw _) fun ok' hfine => ?_)
  dsimp only at hfine
  split
  swap
  · rw [if_neg fun h => ‹¬ _› (hfine.2 h.2.2.1)]; exact Runs.ok rfl
  have fine := hfine.1 ‹_›
  have l3 : most.val.length = 3 := by simp
  refine Runs.step ?_; step as ⟨m0, e0⟩
  rw [getElem!_pos most.val 0 (by omega), getElem!_pos most.val 1 (by omega), getElem!_pos most.val 2 (by omega)]
  split
  · rw [if_neg fun h => by have := h.2.2.2.1; scalar_tac]; exact Runs.ok rfl
  refine Runs.step ?_; step as ⟨m1, e1⟩
  split
  · rw [if_neg fun h => by have := h.2.2.2.2.1; scalar_tac]; exact Runs.ok rfl
  refine Runs.step ?_; step as ⟨m2, e2⟩
  split
  · rw [if_neg fun h => by have := h.2.2.2.2.2; scalar_tac]; exact Runs.ok rfl
  rw [if_pos ⟨by rw [same], nz, fine, by scalar_tac, by scalar_tac, by scalar_tac⟩]
  refine Runs.some ?_
  refine spec_bind (bytes_spec (laws hw) _ (named' "pingo/fresh" (by simp)) _ (by simp)) fun y hy => ?_
  step as ⟨z, hz⟩
  simp only [Sizes.new, to_vec_eq, bind_tc_ok, spec_ok]
  have e : bytes z.val = read (stream cshake "pingo/fresh" [bytes fresh.val]) 0 32 := by rw [hz, hy]; simp [parts]
  refine ⟨by simpa using e, hk.group.plan.1.2 (.inl fun q => nz (by rw [q]; simp)), fine, rfl, ⟨rfl, rfl, rfl, rfl, t1, t2, fine⟩, rfl, e, ?_⟩
  show (bytes x.val).length < _
  have a1 := input_length [] K.signers
  have a2 := input_length [] K.active
  simp only [input, List.nil_append, List.length_nil] at a1 a2
  rw [same, hv, request]
  simp only [List.length_append, two_length, List.length_singleton]; omega

theorem refines : Refines := by
  intro _ hw Γ key K τ π counts O live hk hm hb
  refine ⟨fun Z p s => (K.named = true ∧ Z.Fine) ∧ Stands key.val ⟨K, τ, π, counts, Z⟩ O live p s, name_step hw key hk τ π counts O live, ?_⟩
  rintro Z p s ⟨hz, h⟩ H same
  have c : Ctx key.val H O live := ⟨⟨laws hw, hw, ⟨⟨hk.group.row, hk.group.plan, hk.group.engine, hk.group.names⟩, hk.set, hk.seeds, hk.pairs, hk.turns⟩, hm,
    hz.2.2.2.2.2.1, hz.2.2.2.2.2.2, hz.2.2.2.2.1, hz.2.2.2.1⟩, hz.1, hz.2, hb⟩
  have up {x : Result (core.result.Result (alloc.vec.Vec U8) Abort × pool.Pool)} {y} (r : Runs x y (Gave (Stands key.val H O live))) :
      Runs x y (Gave fun p s => (K.named = true ∧ Z.Fine) ∧ Stands key.val H O live p s) := r.mono fun _ _ _ g => ⟨g.1, hz, g.2⟩
  exact ⟨fun x => ⟨up (start_step c h x), up (engines_step c h x), up (toss_step c h x), up (echo_step c h x),
      (ready_step c h x).mono fun _ _ _ g => ⟨g.1, hz, g.2⟩, fun f => ⟨up (roots_step c h x f), up (commit_step c h x f), up (score_step c h x f)⟩,
      fun a => up (approve_step c h x a), up (prove_step c h x), up (coin_step c h x), up (second_step c h x), up (open_step c h x), up (answer_step c h x)⟩,
    fun b => ⟨spec_mono (ahead_step c h b) fun _ g => ⟨g.1, hz, g.2⟩, spec_mono (close_step c h b) fun _ g => ⟨hz, g⟩⟩, signs_step c h, due_step c h⟩

end Refine.PingoHelped.Ahead

import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.KeyShareBytes
import Refine.MoulinMajorityFull.Proof.StreamHash
import Refine.MoulinMajorityFull.Proof.TaskLoop
import Rust.MoulinMajorityFull.Funs.Task
/-! # The numbers, the parts and the hashes of a task

The functions of task.rs that write and read lists of parties, form the parts of a task and hash them compute the
forms of Proof.KeyShareForm. The claims on the parts, the hash and the run identifier take a task with fewer than 2^20
parties. -/
open MoulinMajority
open _root_.Rust moulin_majority_full.dist moulin_majority_full.hadamard moulin_majority_full.task
set_option linter.unnecessarySeqFocus false
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.Code ControlFlow
open Common (Bytes Dig)
open Refine.MoulinMajorityFull.Early (span_scan span_loop stepsSize)

@[simp] theorem vb_version : bytes task.VERSION.val = version := by unfold task.VERSION; decide
@[step] theorem batch_attempts_spec (n : Usize) : batch_attempts n ⦃ r => r = true ↔ n.val % 4 = 0 ∧ 4 ≤ n.val ∧ n.val ≤ 32 ⦄ := by
  have e : ATTEMPTS ⦃ r => r.val = 4 ⦄ := by
    unfold ATTEMPTS BLOCK ORDER PALEY SYLVESTER COORDINATES; step*
  have m : MOST_ATTEMPTS.val = 32 := by unfold MOST_ATTEMPTS; rfl
  unfold batch_attempts
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  split
  · step as ⟨c, hc⟩
    split <;> simp only [spec_ok, decide_eq_true_eq, Bool.false_eq_true, false_iff] <;> scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff]; scalar_tac
@[step] theorem counted_spec (l : Slice U8) (h : l.val.length < Usize.max) :
    task.counted l ⦃ r => bytes r.val = MoulinMajority.counted (nats l.val) ⦄ := by
  unfold task.counted
  step as ⟨i, hi⟩
  step as ⟨c, hc⟩
  step as ⟨v, hv⟩
  · have := Code.usize_big; rw [Code.with_capacity_val, List.length_nil]; omega
  step as ⟨r, hr⟩
  · rw [hv, Code.with_capacity_val]; simp; omega
  rw [hr, hv, counted_nats]
  exact congrArg (· :: _) (Fin.ext (by rw [byte_val, hc, UScalar.cast_val_eq]; simp))
@[step] theorem Code.rises_spec (l : Slice U8) : task.rises l ⦃ r => r = true ↔ (nats l.val).Pairwise (· < ·) ⦄ := by
  unfold task.rises task.rises_loop
  refine span_scan stepsSize _ (fun k => ((nats l.val).take k).Pairwise (· < ·)) _ _ _ ?_ ?_ ?_
  · show ((nats l.val).take 1).Pairwise _
    cases nats l.val <;> simp
  · intro i it it' h1 hi e hx
    have hi' : i.val < l.val.length := hi
    have h1' : 1 ≤ i.val := h1
    simp only [task.rises_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨a, ha⟩
    step as ⟨c, hc⟩
    obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
    have hk' : k + 1 < (nats l.val).length := by simpa [← hk] using hi'
    have ea : (nats l.val)[k] = a.val := by simp [nats, ha, hj, hk]
    have ec : (nats l.val)[k + 1] = c.val := by simp [nats, hc, hk]
    split
    · refine (spec_ok _).2 (.inr ⟨_, rfl, iff_of_false (by simp) fun h => ?_⟩)
      have := List.pairwise_iff_getElem.1 h k (k + 1) (by omega) hk' (by omega)
      ((try simp only [nums] at *) <;> omega)
    · exact (spec_ok _).2 (.inl ⟨rfl, hk ▸ pairwise_take_succ hk' (hk ▸ hx) (by ((try simp only [nums] at *) <;> omega))⟩)
  · intro it it' e hx
    simp only [task.rises_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, iff_of_true rfl (by rwa [List.take_of_length_le (by simp)] at hx)⟩
/-- What task::rising reads: the rising list of at most 255 numbers below 256 that these bytes hold after its count, if
there is one. -/
noncomputable def risingIn (y : Bytes) : Option (List ℕ) := theOne fun l => Rising l ∧ MoulinMajority.counted l = y
theorem risingIn_eq_some {y l} : risingIn y = some l ↔ Rising l ∧ MoulinMajority.counted l = y :=
  theOne_eq_some fun _ _ ha hb => counted_inj ha.1.2.2 hb.1.2.2 (ha.2.trans hb.2.symm)
@[step] theorem rising_spec (b : Slice U8) : task.rising b ⦃ r => r.map (nats ·.val) = risingIn (bytes b.val) ⦄ := by
  have head : ∀ l, Rising l → MoulinMajority.counted l = bytes b.val → ((bytes b.val).getD 0 0).val = l.length ∧ b.val.length = l.length + 1 ∧
      nats (b.val.drop 1) = l := fun l hl e => by
    have e := e.symm
    have e1 := congrArg List.length e
    rw [bytes_length, counted_length] at e1
    refine ⟨by rw [e, counted_cons]; exact Nat.mod_eq_of_lt (by have := hl.1; omega), e1, counted_inj (nats_lt _) hl.2.2 ?_⟩
    rw [counted_nats, bytes_drop, e, counted_cons, List.length_drop, e1]; rfl
  have fail : (∀ l, Rising l → MoulinMajority.counted l ≠ bytes b.val) → (ok none : Result (Option (alloc.vec.Vec U8))) ⦃ r =>
      r.map (nats ·.val) = risingIn (bytes b.val) ⦄ := fun h => (spec_ok _).2 (theOne_eq_none.2 fun l x => h l x.1 x.2).symm
  unfold task.rising
  step as ⟨e, he⟩
  split
  · next h => exact fail fun l hl x => by have := (head l hl x).2.1; simp_all
  next h =>
  have h0 : 0 < b.val.length := by simp_all [List.length_pos_iff]
  have hw := vb_getD h0
  step as ⟨c, hc⟩
  rw [← hc] at hw
  step as ⟨n, hn⟩
  step as ⟨m, hm⟩
  split
  · exact fail fun l hl x => by have := head l hl x; ((try simp only [Code.nums] at *) <;> omega)
  step as ⟨s, es, _⟩
  step as ⟨ok, hok⟩
  split
  · next yes =>
    step as ⟨s', es', _⟩
    step as ⟨v, ev⟩
    have e1 : v.val = b.val.drop 1 := ev.trans es'
    have ln : (b.val.drop 1).length = c.val := by rw [List.length_drop]; ((try simp only [Code.nums] at *) <;> omega)
    refine (risingIn_eq_some.2 ⟨⟨?_, ?_, nats_lt _⟩, ?_⟩).symm <;> rw [e1]
    · have := (Rust.byte c).isLt; simp only [nats_length]; ((try simp only [Code.nums] at *) <;> omega)
    · simpa [es] using hok.1 yes
    · rw [counted_nats, ln, ofNat_byte, hc, ← bytes_cons, ← List.drop_eq_getElem_cons h0, List.drop_zero]
  · next no => exact fail fun l hl x => no (hok.2 (by simpa [es, ← (head l hl x).2.2] using hl.2.1))
theorem Code.widened_spec (l : Slice U8) (h : l.val.length < 2 ^ 20) : task.widened l ⦃ r => bytes r.val = widened (nats l.val) ⦄ := by
  have := usize_big
  unfold task.widened task.widened_loop
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨c, hc⟩
  step as ⟨v, hv⟩
  · rw [with_capacity_val, List.length_nil]; omega
  refine span_loop stepsSize _ (fun k (o : alloc.vec.Vec U8) => k ≤ l.val.length ∧ bytes o.val = Rust.byte c :: spaced (bytes (l.val.take k))) _ _ _ _
    ⟨Nat.zero_le _, by rw [hv]; rfl⟩ ?_ ?_
  · rintro k it it' o - hk e ⟨-, ho⟩
    have hk' : k.val < l.val.length := hk
    have lo := congrArg List.length ho
    simp only [bytes_length, List.length_cons, spaced_length, List.length_take] at lo
    simp only [task.widened_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨o1, h1⟩
    step as ⟨o2, h2⟩
    · rw [h1, List.length_append, List.length_singleton]; omega
    refine .inl ⟨_, rfl, hk', ?_⟩
    rw [h2, h1, List.take_succ_eq_append_getElem hk', bytes_append, bytes_append, bytes_append, ho, ← ha]
    exact congrArg _ ((List.append_assoc ..).trans (spaced_snoc ..).symm)
  · rintro it it' o e ⟨-, ho⟩
    simp only [task.widened_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [ho, List.take_of_length_le (by simp), widened_nats]
    exact congrArg (· :: _) (Fin.ext (by rw [byte_val, hc, UScalar.cast_val_eq]; simp))

/-- The byte that names a kind of task. -/
def kindNo : task.Kind → Fin 256 | .KeyGeneration => 1 | .Batch => 2 | .Resharing => 3 | .Packed => 4
/-- What the Rust task t holds, as plain values. The numbers of slots and signers count only in a packed batch. -/
def asked (t : task.Task) : Asked := ⟨kindNo t.kind, Rust.byte t.attempts, bytes t.committee.val, nats t.parties.val,
  t.key_share.map (bytes ·.val), t.new.map (bytes ·.val), t.key.map (bytes ·.val),
  match t.kind with | .Packed => some (Rust.byte t.k, Rust.byte t.w) | _ => none⟩
theorem Code.push_if_spec (p : alloc.vec.Vec (alloc.vec.Vec U8)) (h : p.val.length < 9) (o : Option (Array U8 64#usize)) :
    task.push_if p o ⦃ r => owned r.val = owned p.val ++ (o.map (bytes ·.val)).toList ∧ r.val.length ≤ p.val.length + 1 ⦄ := by
  have := usize_big
  unfold task.push_if
  cases o with
  | none => exact (spec_ok _).2 (by simp)
  | some a =>
    step as ⟨s, hs⟩
    step as ⟨v, hv⟩
    step as ⟨r, hr⟩
    simp [hr, hv, hs, owned]
theorem Code.parts_spec (t : task.Task) (h : t.parties.val.length < 2 ^ 20) :
    t.parts ⦃ r => owned r.val = (asked t).parts ∧ r.val.length ≤ 9 ⦄ := by
  have := usize_big
  have num : t.kind.number ⦃ r => Rust.byte r = kindNo t.kind ⦄ := by unfold task.Kind.number; cases t.kind <;> exact (spec_ok _).2 rfl
  have listed : t.parties_part ⦃ r => bytes r.val = if kindNo t.kind = 3 then widened (nats t.parties.val) else MoulinMajority.counted (nats t.parties.val) ⦄ := by
    unfold Task.parties_part
    rw [← deref_val t.parties] at h ⊢
    cases t.kind
    · exact counted_spec _ (by omega)
    · exact counted_spec _ (by omega)
    · exact widened_spec _ h
    · exact counted_spec _ (by omega)
  have named : task.or_empty t.key_share ⦃ r => bytes r.val = (t.key_share.map (bytes ·.val)).getD [] ⦄ := by
    unfold task.or_empty
    cases t.key_share with
    | none => exact (spec_ok _).2 rfl
    | some a => step as ⟨s, hs⟩; step as ⟨r, hr⟩; simp [hr, hs]
  unfold task.Task.parts
  simp only [Std.lift, bind_tc_ok]
  step as ⟨v0, e0⟩
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp []; omega)) fun p0 f0 => ?_
  step as ⟨k, hk⟩
  step as ⟨v1, e1⟩
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [f0]; omega)) fun p1 f1 => ?_
  step as ⟨v2, e2⟩
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [f0, f1]; omega)) fun p2 f2 => ?_
  step as ⟨v3, e3⟩
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [f0, f1, f2]; omega)) fun p3 f3 => ?_
  step as ⟨v4, e4⟩
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [f0, f1, f2, f3]; omega)) fun p4 f4 => ?_
  step as ⟨v5, e5⟩
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [f0, f1, f2, f3, f4]; omega)) fun p5 f5 => ?_
  have l5 : p5.val.length = 6 := by simp [f5, f4, f3, f2, f1, f0]
  refine spec_bind (push_if_spec p5 (by omega) _) fun p6 f6 => ?_
  refine spec_bind (Pₘ := fun q => owned q.val = owned p6.val ++ ((asked t).pack.map fun x => [x.1, x.2]).toList ∧
    q.val.length ≤ 8) ?_ fun q fq => spec_mono (push_if_spec q (by omega) _) fun p7 f7 => ⟨?_, by omega⟩
  · unfold asked
    cases t.kind <;> try exact (spec_ok _).2 ⟨by simp, by omega⟩
    dsimp only
    step as ⟨v6, e6⟩
    step as ⟨r, er⟩
    exact ⟨by simp [er, e6, owned, Array.make], by rw [er, List.length_append]; simp; omega⟩
  rw [f7.1, fq.1, f6.1]
  simp [owned, asked, Asked.parts, f5, f4, f3, f2, f1, f0, e0, e1, e2, e3, e4, e5, hk, Array.make]
  congr
theorem task_names_spec (t : task.Task) (k : Array U8 64#usize) : t.names k ⦃ r => r = true ↔ (asked t).key = some (bytes k.val) ⦄ := by
  unfold task.Task.names asked
  cases t.key with
  | none => exact (spec_ok _).2 (by simp)
  | some a => simp [Code.array_eq, fixed_inj a.property k.property]
theorem task_clone (t : task.Task) : task.Task.Insts.CoreCloneClone.clone t = ok t := by
  unfold task.Task.Insts.CoreCloneClone.clone
  rcases t with ⟨_, _, _, _, _ | a, _ | b, _ | c, _, _⟩ <;>
    simp [Code.array_clone, Code.vec_clone, core.option.Option.Insts.CoreCloneClone.clone, Std.lift, task.Kind.Insts.CoreCloneClone.clone]
theorem kind_eq (a b : task.Kind) : task.Kind.Insts.CoreCmpPartialEqKind.eq a b = ok (decide (kindNo a = kindNo b)) := by
  cases a <;> cases b <;>
    simp [task.Kind.Insts.CoreCmpPartialEqKind.eq, Aeneas.Std.Discriminant.read_discriminant, task.Kind.read_discriminant, kindNo]

variable [X : MoulinMajority.Rust.Ext]
theorem Code.hashed_spec {l s} (h : Spells l s) (p : Slice (Slice U8)) : hash.hash l p ⦃ r => bytes r.val = X.hashed s (parts p.val) ⦄ :=
  spec_mono (hash_spec h p) fun _ e => e ▸ bytes_arr 64#usize _
theorem Code.hashed_owned_spec {l s} (h : Spells l s) (p : Slice (alloc.vec.Vec U8)) :
    hash.hash_owned l p ⦃ r => bytes r.val = X.hashed s (owned p.val) ⦄ :=
  spec_mono (hash_owned_spec h p) fun _ e => e ▸ bytes_arr 64#usize _
theorem task_hash_spec (t : task.Task) (h : t.parties.val.length < 2 ^ 20) :
    t.hash ⦃ r => bytes r.val = X.hashed "task" (asked t).parts ⦄ := by
  unfold task.Task.hash
  refine spec_bind (parts_spec t h) fun p hp => spec_mono (hashed_owned_spec (spells_toStr _ (by decide +kernel)) _) fun r hr => ?_
  rw [hr, Code.deref_val, hp.1]
theorem task_sid_spec (t : task.Task) (h : t.parties.val.length < 2 ^ 20) (n : Slice U8) :
    t.rid n ⦃ r => bytes r.val = X.hashed "rid" ((asked t).parts ++ sixties (bytes n.val)) ⦄ := by
  have := Code.usize_big
  have := n.property
  unfold task.Task.rid
  refine spec_bind (parts_spec t h) fun l ⟨hl, hn⟩ => ?_
  have loop : task.Task.rid_loop n l 0#usize ⦃ l' => owned l'.val = owned l.val ++ sixties (bytes n.val) ⦄ := by
    unfold task.Task.rid_loop
    refine loop.spec_decr_nat (fun x => n.val.length - x.2.val) (fun x => x.2.val ≤ n.val.length ∧ 64 * x.1.val.length ≤ x.2.val + 63 + 64 * 9 ∧ (x.2.val < n.val.length → 64 * x.1.val.length ≤ x.2.val + 64 * 9) ∧
      owned x.1.val ++ sixties ((bytes n.val).drop x.2.val) = owned l.val ++ sixties (bytes n.val)) _ _ _ ?_
      ⟨Nat.zero_le _, by dsimp only; omega, fun _ => by dsimp only; omega, rfl⟩
    rintro ⟨p, place⟩ ⟨h1, h2, h2', h3⟩
    dsimp only at h1 h2 h2' h3
    simp only [task.Task.rid_loop.body]
    split
    · step as ⟨left, hleft⟩
      step as ⟨m, hm⟩
      have hm' : m.val = min (n.val.length - place.val) 64 := by scalar_tac
      step as ⟨stop, hstop⟩
      step as ⟨s', es, _⟩
      step as ⟨v', ev⟩
      step as ⟨p', ep⟩
      refine ⟨by ((try simp only [Code.nums] at *) <;> omega), by rw [ep]; ((try simp only [Code.nums] at *) <;> omega), by rw [ep]; ((try simp only [Code.nums] at *) <;> omega), ?_, by ((try simp only [Code.nums] at *) <;> omega)⟩
      rw [← h3, sixties_cons (y := (bytes n.val).drop place.val) (by rw [← List.length_pos_iff, List.length_drop]; ((try simp only [Code.nums] at *) <;> omega)),
        ep, owned, List.map_append, List.append_assoc, List.drop_drop]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, ev, es, vb_between, between]
      rcases le_total (n.val.length - place.val) 64 with c | c
      · rw [List.take_of_length_le (by rw [List.length_drop]; ((try simp only [Code.nums] at *) <;> omega)), List.take_of_length_le (by rw [List.length_drop]; ((try simp only [Code.nums] at *) <;> omega)),
          List.drop_eq_nil_of_le (i := stop.val) (by ((try simp only [Code.nums] at *) <;> omega)), List.drop_eq_nil_of_le (i := place.val + 64) (by ((try simp only [Code.nums] at *) <;> omega))]; rfl
      · rw [show stop.val = place.val + 64 by omega, Nat.add_sub_cancel_left]; rfl
    · exact (spec_ok _).2 (by rwa [List.drop_eq_nil_of_le (by ((try simp only [Code.nums] at *) <;> omega)), sixties_nil, List.append_nil] at h3)
  refine spec_bind loop fun l' hl' => spec_mono (hashed_owned_spec (spells_toStr _ (by decide +kernel)) _) fun r hr => ?_
  rw [hr, Code.deref_val, hl', hl]
theorem task_sid_flatten (t : task.Task) (h : t.parties.val.length < 2 ^ 20) (c : Slice U8) {ns : List Bytes} (e : bytes c.val = ns.flatten)
    (long : ∀ y ∈ ns, y.length = 64) : t.rid c ⦃ r => bytes r.val = List.ofFn (X.hashOf "rid" ((asked t).parts ++ ns)) ⦄ :=
  spec_mono (task_sid_spec t h c) fun _ hr => by rw [hr, e, sixties_flatten long]; rfl
end Refine.MoulinMajorityFull

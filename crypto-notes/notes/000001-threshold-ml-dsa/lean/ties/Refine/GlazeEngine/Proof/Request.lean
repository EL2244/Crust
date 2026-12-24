import Refine.GlazeEngine.Statement.Calls
import Refine.GlazeEngine.Proof.Place
import Refine.Glaze.Proof.Start.Fits
import Refine.MoulinUnaided.Proof.Driver
/-! # The request of src/pool.rs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeEngine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open Refine.Glaze (cshake stream digest two keyOf coinsOf strs fed_labelled fed_string fed_array fed_digest Fed)
open Refine.Mldsa (read)
open Refine.MoulinUnaided.Prog.Pl (ite_spec array_at sub_is add_is push_is nats_push)

/-- The members rise and lie below 128 and below n. -/
theorem members_spec (v : alloc.vec.Vec Usize) (n : Usize) (b : Bool) : pool.Request.placement_loop ⟨0#usize, v.len⟩ v n b ⦃ x =>
    x = true ↔ b = true ∧ (nats v.val).IsChain (· < ·) ∧ ∀ i ∈ nats v.val, i < 128 ∧ i < n.val ⦄ := by
  let Q (k : ℕ) : Prop := (v.val[k]!.val < 128 ∧ v.val[k]!.val < n.val) ∧ (k = 0 ∨ v.val[k - 1]!.val < v.val[k]!.val)
  unfold pool.Request.placement_loop
  refine index_loop _ (fun k (x : Bool) => x = true ↔ b = true ∧ ∀ j < k, Q j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' x hk e hx
    have hk : k.val < v.val.length := by simpa using hk
    simp only [pool.Request.placement_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Prog.Pl.vec_at v hk) fun a ea => ?_
    refine spec_bind (Pₘ := fun y : Bool => y = true ↔ v.val[k.val]!.val < 128 ∧ v.val[k.val]!.val < n.val) (ite_spec
      (fun c => spec_bind (Prog.Pl.vec_at v hk) fun a' ea' => (spec_ok _).2 (by subst ea ea'; scalar_tac))
      fun c => (spec_ok _).2 (by subst ea; scalar_tac)) fun y hy => ?_
    refine spec_bind (Pₘ := fun z : Bool => z = true ↔ k.val = 0 ∨ v.val[k.val - 1]!.val < v.val[k.val]!.val) (ite_spec
      (fun c => (spec_ok _).2 (by simp [c])) fun c => ?_) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · have c : k.val ≠ 0 := fun d => c (UScalar.eq_of_val_eq d)
      refine spec_bind (sub_is (n := k.val - 1) (by simp; omega)) fun j hj => spec_bind (Prog.Pl.vec_at v (by omega)) fun s es => ?_
      refine spec_bind (Prog.Pl.vec_at v hk) fun t et => (spec_ok _).2 ?_
      rw [es, et, hj]; simp [c]
    · rw [Bool.and_eq_true, Bool.and_eq_true, hx, hy, hz, Nat.forall_lt_succ_right, and_assoc, and_assoc]
  · intro it it' x e hx
    simp only [pool.Request.placement_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, hx.trans (and_congr_right fun _ => ?_)⟩
    have at' (j) (hj : j < (nats v.val).length) : (nats v.val)[j] = v.val[j]!.val := by
      rw [getElem!_pos v.val j (by simpa [nats] using hj)]; simp [nats]
    have len : (alloc.vec.Vec.len v).val = (nats v.val).length := by simp [nats]
    rw [len, List.isChain_iff_getElem, List.forall_mem_iff_forall_getElem]
    refine ⟨fun h => ⟨fun j hj => ?_, fun j hj => at' j hj ▸ (h j hj).1⟩, fun h j hj => ⟨at' j hj ▸ h.2 j hj, ?_⟩⟩
    · rw [at', at']; simpa using (h (j + 1) hj).2
    · rcases j with _ | j
      · exact .inl rfl
      · have := h.1 j hj
        rw [at', at'] at this; exact .inr this
variable [X : glaze_engine.Ext] (w : Wide) {q : pool.Request}
include w
theorem placement_spec (q : pool.Request) : if (askOf q).Placed then ∃ pl, q.placement = ok (.Ok pl) ∧
    place.Placement.new q.attempts q.chain = ok (some pl) ∧ Prog.PlacementIs (askOf q).model pl else q.placement = ok (.Err .Task) := by
  obtain ⟨o, eo, h1, h2⟩ := spec_imp_exists (Prog.new_spec w q.attempts q.chain q.far.val)
  let A := 2 ≤ (askOf q).set.length ∧ (askOf q).set.length = (askOf q).signers ∧ (askOf q).chain ≤ if (askOf q).tag.isSome then 23 else 22
  suffices h : q.placement ⦃ y => y = if A ∧ (askOf q).set.IsChain (· < ·) ∧ ∀ i ∈ (askOf q).set, i < 128 ∧ i < (askOf q).parties then
      o.elim (.Err .Task) .Ok else .Err .Task ⦄ by
    obtain ⟨y, e, rfl⟩ := spec_imp_exists h
    split_ifs with c
    · obtain ⟨pl, rfl⟩ := Option.isSome_iff_exists.1 (h1.2 c.2.2.2.2.2)
      exact ⟨pl, by rw [e, if_pos ⟨⟨c.1, c.2.1, c.2.2.2.2.1⟩, c.2.2.1, c.2.2.2.1⟩]; rfl, eo, h2 _ rfl⟩
    · rw [e]
      split_ifs with d
      · cases o
        · rfl
        · exact absurd ⟨d.1.1, d.1.2.1, d.2.1, d.2.2, d.1.2.2, h1.1 rfl⟩ c
      · rfl
  unfold pool.Request.placement
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun l : Usize => l.val = if (askOf q).tag.isSome then 23 else 22) ?_ fun l hl => ?_
  · refine spec_mono (array_at _ (by cases q.«name» <;> simp)) fun l e => ?_
    unfold pool.LONGEST_CHAIN at e
    cases hn : q.«name» <;> simp [e, hn, askOf]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ A) ?_ fun b hb => spec_bind (members_spec _ _ b) fun x hx => ?_
  · simp only [A, ← hl]
    simp only [askOf, nats, List.length_map]
    exact ite_spec (fun c => ite_spec (fun d => (spec_ok _).2 (by scalar_tac)) fun d => (spec_ok _).2 (by scalar_tac)) fun c => (spec_ok _).2 (by scalar_tac)
  rw [hb] at hx
  cases x
  · simp only [Wire.check_eq, branch_err, residual_err, bind_tc_ok, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 (if_neg fun c => by simpa using hx.2 c).symm
  · simp only [Wire.check_eq, branch_ok, bind_tc_ok, if_true, eo]
    cases o <;> exact (spec_ok _).2 (if_pos (hx.1 rfl)).symm
theorem placed {pl} (h : q.placement = ok (.Ok pl)) : (askOf q).Placed ∧ place.Placement.new q.attempts q.chain = ok (some pl) ∧
    Prog.PlacementIs (askOf q).model pl := by
  have := placement_spec w q
  split_ifs at this with c
  · obtain ⟨pl', e, r⟩ := this
    cases Result.ok_injective (e.symm.trans h)
    exact ⟨c, r⟩
  · cases Result.ok_injective (this.symm.trans h)
theorem seed_spec (q : pool.Request) : q.seed ⦃ s => bytes s.val = (askOf q).seed cshake ⦄ := by
  unfold pool.Request.seed
  simp only [Std.lift, bind_tc_ok]
  exact spec_bind (fed_labelled "glaze/engine-crs" _ (by decide) (by decide) (by decide)) fun _ h =>
    spec_bind (fed_array h _ (by decide)) fun _ h => fed_digest h
theorem task_spec (h : (askOf q).Placed) : q.task ⦃ t => partsOf t = (askOf q).task cshake ∧ t.kind = .Batch ∧ nats t.signers.val = (askOf q).indices ⦄ := by
  have few : q.attempts.val < 2 ^ 16 := Prog.few h.2.2.2.2.2
  have short : q.chain.val ≤ 23 := h.2.2.2.2.1.trans (by split_ifs <;> omega)
  have low (i) (hi : i < q.set.val.length) : q.set.val[i]!.val < 128 :=
    (h.2.2.2.1 _ (List.mem_map_of_mem (by rw [getElem!_pos q.set.val i hi]; exact List.getElem_mem hi))).1
  have len : q.set.val.length ≤ 128 := by
    have := ((List.isChain_iff_pairwise.1 h.2.2.1).nodup.subperm (l₂ := List.range 128) fun i hi => List.mem_range.2 (h.2.2.2.1 i hi).1).length_le
    simpa [askOf, nats] using this
  unfold pool.Request.task
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (fed_labelled "glaze/pool-task" _ (by decide) (by decide) (by decide)) fun _ h => spec_bind (fed_array h _ (by decide)) fun _ h => ?_
  refine spec_bind (fed_array h _ (by decide)) fun _ h => spec_bind (fed_array h _ (by decide)) fun x h => ?_
  rw [u32_to_le, u16_to_le, u64_to_le, UScalar.cast_val_eq, UScalar.cast_val_eq, Nat.mod_eq_of_lt (few.trans (by decide)),
    Nat.mod_eq_of_lt (short.trans_lt (by decide))] at h
  refine spec_bind (Pₘ := fun y => Fed y "glaze/pool-task" ([Wire.le 4 q.attempts.val, Wire.le 2 q.chain.val, Wire.le 8 q.far.val] ++
    (askOf q).tag.toList)) ?_ fun y hy => ?_
  · simp only [le_eq, askOf]
    cases q.«name»
    · exact (spec_ok _).2 (by simpa using h)
    · exact spec_mono (fed_string h _ (by simp)) fun _ h => by simpa using h
  refine spec_bind (Pₘ := fun s => nats s.val = (List.range q.set.val.length).map fun i => q.set.val[i]!.val + 1) ?_ fun s hs => ?_
  · unfold pool.Request.task_loop
    refine index_loop _ (fun k (s : alloc.vec.Vec U8) => nats s.val = (List.range k).map fun i => q.set.val[i]!.val + 1) _ _ _ _ (by simp) rfl ?_ ?_
    · intro k it it' s hk e hs
      have hk : k.val < q.set.val.length := by simpa using hk
      have := low _ hk
      simp only [pool.Request.task_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
      refine spec_bind (Prog.Pl.vec_at _ hk) fun a ea => spec_bind (add_is (n := a.val + 1) rfl (by rw [ea]; omega)) fun b hb => ?_
      refine spec_bind (push_is _ _ (by rw [Prog.Pl.nats_len hs]; omega)) fun s' e' => (spec_ok _).2 ⟨_, rfl, e' ▸ nats_push hs ?_⟩
      rw [UScalar.cast_val_eq, hb, ea]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 8 by omega)
    · intro it it' s e hs
      simp only [pool.Request.task_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
  have e : nats s.val = (askOf q).indices := hs.trans (List.ext_getElem (by simp [Ask.indices, askOf, nats]) fun i h1 _ => by
    have hi : i < q.set.val.length := by simpa using h1
    simp [Ask.indices, askOf, nats, hi])
  have ls : s.val.length = (askOf q).set.length := by simpa [nats, Ask.indices] using congrArg List.length e
  have nm : bytes pool.DESIGN.val = ascii "glaze/pl" := by unfold pool.DESIGN; decide
  refine spec_bind (fed_digest hy) fun d hd => (spec_ok _).2 ⟨?_, rfl, e⟩
  simp only [partsOf, Ask.task, nm, hd, e, ls, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, List.append_nil]
  rfl
omit w in
theorem requests : Requests := fun w => by
  refine ⟨fun g set blocks hg => ?_, fun q => ⟨⟨(spec_ok _).2 (by simp [alloc.vec.Vec.deref]), rfl⟩, ?_⟩⟩
  · unfold pool.Request.new
    simp only [Std.lift, glaze.session.Group.impl.per_block, glaze.session.Group.impl.row, glaze.session.Group.impl.derived,
      glaze.session.Group.impl.name, bind_tc_ok]
    refine spec_bind (Pₘ := fun a : Usize => a.val = min (blocks.val * g.per_block.val) (2 ^ 64 - 1)) ?_ fun a ha => ?_
    · have := Usize.checked_mul_bv_spec blocks g.per_block
      unfold Wide at w
      split <;> rename_i e <;> rw [e] at this <;> refine (spec_ok _).2 ?_ <;> scalar_tac
    refine spec_bind (alloc.slice.Slice.to_vec_spec core.clone.CloneUsize set fun _ _ => rfl) fun v hv => spec_bind (Glaze.Start.far_spec g hg) fun f hf => ?_
    refine spec_bind (Glaze.group_digest_spec g (by simpa [Glaze.setting] using hg.lengths.1)) fun d hd => (spec_ok _).2 ⟨?_, ?_⟩
    · simp only [askOf, Ask.of, ha, hf, hd, hv]; rfl
    · exact hf ▸ Nat.mod_lt _ (by decide)
  · have := placement_spec w q
    split_ifs at this ⊢
    · exact this.imp fun _ h => ⟨h.1, h.2.1⟩
    · refine ⟨this, fun c => ?_, fun E I => ⟨?_, fun c K y seed => ?_⟩⟩ <;>
        simp only [pool.Request.expand, pool.Pool.coordinator, pool.Pool.party, this, branch_err, residual_err, bind_tc_ok]
end Refine.GlazeEngine

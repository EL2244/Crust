import Refine.MoulinHelped.Proof.Select.All
import Refine.MoulinHelped.Proof.Led
/-! # The choice of the signers -/
noncomputable section
namespace Refine.Helped.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset

/-- A loop that appends the items of l that meet q. -/
theorem sift {l : Slice U8} (q : U8 → Bool) (v : alloc.vec.Vec U8) (h : v.val.length + l.val.length ≤ 2 ^ 16)
    (body : core.ops.range.Range Usize × alloc.vec.Vec U8 → Result (ControlFlow (core.ops.range.Range Usize × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (more : ∀ (k : Usize) it it' (u : alloc.vec.Vec U8) (hk : k.val < l.val.length), nextOf it = ok (some k, it') → u.val.length < 2 ^ 16 →
      body (it, u) ⦃ r => ∃ u' : alloc.vec.Vec U8, r = cont (it', u') ∧ u'.val = u.val ++ [l.val[k.val]].filter q ⦄)
    (stop : ∀ it it' u, nextOf it = ok (none, it') → body (it, u) = ok (done u)) :
    loop body (⟨0#usize, l.len⟩, v) ⦃ r => r.val = v.val ++ l.val.filter q ⦄ := by
  refine index_loop _ (fun k (u : alloc.vec.Vec U8) => u.val = v.val ++ (l.val.take k).filter q) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' u hk e I
    have hk : k.val < l.val.length := by simpa using hk
    have : ((l.val.take k.val).filter q).length ≤ k.val := (List.length_filter_le ..).trans (by simp)
    refine spec_mono (more k it it' u hk e (by rw [I, List.length_append]; omega)) fun _ ⟨u', a, b⟩ => ⟨u', a, ?_⟩
    rw [b, I, List.take_succ_eq_append_getElem hk, List.filter_append, List.append_assoc]
  · intro it it' u e I
    rw [stop it it' u e]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩
theorem signers_meet : SignersMeet := by
  intro n t f attempts P picked k h hr
  have nd : picked.val.Nodup := hr.nodup.of_map _
  have small {l : List U8} (h : l.Nodup) : l.length ≤ 256 := by
    have := (List.toFinset_card_of_nodup (h.map (f := UScalar.val) fun _ _ => UScalar.eq_of_val_eq)).symm.trans_le
      (card_le_card (t := range 256) fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx); simp; scalar_tac)
    simpa using this
  have l1 := small nd; have l2 := small h.queue.2
  unfold moulin_helped.committee.pick_signers
  rw [(plan_reads P).2.2.1, bind_tc_ok]
  refine spec_bind (sift (l := picked) (fun s => s ∉ P.queue.val) _ (by simp; omega) _ ?_ ?_) fun a ea =>
    spec_bind (sift (l := P.queue.deref) (· ∈ picked.val) a
      (by have := List.length_filter_le (fun s => decide (s ∉ P.queue.val)) picked.val; simp [ea, deref_val] at *; omega) _ ?_ ?_) fun b eb => ?_
  · intro i it it' u hi e hu
    simp only [moulin_helped.committee.pick_signers_loop0.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    refine spec_bind (listed_spec _ x) fun c ec => ?_
    rw [deref_val] at ec
    split
    · exact (spec_ok _).2 ⟨_, rfl, by simp_all⟩
    · step as ⟨y, ey⟩
      exact spec_bind (alloc.vec.Vec.push_spec u y (by scalar_tac)) fun w ew => (spec_ok _).2 ⟨_, rfl, by simp_all⟩
  · intro it it' u e; simp only [moulin_helped.committee.pick_signers_loop0.body, e, bind_tc_ok]; rfl
  · intro i it it' u hi e hu
    simp only [moulin_helped.committee.pick_signers_loop1.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    refine spec_bind (listed_spec _ x) fun c ec => ?_
    split
    · step as ⟨y, ey⟩
      exact spec_bind (alloc.vec.Vec.push_spec u y (by scalar_tac)) fun w ew => (spec_ok _).2 ⟨_, rfl, by simp_all⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp_all⟩
  · intro it it' u e; simp only [moulin_helped.committee.pick_signers_loop1.body, e, bind_tc_ok]; rfl
  step as ⟨c, ec⟩
  refine spec_mono (sift (l := picked) (· ∈ c.val) _ (by simp; omega) _ ?_ ?_) fun r er => ?_
  · intro i it it' u hi e hu
    simp only [moulin_helped.committee.pick_signers_loop2.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    refine spec_bind (listed_spec _ x) fun c ec => ?_
    rw [deref_val] at ec
    split
    · step as ⟨y, ey⟩
      exact spec_bind (alloc.vec.Vec.push_spec u y (by scalar_tac)) fun w ew => (spec_ok _).2 ⟨_, rfl, by simp_all⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp_all⟩
  · intro it it' u e; simp only [moulin_helped.committee.pick_signers_loop2.body, e, bind_tc_ok]; rfl
  replace er : r.val = picked.val.filter (· ∈ c.val) := er
  replace ea : a.val = picked.val.filter (· ∉ P.queue.val) := ea
  rw [deref_val] at eb
  have pb : b.val.Perm picked.val := (List.perm_ext_iff_of_nodup (eb ▸ ea ▸ List.nodup_append.2 ⟨nd.filter _, h.queue.2.filter _,
    fun x hx y hy e => by simp_all⟩) nd).2 fun x => by rw [eb, ea]; simp; tauto
  have nc : c.val.Nodup := ec ▸ (pb.nodup_iff.2 nd).sublist (List.take_sublist ..)
  refine ⟨er ▸ List.filter_sublist, ?_⟩
  rw [er, ((List.perm_ext_iff_of_nodup (nd.filter _) nc).2 fun x => by
    simpa using fun hx => pb.subset (List.mem_of_mem_take (ec ▸ hx))).length_eq, ec, List.length_take, pb.length_eq]
end Refine.Helped.Plan

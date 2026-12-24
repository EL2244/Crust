import Refine.Frazil.Proof.List.Turns
import Refine.SeedEngine.Proof.Gr.Scaled
/-! # Tags, the chain and the locks of a sealed key, and the rests of bodies -/
noncomputable section
namespace Refine.Frazil.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.list (Signer Seeds Pass)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P Fp Six inSix sixFrom sixBytes pBytes pointP unpackP RedP RedSix IsP IsSix resP elSix elsSix)
open _root_.MoulinCores (Chal)
set_option linter.unusedSectionVars false

variable [X : Ext]

theorem tags_eq (s : Signer) : Signer.tags s = ok (decide (Guarded s.share.group.profile)) := by
  obtain ⟨x, e, -⟩ := spec_imp_exists rule_TAGS
  unfold Signer.tags
  rw [guarded_eq, bind_tc_ok, e, bind_tc_ok, holds_eq]
  cases decide (Guarded s.share.group.profile) <;> rfl
theorem layer_at (s : Signer) (hs : ServedSigner s) (l : Usize) (hl : l.val < s.share.group.profile.n.val) :
    s.layer.val.index_usize l ⦃ a => bytes a.val = (layerKeys s.keys (bytes s.share.group.kid.val))[l.val]! ⦄ := by
  have len : l.val < s.layer.val.val.length := by
    have := congrArg List.length hs.layer
    simp only [keyList, layerKeys, List.length_map, List.length_range, hs.keys.2.1.1] at this
    omega
  step as ⟨a, ha⟩
  rw [← hs.layer, ha, keyList, getElem!_pos _ _ (by simpa using len)]; simp
theorem add_tags_spec (s : Signer) (hs : ServedSigner s) (l : list.List) (terms : Slice seed_engine.k.K)
    (hS : Signs s.share.group.profile s.share.me.val l.signers.val) (ht : terms.val.length = s.share.group.profile.t.val) :
    list.List.add_tags l s terms ⦃ r => r.val.length = terms.val.length ∧ ∀ n < terms.val.length, elK r.val[n]! = elK terms.val[n]! +
      if Guarded s.share.group.profile ∧ (rising l.signers.val)[n]! ≠ s.share.me.val then (opened l).tag s s.share.me.val (rising l.signers.val)[n]! else 0 ⦄ := by
  unfold list.List.add_tags list.List.add_tags_loop
  step as ⟨all, ha⟩
  have la : all.val.length = terms.val.length := by rw [← nats_length, ha, hS.1, ht]
  rw [tags_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun i : Usize => i.val = if Guarded s.share.group.profile then terms.val.length else 0) (by split <;> simp_all) fun i hi => ?_
  refine spec_mono (Gr.each_loop _ (fun n (y : seed_engine.k.K) => elK y = elK terms.val[n]! +
    if (rising l.signers.val)[n]! ≠ s.share.me.val then (opened l).tag s s.share.me.val (rising l.signers.val)[n]! else 0) _ _ (by split at hi <;> omega) ?_ ?_)
    fun r ⟨l1, l2, l3⟩ => ⟨l1, fun n hn => ?_⟩
  · intro j it it' x hj e lx ex
    have hj : j.val < all.val.length := by split at hi <;> omega
    have at' : (rising l.signers.val)[j.val]! = all.val[j.val].val := by rw [← ha, Gr.nats_at, getElem!_pos all.val _ hj]
    simp only [list.List.add_tags_loop.body, e, bind_tc_ok, uncurry_apply_pair, Shelf.index_eq' all j hj, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      alloc.vec.Vec.index_slice_index, at']
    split
    · have ne : all.val[j.val].val ≠ s.share.me.val := by scalar_tac
      step as ⟨y, hy⟩
      refine spec_bind (layer_at s hs _ (signs_lt hS (ha ▸ List.mem_map_of_mem (List.getElem_mem hj)))) fun a ea => ?_
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨w, hw⟩
      exact ⟨v, by rw [if_pos ne, hv, hu, ea, hy, ← ex, getElem!_pos x.val _ (by omega), Opened.tag, if_pos rfl]; rfl, by rw [hw]⟩
    · have eq : ¬ all.val[j.val].val ≠ s.share.me.val := by scalar_tac
      refine (spec_ok _).2 ⟨x.val[j.val]!, by rw [if_neg eq, add_zero, ex], ?_⟩
      rw [getElem!_pos x.val _ (by omega)]
      exact congrArg (fun y => ControlFlow.cont (it', y)) (Slice.ext _ _ (by simp))
  · intro it it' x e
    simp [list.List.add_tags_loop.body, e]
  · by_cases c : Guarded s.share.group.profile
    · rw [l2 n (by rw [hi, if_pos c]; exact hn)]; simp only [c, true_and]
    · rw [l3 n (by rw [hi, if_neg c]; omega), if_neg fun x => c x.1, add_zero]
theorem wipe_k (x : seed_engine.k.K) : zeroize.Zeroize.Blanket.zeroize seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes x ⦃ r => elK r = 0 ⦄ :=
  spec_mono defaultK_spec fun _ e => e ▸ elK_zero
theorem start_chain_spec (W : Words64) (s : Signer) (hs : ServedSigner s) (l : list.List) (hS : Signs s.share.group.profile s.share.me.val l.signers.val) :
    list.List.start_chain l s ⦃ l' => opened l' = (opened l).tagged s ∧ l' = { l with chain := l'.chain, own := l'.own } ⦄ := by
  have := hs.me
  have := umax W
  unfold list.List.start_chain list.List.start_chain_loop Opened.tagged
  rw [tags_eq, bind_tc_ok]
  by_cases g : Guarded s.share.group.profile <;> simp only [g, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
  swap
  · exact spec_bind (wipe_k _) fun z hz => (spec_ok _).2 ⟨by simp only [opened, hz], rfl⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨others, ho⟩
  rw [rising_without hs.me ha hb hc] at ho
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok,
    holds_eq, if_true, uncurry_apply_pair, bind_assoc]
  refine spec_bind (index_loop _ (fun k (y : seed_engine.k.K) => elK y = elK l.own + (((nats others.val).take k).map ((opened l).tag s · s.share.me.val)).sum)
    (fun y : seed_engine.k.K => elK y = elK l.own + ((nats others.val).map ((opened l).tag s · s.share.me.val)).sum) _ _ _ (by simp) (by simp) ?_ ?_) fun y hy => ?_
  · intro j it it' y hj e hy
    have hj : j.val < others.val.length := by simpa using hj
    have m : others.val[j.val].val ∈ (rising l.signers.val).erase s.share.me.val := ho ▸ List.mem_map_of_mem (List.getElem_mem hj)
    have ne := ((rising_nodup _).mem_erase_iff.1 m).1
    simp only [list.List.start_chain_loop.body, e, bind_tc_ok, uncurry_apply_pair, Shelf.index_eq' others j hj, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      alloc.vec.Vec.index_slice_index]
    refine spec_bind (layer_at s hs _ (signs_lt hS (List.mem_of_mem_erase m))) fun a ea => ?_
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv, hy, hu, ea, List.take_succ_eq_append_getElem (by simpa using hj), List.map_append, List.sum_append, add_assoc]
    simp [Opened.tag, nats, ne, opened]
  · intro it it' y e hy
    simp only [list.List.start_chain_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hy⟩
  refine spec_bind (encodeK_spec _ _ (by simp; omega)) fun key hk => ?_
  step as ⟨ch, hch⟩
  refine spec_bind (wipe_k _) fun z hz => (spec_ok _).2 ⟨?_, rfl⟩
  simp only [opened, hz, hch, deref_val, hk, hy, ho] at *
  simp
theorem lock_at (W : Words64) (s : Signer) (l : list.List) (i : Usize) (a b : Slice U8) (hi : i.val < l.positions.val.length) (ha : a.val.length ≤ 64) :
    list.List.lock l s i a b ⦃ r => bytes r.val = locked (bytes l.d.val) i.val s.share.me.val
      (lockKey (Guarded s.share.group.profile) ((opened l).kitAt i.val) (bytes a.val)) (bytes b.val) ∧ r.val.length = b.val.length ⦄ := by
  unfold list.List.lock
  rw [guarded_eq, bind_tc_ok, Shelf.index_eq _ i hi, bind_tc_ok, kitAt_eq l hi]
  have := sealed_lock_spec W (decide (Guarded s.share.group.profile)) l.positions.val[i.val].2 l.d i s.share.me a b (by omega)
  rw [decide_eq_true_eq] at this
  exact this

/-! ## The index first -/
theorem wipe_u8 (l : List U8) : ∃ m, zeroize.each (zeroize.Zeroize.Blanket.zeroize U8.Insts.ZeroizeDefaultIsZeroes) l = ok m :=
  wipe_each _ (fun _ => ⟨0#u8, by simp [zeroize.Zeroize.Blanket.zeroize]; rfl⟩) l
theorem zeros_spec (l : list.List) (s : Signer) : list.levers.List.zeros l s ⦃ r => r.val = if l.index then 8 else 0 ⦄ := by
  have := usize_big
  have : view.ZEROS.val = 8 := by simp [view.ZEROS]
  unfold list.levers.List.zeros
  step
  simp only [holds_eq, bind_tc_ok, lift, Bool.and_true]
  have e := UScalar.cast_fromBool_val_eq .Usize l.index
  have := l.index.toNat_le
  step as ⟨r, hr⟩
  cases h : l.index <;> simp_all
theorem put_zeros_spec (W : Words64) (l : list.List) (s : Signer) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 50) :
    list.levers.List.put_zeros l s out ⦃ r => bytes r.val = bytes out.val ++ if l.index then List.replicate 8 0 else [] ⦄ := by
  have := umax W
  unfold list.levers.List.put_zeros
  step with zeros_spec as ⟨z, hz⟩
  have : z.val ≤ 8 := by split at hz <;> omega
  step as ⟨n, hn⟩
  step with alloc.vec.Vec.resize_spec core.clone.CloneU8 out n 0#u8 rfl as ⟨v, hv⟩
  rw [hv, hn, hz]
  split <;> simp [List.resize, bytes, show byte 0#u8 = 0 from rfl]
theorem keep_rest_spec (W : Words64) (l : list.List) (s : Signer) (start «at» : Usize) (out : alloc.vec.Vec U8) (hr : l.rests.val.length ≤ 16)
    (ha : l.index → «at».val + 8 ≤ out.val.length) : list.levers.List.keep_rest l s (start, «at») out ⦃ l' r => l' = { l with rests := l'.rests } ∧
      owned l'.rests.val = (if l.index then owned l.rests.val ++ [(bytes out.val).drop («at».val + 8)] else owned l.rests.val) ∧
      bytes r.val = if l.index then (bytes out.val).take («at».val + 8) else bytes out.val ⦄ := by
  have := out.property
  unfold list.levers.List.keep_rest
  rw [uncurry_apply_pair]
  split
  swap
  · exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  have ha := ha ‹_›
  step with zeros_spec as ⟨z, hz⟩
  rw [if_pos ‹_›] at hz
  step as ⟨n, hn⟩
  step
  simp only [holds_eq, bind_tc_ok, if_true]
  step as ⟨t, ht, _⟩
  step as ⟨v, hv⟩
  refine spec_bind (push_at W _ _ (by omega)) fun w hw => spec_bind (tail_mut out n (by omega)) fun ⟨u, back⟩ ⟨f, g⟩ => ?_
  obtain ⟨m, em⟩ := wipe_u8 u.val
  simp only [uncurry_apply_pair, Slice.Insts.ZeroizeZeroize.zeroize, em, bind_tc_ok]
  step as ⟨r, er⟩
  refine ⟨by simp [owned, hw, hv, ht, hn, hz, bytes_drop], ?_⟩
  rw [er, g _ (by simp [m.property, f]), List.take_left' (by simp; omega), bytes_take, hn, hz]
theorem take_rest_spec (l : list.List) (i : Usize) : list.levers.List.take_rest l i ⦃ r l' =>
    bytes r.val.val = ((opened l).rests[i.val]?).getD [] ∧ opened l' = { opened l with rests := (opened l).rests.set i.val [] } ⦄ := by
  unfold list.levers.List.take_rest
  dsimp only
  split
  · have hi : i.val < l.rests.val.length := by scalar_tac
    simp [Shelf.index_mut_eq' _ i hi, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, zeroize.Zeroizing.new, opened, owned, hi, List.map_set]
  · have hi : l.rests.val.length ≤ i.val := by scalar_tac
    simp [zeroize.Zeroizing.new, opened, owned, hi, List.set_eq_of_length_le]

end Refine.Frazil.Proof.Lists

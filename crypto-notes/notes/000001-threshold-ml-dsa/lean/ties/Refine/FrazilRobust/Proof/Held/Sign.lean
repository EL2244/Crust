import Refine.FrazilRobust.Proof.Held.Moves
/-! # The signature on a sketch -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

variable [X : Ext]
theorem sketch_spec (W : Words64) (all : story.Open) {ψ} (h : IsBoth all ψ) (ring rank : Usize) (hk : ring.val = 0 → rank.val < ψ.k.length)
    (hp : ring.val ≠ 0 → rank.val < ψ.p.length) : list.sketch all ring rank ⦃ r => bytes r.val = Opened.sketchAt ψ ring.val rank.val ⦄ := by
  have := umax W
  obtain ⟨rfl, red⟩ := h
  simp only [both, elsK, elsSix, List.length_map] at hk hp
  unfold list.sketch Opened.sketchAt
  split <;> rename_i c
  · have c : ring.val = 0 := by scalar_tac
    rw [index_eq _ _ (hk c), bind_tc_ok, if_pos c]
    exact spec_mono (SeedEngine.Proof.encodeK_spec _ _ (by simp; omega)) fun r hr => by simpa [both, elsK, hk c] using hr
  · have c : ring.val ≠ 0 := by scalar_tac
    rw [index_eq _ _ (hp c), bind_tc_ok, if_neg c]
    exact spec_mono (Large.encodeSix_spec W _ _ (by simp) (red _ (List.getElem_mem _))) fun r hr => by simpa [both, elsSix, hp c] using hr
theorem ring_test {β : Type} (ring : Usize) (v : alloc.vec.Vec seed_engine.large.Six) (T E : Result β) (Q : β → Prop)
    (hT : (ring.val = 1 → v.val ≠ []) → T ⦃ Q ⦄) (hE : ¬ (ring.val = 1 → v.val ≠ []) → E ⦃ Q ⦄) :
    (if ring = 1#usize then do let b ← alloc.vec.Vec.is_empty Global v; if b then E else T else T) ⦃ Q ⦄ := by
  refine ite_spec (fun c => ok_step rfl (ite_spec (fun q => hE fun z => z (by scalar_tac) (by simpa using q)) fun q => hT fun _ => by simpa using q))
    fun c => hT fun z => absurd (by scalar_tac) c
theorem min_spec (a b : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = min a.val b.val ⦄ := by
  step as ⟨r, e⟩; simp [e]
theorem max_spec (a b : Usize) : core.cmp.Ord.max.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = max a.val b.val ⦄ := by
  step as ⟨r, e⟩; simp [e]
theorem bytes_ne (a b : alloc.vec.Vec U8) : alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 a b = ok (decide (bytes a.val ≠ bytes b.val)) := by
  rw [SeedEngineFirm.Proof.vec_ne]; simp [show a = b ↔ a.val = b.val from ⟨congrArg _, vec_ext⟩]

theorem sign_spec {aes} (hX : Sound aes) {h : Holder} (hh : FitHolder h) {l o x} (hl : IsList l o) (hf : FitList h.share.group h.keys.me.val o) (k ring : Usize)
    (e : o.sign aes h k.val ring.val = .ok x) : list.List.sign l h k ring ⦃ r l' h' => Moved h.share.group h.keys.me.val x r l' h' ⦄ := by
  have W := hX.words
  have := umax W; have := hh.sizes.t; have := hh.sizes.f
  have fk := fit_kept hl hf
  have hj := hh.terms.2.2.2.1
  have stop {a : Abort} (e : (.ok (.error a, o, h) : Move Bytes _) = .ok x) :
      (ok (core.result.Result.Err a, l, h) : Result _) ⦃ r l' h' => Moved h.share.group h.keys.me.val x r l' h' ⦄ := by
    cases ok_inj e; exact (spec_ok _).2 ⟨rfl, hl, rfl, hf⟩
  have same : o.others h = (kept l).others h ∧ (∀ x, o.sketches aes h x = (kept l).sketches aes h x) ∧
      ∀ n, o.tale.sheaves h.share.group.profile n = (tale l.story).sheaves h.share.group.profile n := by
    obtain ⟨s, ch, pt, pk, nm, rfl, q⟩ := view_of hl; exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  simp only [Opened.sign, andThen_bind, andThen_plainly, (fields_eq hl).1, (fields_eq hl).2.1] at e
  unfold list.List.sign
  rcases eq : l.quarrel with _ | ⟨q, sent⟩ <;> rw [eq] at e
  · exact stop e
  simp only [Option.map_some, orElse, andThen_bind, andThen_test, andThen_pure, same.1, same.2.1, same.2.2] at e
  obtain ⟨-, -, -, s1, s2⟩ := fk.quarrel (feud q, both sent) (by simp [kept, raw, eq])
  have red := hl.2.2 _ eq
  refine ok_step (me_eq h) (spec_bind (U32.ShiftLeft_spec _ _ hj) fun a ⟨ha, _⟩ => ok_step rfl (ok_step rfl (ok_step (me_eq h) ?_)))
  have eo : rising (l.story.signers &&& ~~~a).val = (kept l).others h := Frazil.Proof.rising_without hj ha rfl rfl
  generalize l.story.signers &&& ~~~a = others at eo
  rw [← eo] at e
  refine ite_spec (fun c => stop (by rwa [if_neg (fun z => absurd (mem_rising.1 z.1).1 (by scalar_tac))] at e)) fun c => ?_
  have k32 : k.val < 32 := by scalar_tac
  refine spec_bind (U32.ShiftRight_spec _ _ k32) fun i3 ⟨e3, _⟩ => ok_step rfl ?_
  have bit := (bit_test (x := others) (one := 1#u32) rfl e3 rfl).2
  refine ite_spec (fun c => stop (by rwa [if_neg (fun z => bit.1 (by scalar_tac) (mem_rising.1 z.1).2)] at e)) fun c => ?_
  have mem : k.val ∈ rising others.val := mem_rising.2 ⟨k32, not_not.1 (mt bit.2 (by scalar_tac))⟩
  refine ite_spec (fun c => stop (by rwa [if_neg (fun z => absurd z.2.1 (by scalar_tac))] at e)) fun c => ?_
  have r1 : ring.val ≤ 1 := by scalar_tac
  have ne : (both sent).p ≠ [] ↔ sent.p.val ≠ [] := by simp [both, elsSix]
  refine ring_test ring sent.p _ _ _ (fun c => ?_) fun c => stop (by rwa [if_neg (fun z => c fun y => ne.1 (z.2.2 y))] at e)
  rw [if_pos ⟨mem, r1, fun y => ne.2 (c y)⟩] at e
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun i5 e5 => spec_bind (Usize.add_spec (by simp at e5; omega)) fun i6 e6 => ?_
  have e6 : i6.val = 2 * k.val + ring.val := by simp at e5; omega
  refine spec_bind (U64.ShiftRight_spec _ _ (by omega)) fun i7 ⟨e7, _⟩ => ok_step rfl ?_
  have bit' := (bit_test (x := l.signed) (one := 1#u64) rfl e7 rfl).1
  rw [e6] at bit'
  refine ite_spec (fun c => stop (by rwa [if_neg (not_not.2 (bit'.1 (by scalar_tac)))] at e)) fun c' => ?_
  rw [if_pos (mt bit'.2 (by scalar_tac))] at e
  obtain ⟨ψ, eψ, e⟩ := andThen_rich e
  obtain ⟨l1, l2⟩ := sketches_length eψ
  have lo := others_length hj fk
  have idx := List.idxOf_lt_length_of_mem mem
  rw [eo, lo] at idx
  rw [lo] at l1 l2
  refine spec_bind (sketches_spec hX hh fk q eψ) fun again ha => ?_
  obtain ⟨rk, er, hr⟩ := spec_imp_exists (rank_of others k k32)
  obtain ⟨i9, f9, er⟩ := ok_of_bind er
  obtain ⟨i10, f10, er⟩ := ok_of_bind er
  obtain ⟨i11, f11, er⟩ := ok_of_bind er
  obtain ⟨i12, f12, er⟩ := ok_of_bind er
  refine ok_step f9 (ok_step f10 (ok_step f11 (ok_step f12 (ok_step er ?_))))
  rw [rank_idx mem] at hr
  rw [← hr] at e
  rw [← eo, ← hr] at idx
  have wide (z : ring.val ≠ 0) : 0 < (countsOf ((kept l).tale.sheaves h.share.group.profile (feud q).height)).2 := by
    by_contra n
    rw [if_neg n] at s2
    exact ne.2 (c (by omega)) (List.eq_nil_of_length_eq_zero s2)
  refine spec_bind (sketch_spec W sent ⟨rfl, red⟩ ring rk (fun _ => s1 ▸ idx) fun z => by rw [s2, if_pos (wide z)]; exact idx) fun v ev =>
    spec_bind (sketch_spec W again ha ring rk (fun _ => l1 ▸ idx) fun z => by rw [l2, if_pos (wide z)]; exact idx) fun now en => ok_step (group_eq h)
    (spec_bind ((SeedEngineFirm.Proof.keyCalls_holds W).2.2 h.keys h.share.group.kid ⟨hh.holds.keys.1.keyed, hh.holds.keys.1.sets⟩).2 fun key ek =>
    ok_step (bytes_ne v now) ?_)
  rw [← ev, ← en] at e
  refine ite_spec (fun c => stop (by rwa [if_neg (by simpa using c)] at e)) fun c => ?_
  rw [if_pos (by simpa using c)] at e
  obtain ⟨⟨sig, signer⟩, es, rfl⟩ := thenMap_ok e
  obtain rfl : key = h.layer := by
    have : key.val.val = h.layer.val.val := List.map_injective_iff.2 (fun _ _ => bytes_eq.1) (ek.trans hh.layer.symm)
    cases key; exact congrArg _ (vec_ext this)
  obtain ⟨lk, -⟩ := layer_at hh ((signing_of fk.tale.1.toSized fk.tale.2.1).lt (List.mem_of_mem_erase (show _ ∈ (kept l).others h from eo ▸ mem)))
  obtain ⟨u1, v1⟩ := shift_ok 21#i32 (by simp)
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, index_eq _ k lk, bind_tc_ok, lift, ct.open]
  refine spec_bind (SeedEngine.Proof.same_spec _ _) fun b hb => ite_spec (fun _ => ?_) fun n => absurd (hb.2 rfl) n
  simp only [group_eq, bind_tc_ok, rule.SKETCH_VIEW, v1, holds_eq, frazil.key.Share.impl.group]
  refine spec_bind (bunches_spec W hh.holds.share.group.row fk _) fun z ez => ?_
  have small := (sheaves_small hh.sizes fk q.height.val).2.2.1
  refine spec_bind ((opens_holds W).2.1 z.deref (by rw [deref_val, ez]; exact small.trans (by norm_num))).1 fun n en' => ?_
  rw [deref_val, ez] at en'
  have cnt : (n.val[ring.val]'(by simp; omega)).val = if ring.val = 0 then (countsOf ((tale l.story).sheaves h.share.group.profile (feud q).height)).1
      else (countsOf ((tale l.story).sheaves h.share.group.profile (feud q).height)).2 := by
    have := List.getElem_of_eq en' (i := ring.val) (by simp; omega)
    simp only [nats, List.getElem_map] at this
    rw [this]; interval_cases ring.val <;> rfl
  rw [array_at (n := 2#usize) n ring (by simp; omega), bind_tc_ok]
  refine spec_bind ((tags_holds W q.d q.d 0#usize 0#usize 0#usize _ 0#u8).2.2.2.2 q).2.1 fun ⟨q1, c1⟩ ⟨a1, a2⟩ => ?_
  cases (a1 : q1 = q); cases (a2 : c1 = _)
  refine spec_bind (min_spec _ _) fun lo' e1 => spec_bind (max_spec _ _) fun hi' e2 =>
    spec_bind ((tags_holds W q.d _ ring lo' hi' _ 0#u8).2.2.2.2 q).2.2 fun on eon => spec_bind (Usize.mul_spec (by simp; omega)) fun j5 g5 =>
    spec_bind (Usize.add_spec (by simp at g5; omega)) fun j6 g6 => spec_bind (U64.ShiftLeft_spec _ _ (by simp at g5; omega)) fun j7 ⟨g7, _⟩ => ?_
  rw [e1, e2, cnt] at eon
  rw [digestOf_of eon, bytesOf_bytes] at es
  refine ok_step es ((spec_ok _).2 ⟨rfl, ?_, rfl, hf.tale, hf.seats, fun z => by simpa [(fields_eq hl).1, eq] using hf.work z, hf.bodies, hf.sent, by simpa [(fields_eq hl).1, eq] using hf.quarrel⟩)
  have := isList_with hl l.bodies l.quarrel (l.signed ||| j7) hl.2.2
  have e7 : j7.val = 2 ^ (2 * k.val + ring.val) := by
    have : j6.val = 2 * k.val + ring.val := by simp at g5; omega
    rw [g7, this]; simp only [UScalar.ofNatCore_val_eq, Nat.one_shiftLeft, U64.size, U64.numBits]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by simp; omega))
  rwa [← bodies_eq hl, UScalar.val_or, e7, eq] at this

end Refine.FrazilRobust.Proof.Lists

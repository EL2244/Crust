import Refine.Frazil.Proof.View.Base
/-! # Names, sizes, digests and chains -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.key (Group)
open Common (Bytes Mat Vec)
open Refine.Mldsa (read Gives)
open _root_.Moulin (Digits phase)
open View
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served
set_option linter.unusedSectionVars false
variable [X : Ext]

@[step] theorem name_eq_spec (a b : view.Name) :
    view.Name.Insts.CoreCmpPartialEqName.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold view.Name.Insts.CoreCmpPartialEqName.eq
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  rw [array_eq, bind_tc_ok]
  by_cases h : a1 = b1 <;> simp [h]
theorem ident_inj {a b : view.Name} (h : ident a = ident b) : a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [ident, Prod.mk.injEq, bytes_inj] at h
  have e : a1 = b1 := by apply Aeneas.Std.Array.ext; exact h.1
  rw [e, UScalar.eq_of_val_eq h.2]
@[step] theorem name_put_spec (x : view.Name) (n : Usize) (out : alloc.vec.Vec U8) (w : Words64) (hn : n.val ≤ 64) (ho : out.val.length < 2 ^ 60) :
    view.Name.put x n out ⦃ r => bytes r.val = bytes out.val ++ nameBytes n.val (ident x) ∧ r.val.length = out.val.length + n.val + 2 ⦄ := by
  have := most w
  unfold view.Name.put
  step as ⟨s, hs, ls⟩
  have ls : s.val.length = n.val := by simpa using ls
  step as ⟨o, ho⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (extend_spec _ _ (by simp [ho]; omega)) fun r hr => ?_
  refine ⟨?_, by simp [hr, ho, ls]; omega⟩
  rw [hr, ho, bytes_append, bytes_append, to_slice_val, two_bytes, hs, nameBytes, ident, List.append_assoc]
  simp [List.slice, bytes_take]
@[step] theorem key_bytes_spec (p : Profile) : view.key_bytes p ⦃ r => r.val = keyBytes p ⦄ := by
  unfold view.key_bytes keyBytes
  refine spec_bind (is_three p) fun b hb => ?_
  cases b <;> simp_all
theorem term_bytes_on (p : Profile) (hp : Served p) : garble.term_bytes p ⦃ r => r.val = 4 + 5 * 33 * (late p + 1) ⦄ := by
  have := sizes hp
  have := lateWord_val p
  have := usize_big
  unfold garble.term_bytes small.PACKED
  simp only [late_run, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have hi : i.val = 165 := hi
  step as ⟨k, hk⟩
  step as ⟨l, hl⟩
  rw [hl, hk, hi, hj, lateWord_val]
theorem body_bytes_on (p : Profile) (w : Words64) (hp : Served p) : view.body_bytes p ⦃ r => r.val = bodyBytes p ⦄ := by
  have := sizes hp
  have := usize_big
  unfold view.body_bytes
  refine spec_bind (is_three p) fun b hb => ?_
  have h : (if b = true then 32#usize * p.t else garble.term_bytes p) ⦃ r => r.val = termsBytes p ∧ r.val ≤ 4000 ⦄ := by
    unfold termsBytes
    split <;> rename_i c
    · rw [if_pos (hb.1 c)]; step*
    · rw [if_neg (mt hb.2 c)]; exact spec_mono (term_bytes_on p hp) fun r hr => ⟨hr, by omega⟩
  refine spec_bind h fun t ⟨ht, _⟩ => spec_bind (bundles_val hp.toTabled) fun n ⟨hn, _⟩ => ?_
  refine spec_bind (bytes_spec w n 23#usize (by omega) (by simp)) fun m hm => ?_
  have hm : m.val = (n.val * 23 + 7) / 8 := hm
  step as ⟨r, hr⟩
  rw [hr, ht, hm, hn, bodyBytes]
@[step] theorem term_bytes_spec (p : Profile) (hp : Listed p) : garble.term_bytes p ⦃ r => r.val = 4 + 5 * 33 * (p.f.val + 1) ⦄ :=
  hp.late ▸ term_bytes_on p hp.served
@[step] theorem body_bytes_spec (p : Profile) (w : Words64) (hp : Listed p) : view.body_bytes p ⦃ r => r.val = bodyBytes p ⦄ := body_bytes_on p w hp.served
@[step] theorem attempt_spec (x : view.Name) (w : Slice U8) :
    view.attempt x w ⦃ r => bytes r.val = attemptDigest (ident x) (bytes w.val) ⦄ := by
  simp only [view.attempt, lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, attemptDigest, ident, ← two_bytes]
  simp [joined, Rust.parts]
theorem list_loop_spec (g : Group) (l : Slice (Digest × view.Name)) (all : alloc.vec.Vec U8) (w : Words64)
    (hl : l.val.length < 2 ^ 32) (ha : all.val.length < 2 ^ 32) : view.list_loop ⟨0#usize, l.len⟩ g l all ⦃ g' r => g' = g ∧ bytes r.val =
      bytes all.val ++ (l.val.map fun x => (bytes x.1.val, ident x.2)).flatMap fun x => x.1 ++ if Three g.profile then nameBytes 64 x.2 else [] ⦄ := by
  have := most w
  unfold view.list_loop
  refine index_loop _ (fun i (o : alloc.vec.Vec U8) => o.val.length ≤ all.val.length + 130 * i ∧ bytes o.val = bytes all.val ++
    ((l.val.map fun x => (bytes x.1.val, ident x.2)).take i).flatMap fun x => x.1 ++ if Three g.profile then nameBytes 64 x.2 else [])
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < l.val.length := by simpa using hi
    simp only [view.list_loop.body, e, bind_tc_ok]
    step as ⟨a, n, hx⟩
    simp only [lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun o1 ho1 => spec_bind (is_three g.profile) fun b hb => ?_
    have t : ∀ c : Bytes, bytes o1.val ++ c = bytes o.val ++ (bytes a.val ++ c) := fun c => by simp [ho1]
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.flatMap_append, ← List.append_assoc, ← h2]
    simp only [List.getElem_map, ← hx, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split <;> rename_i c
    · rw [if_pos (hb.1 c)]
      step as ⟨a', n', hy⟩
      obtain ⟨-, rfl⟩ : a' = a ∧ n' = n := by simpa [← hx] using hy
      refine spec_bind (name_put_spec n' 64#usize o1 w (by simp) (by simp [ho1]; omega)) fun o2 ⟨h3, h4⟩ => ?_
      exact (spec_ok _).2 ⟨_, rfl, by simp [ho1] at h4; omega, by rw [h3, t]; rfl⟩
    · rw [if_neg (mt hb.2 c)]
      exact (spec_ok _).2 ⟨_, rfl, by simp [ho1]; omega, by rw [← t]; simp⟩
  · rintro it it' o e ⟨-, h2⟩
    simp only [view.list_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [h2, List.take_of_length_le (by simp)]⟩
@[step] theorem list_spec (g : Group) (S : U32) (μ : Digest) (coin : view.Name) (l : Slice (Digest × view.Name)) (w : Words64)
    (hl : l.val.length < 2 ^ 32) : view.list g S μ coin l ⦃ r =>
    bytes r.val = listDigest g S.val (bytes μ.val) (ident coin) (l.val.map fun x => (bytes x.1.val, ident x.2)) ⦄ := by
  have := most w
  unfold view.list
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  refine spec_bind (name_put_spec coin 64#usize _ w (by simp) (by simp)) fun o ⟨h1, h2⟩ => ?_
  simp only [lift, bind_tc_ok]
  have h2 : o.val.length = 66 := by simpa using h2
  step as ⟨o2, h3⟩
  refine spec_bind (list_loop_spec g l o2 w hl (by simp [h3, h2])) ?_
  rintro ⟨g', o3⟩ ⟨rfl, h4⟩
  simp only [uncurry_apply_pair]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  have e : [byte (UScalar.cast .U8 l.len)] = le 1 l.val.length := by simpa using low_byte l.len
  have e1 : bytes o.val = nameBytes 64 (ident coin) := by simpa using h1
  have e2 : bytes o2.val = nameBytes 64 (ident coin) ++ le 1 l.val.length := by rw [h3, bytes_append, e1, ← e]; rfl
  rw [e2] at h4
  rw [hr, listDigest, List.length_map, ← u32_to_le, List.append_assoc _ (nameBytes _ _), List.append_assoc _ (nameBytes _ _ ++ _), ← h4]
  simp [joined, Rust.parts]
/-- challenge on any value. -/
theorem challenge_bytes (r : moulin_core.pick.Pick) (out : alloc.vec.Vec U8) (w : Words64) (ho : out.val.length < 2 ^ 60) :
    view.challenge r out ⦃ v => bytes v.val = bytes out.val ++ bytes r.ctilde.val ++ le 4 r.offset.val ∧ v.val.length = out.val.length + 52 ⦄ := by
  have := most w
  simp only [view.challenge, lift, bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o h => spec_mono (extend_spec _ _ (by simp [h]; omega)) fun v hv => ?_
  refine ⟨?_, by simp [hv, h]⟩
  rw [hv, h, bytes_append, bytes_append, to_slice_val, to_slice_val, four_bytes]
theorem challenge_spec (r : moulin_core.pick.Pick) (x : Chosen) (out : alloc.vec.Vec U8) (w : Words64) (h : IsPick r x) (ho : out.val.length < 2 ^ 60) :
    view.challenge r out ⦃ v => bytes v.val = bytes out.val ++ challengeBytes x.pick ∧ v.val.length = out.val.length + 52 ⦄ :=
  spec_mono (challenge_bytes r out w ho) fun v hv => ⟨by rw [hv.1, challengeBytes, h.1, h.2.2.1, List.append_assoc], hv.2⟩
@[step] theorem step_spec (d : Digest) (i : Usize) (a b : Slice U8) :
    view.step d i a b ⦃ r => bytes r.val = stepDigest (bytes d.val) i.val (bytes a.val) (bytes b.val) ⦄ := by
  simp only [view.step, lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, stepDigest, ← low_byte]
  simp [joined, Rust.parts]
@[step] theorem chain_start_spec (d : Digest) (j : Usize) (a : Slice U8) :
    view.chain d j a ⦃ r => bytes r.val = chainStart (bytes d.val) j.val (bytes a.val) ⦄ := by
  simp only [view.chain, lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, chainStart, ← low_byte]
  simp [joined, Rust.parts]
@[step] theorem kept_spec (ch : Digest) (a : Slice U8) : view.kept ch a ⦃ r => bytes r.val = chainKept (bytes ch.val) (bytes a.val) ⦄ := by
  simp only [view.kept, lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, chainKept]
  simp [joined, Rust.parts]
@[step] theorem rejected_spec (ch : Digest) (a : Slice U8) :
    view.rejected ch a ⦃ r => bytes r.val = chainRejected (bytes ch.val) (bytes a.val) ⦄ := by
  simp only [view.rejected, lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, chainRejected]
  simp [joined, Rust.parts]
@[step] theorem xor_spec (b pad : Slice U8) (h : b.val.length ≤ pad.val.length) :
    view.xor b pad ⦃ r => bytes r.val = xorBytes (bytes b.val) (bytes pad.val) ∧ r.val.length = b.val.length ⦄ := by
  unfold view.xor view.xor_loop
  refine index_loop _ (fun i (o : Slice U8) => o.val.length = b.val.length ∧ ∀ k < b.val.length,
    (o.val[k]!).val = if k < i then (b.val[k]!).val ^^^ (pad.val[k]!).val else (b.val[k]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < b.val.length := by simpa using hi
    simp only [view.xor_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, by simp [ho', h1], fun k hk => ?_⟩
    by_cases c : k = i.val
    · have := h2 k hk
      rw [if_neg (by omega)] at this
      subst c
      rw [if_pos (by omega), ← this, ho', getElem!_pos o.val _ (by omega), getElem!_pos pad.val _ (by omega), ← hx, ← hy]
      simp [h1, hi, hz]
    · rw [if_congr (show k < i.val + 1 ↔ k < i.val by omega) rfl rfl, ← h2 k hk, ho']
      simp [List.getElem?_set_ne (Ne.symm c)]
  · rintro it it' o e ⟨h1, h2⟩
    simp only [view.xor_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [xorBytes, h1, h]) fun k a c => ?_, h1⟩
    have hk : k < b.val.length := by simpa [h1] using a
    have := h2 k hk
    rw [if_pos (by simpa using hk), getElem!_pos o.val _ (by omega), getElem!_pos b.val _ hk, getElem!_pos pad.val _ (by omega)] at this
    refine Fin.ext ?_
    simp only [xorBytes, bytes, List.getElem_map, List.getElem_zipWith, byte_val, Fin.val_ofNat, ← this]
    exact (Nat.mod_eq_of_lt (by scalar_tac)).symm
theorem cover_spec (s : String) (parts : Slice (Slice U8)) (b : Slice U8) (h : Label s) :
    view.cover (toStr s) parts b ⦃ r => bytes r.val = under (oracle s (joined parts)) (bytes b.val) ∧ r.val.length = b.val.length ⦄ := by
  unfold view.cover
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 b.len rfl as ⟨v, _, lv⟩
  have lv : v.val.length = b.val.length := by simpa using lv
  have lv' : v.slice.val.length = b.val.length := lv
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (oracle_spec s parts h) fun st hs => ?_
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, bind_tc_ok,
    alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (Refine.Mldsa.squeeze_spec st _ hs) ?_
  rintro ⟨u, y⟩ ⟨h1, h2, -⟩
  simp only [uncurry_apply_pair]
  refine spec_mono (xor_spec b _ (by simp at h1 ⊢; omega)) fun r hr => ⟨?_, hr.2⟩
  rw [hr.1, under, bytes_length, ← lv']
  simpa using congrArg (xorBytes (bytes b.val)) h2
@[step] theorem lock_spec (d : Digest) (i j : Usize) (a b : Slice U8) :
    view.lock d i j a b ⦃ r => bytes r.val = locked (bytes d.val) i.val j.val (bytes a.val) (bytes b.val) ∧ r.val.length = b.val.length ⦄ := by
  simp only [view.lock, lift, bind_tc_ok]
  refine spec_mono (cover_spec _ _ _ (by constructor <;> decide +kernel)) fun r hr => ⟨?_, hr.2⟩
  rw [hr.1, locked, ← low_byte, ← low_byte]
  simp [joined, Rust.parts]
@[step] theorem wrap_spec (d : Digest) (i : Usize) (ch : Digest) (b : Slice U8) :
    view.wrap d i ch b ⦃ r => bytes r.val = wrapped (bytes d.val) i.val (bytes ch.val) (bytes b.val) ∧ r.val.length = b.val.length ⦄ := by
  simp only [view.wrap, lift, bind_tc_ok]
  refine spec_mono (cover_spec _ _ _ (by constructor <;> decide +kernel)) fun r hr => ⟨?_, hr.2⟩
  rw [hr.1, wrapped, ← low_byte]
  simp [joined, Rust.parts]
theorem head_bytes_on (p : Profile) (w : Words64) (hp : Served p) (z : Usize) (hz : z.val ≤ 8) : view.head_bytes p z ⦃ r => r.val = termsBytes p + z.val ⦄ := by
  have := sizes hp
  have := usize_big
  have : termsBytes p ≤ 4000 := by unfold termsBytes; split <;> omega
  unfold view.head_bytes
  refine spec_bind (body_bytes_on p w hp) fun b hb => spec_bind (bundles_val hp.toTabled) fun n ⟨hn, _⟩ => ?_
  refine spec_bind (bytes_spec w n 23#usize (by omega) (by simp)) fun m hm => ?_
  have hm : m.val = (n.val * 23 + 7) / 8 := hm
  rw [bodyBytes, ← hn] at hb
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  omega
@[step] theorem formed_spec (p : Profile) (d : Digest) (index : Bool) : view.formed p d index ⦃ r => bytes r.val = withForm p (bytes d.val) index ⦄ := by
  unfold view.formed withForm
  rw [pulls_index, bind_tc_ok]
  by_cases c : Pulls p 4 <;> simp only [c, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, spec_ok, lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr]
  cases index <;> simp [joined, Rust.parts, le] <;> rfl
theorem sealed_lock_spec (w : Words64) (on : Bool) (kit : view.Name) (d : Digest) (i j : Usize) (a b : Slice U8) (ha : a.val.length < 2 ^ 32) :
    sealed.lock (on, kit) d (i, j) a b ⦃ r =>
      bytes r.val = locked (bytes d.val) i.val j.val (lockKey on (ident kit) (bytes a.val)) (bytes b.val) ∧ r.val.length = b.val.length ⦄ := by
  have := most w
  simp only [sealed.lock, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    bind_tc_ok, uncurry_apply_pair]
  cases on <;> simp only [Bool.false_eq_true, if_true, if_false, bind_tc_ok, bind_assoc, lockKey]
  · refine spec_bind (extend_spec _ _ (by simp)) fun v hv => spec_mono (lock_spec ..) fun r hr => ?_
    simpa [hv] using hr
  · refine spec_bind (name_put_spec kit 64#usize _ w (by simp) (by simp)) fun o ⟨h1, h2⟩ => ?_
    refine spec_bind (extend_spec _ _ (by simp at h2; omega)) fun v hv => spec_mono (lock_spec ..) fun r hr => ?_
    simpa [hv, h1] using hr
@[step] theorem tag_spec (key : Array U8 32#usize) (kid d : Digest) (j l : Usize) :
    sealed.tag key kid d j l ⦃ r => elK r = tagOf (bytes key.val) (bytes kid.val) (bytes d.val) j.val l.val ⦄ := by
  simp only [sealed.tag, lift, bind_tc_ok]
  refine spec_bind (prf_spec _ _ _ (by constructor <;> decide +kernel)) fun s hs => spec_bind (drawK_spec s hs) ?_
  rintro ⟨x, y⟩ ⟨h, -⟩
  rw [uncurry_apply_pair, spec_ok, h, tagOf, ← low_byte, ← low_byte]
  simp [joined, Rust.parts]

end Refine.Frazil.Proof

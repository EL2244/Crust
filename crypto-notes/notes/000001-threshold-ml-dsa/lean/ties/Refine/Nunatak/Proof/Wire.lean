import Refine.Nunatak.Proof.Pack
/-! # The sizes, the transcript, the MAC and the tests of shape -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open nunatak

theorem usize_room : 2 ^ 32 - 1 ≤ Usize.max := by
  have := Usize.max_def; cases System.Platform.numBits_eq <;> simp_all [Usize.numBits]

theorem nonce_len : params.NONCE_LEN.val = 1280 := by simp [global_simps]
theorem commit_len : params.COMMIT_LEN.val = 1536 := by simp [global_simps]
theorem wide_val : online.WIDE.val = 23 := by simp [global_simps]
theorem nibble_val : online.NIBBLE.val = 4 := by simp [global_simps]
theorem dither_bits : online.DITHER_BITS.val = 3 := by simp [global_simps]
theorem mask_bits : online.MASK_BITS.val = 9 := by simp [global_simps]
theorem early_bits : params.EARLY_BITS.val = 16 := by simp [global_simps]
theorem late_bits : params.LATE_BITS.val = 7 := by simp [global_simps]
theorem mac_bytes : online.MAC_BYTES.val = 32 := by simp [global_simps]
theorem field_bytes_val : tags.FIELD_BYTES.val = 32 := by simp [global_simps]
theorem key_tags_val : tags.KEY_TAGS.val = 256 := by simp [global_simps]
theorem ring_q : mldsa.ring.Q.val = q := by unfold mldsa.ring.Q; rfl

@[simp] theorem capacity_val {T : Type} (n : Usize) : (alloc.vec.Vec.with_capacity T n).val = [] := rfl

section Sizes
attribute [local simp] nonce_len commit_len wide_val nibble_val dither_bits mask_bits early_bits late_bits mac_bytes
  field_bytes_val
@[step] theorem eta_bytes_spec : online.ETA_BYTES ⦃ r => r.val = 768 ⦄ := by
  unfold online.ETA_BYTES; have := usize_room; step*; all_goals simp_all; all_goals omega
@[step] theorem nonce_bytes_spec : online.NONCE_BYTES ⦃ r => r.val = 3680 ⦄ := by
  unfold online.NONCE_BYTES; have := usize_room; step*; all_goals simp_all; all_goals omega
@[step] theorem commit_bytes_spec : online.COMMIT_BYTES ⦃ r => r.val = 4416 ⦄ := by
  unfold online.COMMIT_BYTES; have := usize_room; step*; all_goals simp_all; all_goals omega
@[step] theorem top_bytes_spec : online.TOP_BYTES ⦃ r => r.val = 3072 ⦄ := by
  unfold online.TOP_BYTES; have := usize_room; step*; all_goals simp_all; all_goals omega
@[step] theorem low_bytes_spec : online.LOW_BYTES ⦃ r => r.val = 1344 ⦄ := by
  unfold online.LOW_BYTES; have := usize_room; step*; all_goals simp_all; all_goals omega
@[step] theorem dither_bytes_spec : online.DITHER_BYTES ⦃ r => r.val = 480 ⦄ := by
  unfold online.DITHER_BYTES; have := usize_room; step*; all_goals simp_all; all_goals omega
@[step] theorem mask_bytes_spec : online.MASK_BYTES ⦃ r => r.val = 1440 ⦄ := by
  unfold online.MASK_BYTES; have := usize_room; step*; all_goals simp_all; all_goals omega
@[step] theorem tag_bytes_spec : tags.TAG_BYTES ⦃ r => r.val = 27 ⦄ := by
  unfold tags.TAG_BYTES; have := usize_room
  have : params.TAG_ROWS.val = 9 := by simp [global_simps]
  step*
@[step] theorem last_top_spec : online.LAST_TOP ⦃ r => r.val = 65472 ⦄ := by
  unfold online.LAST_TOP; have := ring_q; step* <;> simp_all [q]
@[step] theorem message1_spec : online.MESSAGE_1 ⦃ r => r.val = 832 ⦄ := by
  unfold online.MESSAGE_1; have := usize_room; step*; all_goals simp_all; all_goals omega
@[step] theorem message2_spec : online.MESSAGE_2 ⦃ r => r.val = 3904 ⦄ := by
  unfold online.MESSAGE_2; have := usize_room; step*; all_goals simp_all; all_goals omega
@[step] theorem message3_spec : online.MESSAGE_3 ⦃ r => r.val = 8155 ⦄ := by
  unfold online.MESSAGE_3; have := usize_room; step*; all_goals simp_all; all_goals omega
@[step] theorem release_len_spec : online.RELEASE ⦃ r => r.val = 7004 ⦄ := by
  unfold online.RELEASE; have := usize_room; step*; all_goals simp_all; all_goals omega
@[step] theorem reject_len_spec : online.REJECT ⦃ r => r.val = 33 ⦄ := by
  unfold online.REJECT; have := usize_room; step*; all_goals simp_all; all_goals omega
end Sizes

theorem matches_eq (x : online.Attempt) (k : online.KeyHeld) (b : online.BatchHeld) :
    online.Attempt.matches x k b = ok (decide (Matches x k b)) := by
  unfold online.Attempt.matches Matches
  rw [array_eq, bind_tc_ok, array_eq]
  by_cases h : x.sid = b.sid <;> simp [h]

@[step] theorem transcript_new_spec (sid : Std.Array U8 64#usize) (n : U32) (f : Slice U8) (h : f.val.length < 2 ^ 31) :
    online.Transcript.new sid n f ⦃ t => bytes t.bytes.val = header (bytes sid.val) n.val (bytes f.val) ⦄ := by
  unfold online.Transcript.new online.transcript
  have := usize_room
  have hs : sid.val.length = 64 := by simp
  have h4 : (core.num.U32.to_le_bytes n).val.length = 4 := by simp
  have h8 : ∀ y, (core.num.U64.to_le_bytes y).val.length = 8 := by simp
  simp only [Std.lift, bind_tc_ok]
  iterate 9 step
  step as ⟨t1, h1⟩
  try (case h => simp; omega)
  step as ⟨t2, h2⟩
  try (case h => simp [h1]; omega)
  step as ⟨t3, h3⟩
  try (case h => simp [h1, h2]; omega)
  step as ⟨t4, h4⟩
  try (case h => simp [h1, h2, h3]; omega)
  have e : (UScalar.cast .U64 f.len).val = f.val.length := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  rw [h4, h3, h2, h1]
  simp only [bytes_append, Array.val_to_slice, u32_to_le, u64_to_le, e, capacity_val, bytes_nil, List.nil_append, header,
    bytes_length]

@[step] theorem same_mac_spec (e : Std.Array U8 32#usize) (got : Slice U8) (h : got.val.length = 32) :
    online.same_mac e got ⦃ b => b = true ↔ bytes got.val = bytes e.val ⦄ := by
  unfold online.same_mac online.same_mac_loop
  have he : e.val.length = 32 := by simp
  have key := index_loop (fun x : Span × U8 => online.same_mac_loop.body e got x.1 x.2)
    (fun i d => d.val = 0 ↔ ∀ j < i, e.val[j]! = got.val[j]!) (fun d => d.val = 0 ↔ ∀ j < 32, e.val[j]! = got.val[j]!)
    0#usize online.MAC_BYTES 0#u8 (by simp) (by simp) ?_ ?_
  · step with key as ⟨d, hd⟩
    step as ⟨i, hi⟩
    rw [bytes_inj, hi, decide_eq_true_iff, UScalar.eq_equiv, show (0#u8).val = 0 from rfl, hd]
    refine ⟨fun h' => List.ext_getElem (by omega) fun j h1 h2 => ?_, fun h' j _ => by rw [h']⟩
    have := h' j (by omega)
    rw [getElem!_pos _ j h2, getElem!_pos _ j h1] at this
    exact this.symm
  · intro i it it' d hi en hd
    rw [mac_bytes] at hi
    simp only [online.same_mac_loop.body, en, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, UScalar.val_or, Nat.or_eq_zero_iff, hd, hz, UScalar.val_xor, Nat.xor_eq_zero_iff, Nat.forall_lt_succ_right,
      ← UScalar.eq_equiv, hx, hy, getElem!_pos _ i.val (by omega), getElem!_pos _ i.val (by omega)]
  · intro it it' d en hd
    simp only [online.same_mac_loop.body, en, bind_tc_ok]
    exact ⟨_, rfl, by rwa [mac_bytes] at hd⟩

theorem fits_eq (k : online.KeyHeld) (b : online.BatchHeld) (h : online.Held) :
    online.fits k b h = ok (decide (Fits k b h)) := by
  have loop : ∀ o, online.fits_loop ⟨0#usize, 2#usize⟩ h o ⦃ r => r = true ↔ o = true ∧ ∀ j < 2,
      (h.xi.val[j]!).val.length = 1280 ∧ (h.dither.val[j]!).val.length = 1280 ∧ (h.mask.val[j]!).val.length = 1280 ∧
      (h.xi2.val[j]!).val.length = 1536 ⦄ := by
    intro o
    unfold online.fits_loop
    refine WP.spec_mono (all_loop _ (fun j => (h.xi.val[j]!).val.length = 1280 ∧ (h.dither.val[j]!).val.length = 1280 ∧
      (h.mask.val[j]!).val.length = 1280 ∧ (h.xi2.val[j]!).val.length = 1536) _ _ o (by simp) ?_ ?_) fun r hr => by simpa using hr
    · intro i it it' x _ hi e
      have hi : i.val < 2 := hi
      have := nonce_len
      have := commit_len
      have g : ∀ {T : Type} [Inhabited T] (a : Std.Array T 2#usize), Array.index_usize a i = ok a.val[i.val]! := by
        intro T _ a
        obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (Array.index_usize_spec a i (by simpa using hi))
        rw [e, hr, getElem!_pos _ _ (by simpa using hi)]
      have n1 : ∀ {T : Type} (v : alloc.vec.Vec T), v.len = params.NONCE_LEN ↔ v.val.length = 1280 := by
        intro T v; rw [UScalar.eq_equiv, nonce_len]; simp
      have n2 : ∀ {T : Type} (v : alloc.vec.Vec T), v.len = params.COMMIT_LEN ↔ v.val.length = 1536 := by
        intro T v; rw [UScalar.eq_equiv, commit_len]; simp
      simp only [online.fits_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      cases x
      · simp
      · simp only [g, bind_tc_ok, n1, n2, if_true]
        generalize h.xi.val[i.val]! = a1, h.dither.val[i.val]! = a2, h.mask.val[i.val]! = a3, h.xi2.val[i.val]! = a4
        clear g
        split_ifs <;> simp [*, em']
    · intro it it' x e
      simp [online.fits_loop.body, e]
  have fin : ∀ o, online.fits_loop ⟨0#usize, 2#usize⟩ h o = ok (o && decide (∀ j < 2,
      (h.xi.val[j]!).val.length = 1280 ∧ (h.dither.val[j]!).val.length = 1280 ∧ (h.mask.val[j]!).val.length = 1280 ∧
      (h.xi2.val[j]!).val.length = 1536)) := by
    intro o
    obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (loop o)
    rw [e]; congr 1; rw [Bool.eq_iff_iff, hr]; simp
  have hs : mldsa.params.Set.Insts.CoreCmpPartialEqSet.eq k.pk.set .MlDsa65 = ok (decide (k.pk.set = .MlDsa65)) := by
    cases k.pk.set <;> simp [mldsa.params.Set.Insts.CoreCmpPartialEqSet.eq, read_discriminant, mldsa.params.Set.read_discriminant]
  unfold online.fits Fits
  simp only [hs, bind_tc_ok, UScalar.eq_equiv, alloc.vec.Vec.len_val, nonce_len, commit_len, key_tags_val]
  clear loop hs
  split_ifs <;> simp_all only [decide_eq_true_eq] <;> simp [fin, *]

section Link
variable [nunatak.Ext] (L : Link) (hL : Macs L.mac)
include hL

theorem hash_mac_spec (key : Std.Array U8 32#usize) (l d : Slice U8) (p : String) (hk : bytes key.val = L.key)
    (hl : bytes l.val = ascii ("nunatak/sign-" ++ p)) : hash.mac key l d ⦃ r => bytes r.val = L.tag p (bytes d.val) ⦄ := by
  refine WP.spec_mono (hL key l d) fun r h => ?_
  rw [h, hk, hl]; rfl

/-- The purpose of message 1, 2, 3 or 4. -/
def Named (s : U8) (p : String) : Prop :=
  s = 1#u8 ∧ p = "1" ∨ s = 2#u8 ∧ p = "2" ∨ s = 3#u8 ∧ p = "3" ∨ s = 4#u8 ∧ p = "4"

theorem mac_spec (key : Std.Array U8 32#usize) (s : U8) (d : Slice U8) (p : String) (hk : bytes key.val = L.key)
    (hs : Named s p) : online.mac key s d ⦃ r => bytes r.val = L.tag p (bytes d.val) ⦄ := by
  unfold online.mac
  have : s.val ≤ 4 := by rcases hs with h | h | h | h <;> simp [h.1]
  step as ⟨i, hi⟩
  step as ⟨l, hl⟩
  step as ⟨t, ht⟩
  refine hash_mac_spec L hL key t d p hk ?_
  have e : i = ⟨BitVec.ofNat 8 (48 + s.val)⟩ := by
    rw [UScalar.eq_equiv, hi]; show _ = (48 + s.val) % 2 ^ 8; simp; omega
  rw [ht, hl, e]
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem send_spec (t : online.Transcript) (key : Std.Array U8 32#usize) (s : U8) (body : alloc.vec.Vec U8) (p : String)
    (hk : bytes key.val = L.key) (hs : Named s p) (hm : t.bytes.val.length + body.val.length + 32 ≤ Usize.max) :
    online.Transcript.send t key s body ⦃ m t' => bytes m.val = L.seal p (bytes t.bytes.val) (bytes body.val) ∧
      bytes t'.bytes.val = bytes t.bytes.val ++ bytes m.val ⦄ := by
  unfold online.Transcript.send
  simp only [Std.lift, bind_tc_ok]
  step as ⟨v, hv⟩
  try (case h => simp; omega)
  step with mac_spec L hL key s _ p hk hs as ⟨a, ha⟩
  have hl : a.val.length = 32 := by simp
  step as ⟨v1, hv1⟩
  try (case h => simp [hv]; omega)
  step as ⟨v2, hv2⟩
  try (case h => simp; omega)
  simp only [deref_val, Array.val_to_slice] at *
  rw [hv1, hv2, bytes_append, bytes_append, ha, hv, bytes_append, List.append_assoc]
  exact ⟨rfl, rfl⟩

theorem take_spec (t : online.Transcript) (key : Std.Array U8 32#usize) (s : U8) (x : Slice U8) (p : String)
    (hk : bytes key.val = L.key) (hs : Named s p) (hx : 32 ≤ x.val.length)
    (hm : t.bytes.val.length + x.val.length ≤ Usize.max) :
    online.Transcript.take t key s x ⦃ b t' => (b = true ↔ L.Sealed p (bytes t.bytes.val) (bytes x.val)) ∧
      bytes t'.bytes.val = bytes t.bytes.val ++ bytes x.val ⦄ := by
  unfold online.Transcript.take
  have := mac_bytes
  step as ⟨n, hn⟩
  step as ⟨s1, hs1⟩
  step as ⟨v, hv⟩
  step with mac_spec L hL key s _ p hk hs as ⟨a, ha⟩
  step as ⟨s2, hs2⟩
  step as ⟨v1, hv1⟩
  step as ⟨s3, hs3⟩
  step as ⟨b, hb⟩
  have hn' : n.val = (bytes x.val).length - 32 := by simp at hn ⊢; omega
  have e1 : s1.val = x.val.take n.val := by rw [hs1]; simp [List.slice]
  rw [hb, ha, hs3, sealed_iff, deref_val, hv1, hv, hs2, e1, List.append_assoc, List.take_append_drop, bytes_append,
    bytes_append, bytes_take, bytes_drop, hn']
  exact ⟨Iff.rfl, rfl⟩
end Link

end Refine.Nunatak

import Refine.MoulinCore.Proof.Sponge.Digest
namespace Refine.MoulinCore.Keccak
open Refine.Moulin
open Rust
open moulin_core (Xof encoded laneInput wordOfFour)
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core_hash Refine.Moulin.Turns
open Common (Bytes)
open Fips204.Keccak
open moulin_core.hash (labelled)

theorem head_spec (n : Slice U8) (hn : n.val.length < 2 ^ 61) {v : alloc.vec.Vec U8} (hv : v.val.length < 2 ^ 61)
    {s : hash.Sponge} (h : Holds s 136 (taken 136 [])) : s.block (Array.make 2#usize [n, v.deref]).to_slice ⦃ s' =>
      Holds s' 136 (taken 136 (bytepad (encodeString (Rust.bytes n.val) ++ encodeString (Rust.bytes v.val)) 136)) ⦄ := by
  refine spec_mono (block_spec rate136 h rfl _ ?_) fun s' h' => ?_
  · simpa [Array.make, alloc.vec.Vec.deref] using ⟨hn, hv⟩
  · rw [encodeString_eq, encodeString_eq, ← encoded_append]
    simpa [Array.make, alloc.vec.Vec.deref, Rust.parts] using h'
/-- A literal of fewer than 2^31 bytes is a name. -/
theorem named_toStr (s : String) (h : (s.toList.flatMap String.utf8EncodeChar).length < 2 ^ 31) : Named (Rust.toStr s) := by
  simp only [Named, Rust.toStr, Slice.from_val, List.length_take, List.length_map]
  omega
theorem labelled_ne (l : Str) : labelled l ≠ [] := by simp [labelled]
theorem cshake_spec (l : Str) (hl : Named l) (p : Slice (Slice U8)) (hp : AllFit p) : hash.cshake l p ⦃ s =>
    Holds s 136 (taken 136 (bytepad (encodeString [] ++ encodeString (labelled l)) 136 ++ encoded (parts p.val))) ⦄ := by
  unfold hash.cshake
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (new_spec 136#usize) fun s h => spec_bind (label_spec l hl) fun v hv =>
    spec_bind (head_spec _ (by simp) hv.2 h) fun s1 h1 => spec_mono (strings_spec rate136 h1 p hp) fun s2 h2 => ?_
  rw [← hv.1]; exact h2
theorem kmac_spec (k : Slice U8) (hk : Fits k.val) (l : Str) (hl : Named l) (p : Slice (Slice U8)) (hp : AllFit p) :
    hash.kmac k l p ⦃ s => Holds s 136 (taken 136 (bytepad (encodeString [0x4B, 0x4D, 0x41, 0x43] ++ encodeString (labelled l)) 136 ++
      (bytepad (encodeString (Rust.bytes k.val)) 136 ++ encoded (parts p.val) ++ [0, 1]))) ⦄ := by
  unfold hash.kmac
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (new_spec 136#usize) fun s h => spec_bind (label_spec l hl) fun v hv =>
    spec_bind (head_spec _ (by simp) hv.2 h) fun s1 h1 =>
    spec_bind (block_spec rate136 h1 (bytepad_length (by decide) _) _ (by simpa [Array.make, Fits] using hk)) fun s2 h2 =>
    spec_bind (strings_spec rate136 h2 p hp) fun s3 h3 => spec_mono (absorb_spec rate136 h3 _) fun s4 h4 => ?_
  simp only [Array.val_to_slice, Array.make, Array.from_val, Rust.parts, List.map_cons, List.map_nil, ← encodeString_eq,
    List.append_assoc, hv.1] at h4 ⊢
  exact h4
theorem owned_strings {s : hash.Sponge} {M : Bytes} (h : Holds s 136 (taken 136 M)) (p : Slice (alloc.vec.Vec U8)) (hp : ∀ x ∈ p.val, Fits x.val) :
    hash.prf_owned_loop ⟨0#usize, Slice.len p⟩ p s ⦃ s' => Holds s' 136 (taken 136 (M ++ encoded (owned p.val))) ⦄ := by
  unfold hash.prf_owned_loop
  refine Moulin.Turns.span_loop _ (fun k s => Holds s 136 (taken 136 (M ++ encoded (owned (p.val.take k))))) _ _ _ _ (Nat.zero_le _)
    (by simpa [owned, moulin_core.encoded_form] using h) (fun i it it' s hi e h => ?_) fun it it' s e h => ?_
  · have hi : i.val < p.val.length := hi
    simp only [hash.prf_owned_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨v, hv⟩
    refine spec_bind (string_spec rate136 h v.deref (by rw [Code.deref_val, hv]; exact hp _ (List.getElem_mem hi)))
      fun s' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, ← hv, owned, List.map_append, encoded_append]
    rwa [Code.deref_val, List.append_assoc] at h'
  · simp only [hash.prf_owned_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using h⟩
theorem cshake_finish {s : hash.Sponge} {N S y : Bytes} (hS : S ≠ [])
    (h : Holds s 136 (taken 136 (bytepad (encodeString N ++ encodeString S) 136 ++ y))) :
    s.finish 4#u8 ⦃ t => Formed t ∧ read t = moulin_core.hash.opened 136#usize (cshake256N N S y) ⦄ :=
  spec_mono (finish_spec rate136 h 136#usize rfl 4#u8 (by decide)) fun t ⟨f, e⟩ => ⟨f, by
    rw [e, cshake256N, if_neg (fun c => hS c.2)]; rfl⟩
theorem shake_code (r : Usize) (hr : Rate r.val) (p : Slice (Slice U8)) :
    hash.shake r p ⦃ t => Formed t ∧ read t = moulin_core.hash.opened r (sponge r.val 0x1F (parts p.val).flatten) ⦄ := by
  unfold hash.shake
  exact spec_bind (new_spec r) fun s h => spec_bind (all_from hr p _ 0#usize (Nat.zero_add _) h) fun s1 h1 =>
    finish_spec hr h1 r rfl 31#u8 (by decide)

/-- The streams are cSHAKE256, KMACXOF256 and the two SHAKE functions on their inputs. -/
theorem streams (X : moulin_core.Ext) : Streams X := by
  refine ⟨fun l p hl hp hX => ?_, fun k l p hk hl hp hX => ?_, fun k l p hk hl hp hX => ?_, fun k l p hk hl hp hX => ?_, fun new hedge calls h1 h2 hX => ?_,
    fun r p hr hX => ?_, fun r p hr hX => ?_, fun s hs => ?_⟩
  · unfold Gives hash.g
    refine spec_bind (cshake_spec l hl p hp) fun s h => spec_mono (cshake_finish (labelled_ne l) h) fun t ⟨f, e⟩ => ⟨f, ?_⟩
    rw [e, moulin_core.hash.g, hX, cshake256]
  · unfold Gives hash.g_under hash.under hash.keyed hash.cshake_under
    simp only [Bool.false_eq_true, if_false, Std.lift, bind_tc_ok, bind_assoc]
    refine spec_bind (cshake_spec l hl _ (by simpa [AllFit, Array.make] using hk)) fun s h =>
      spec_bind (strings_spec rate136 h p hp) fun s1 h1 => ?_
    rw [List.append_assoc, ← encoded_append] at h1
    refine spec_mono (cshake_finish (labelled_ne l) h1) fun t ⟨f, e⟩ => ⟨f, ?_⟩
    rw [e, moulin_core.hash.g_under, hX, cshake256]
    simp [Array.make, Rust.parts]
  · unfold Gives hash.prf hash.under hash.keyed
    simp only [if_true]
    refine spec_bind (kmac_spec k hk l hl p hp) fun s h => spec_mono (cshake_finish (labelled_ne l) h) fun t ⟨f, e⟩ => ⟨f, ?_⟩
    rw [e, moulin_core.hash.prf, hX, kmacXof256, show rightEncode 0 = [0, 1] by rewrite [Fips204.Keccak.rightEncode_fun]; decide +kernel]
  · unfold Gives hash.prf_owned
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (new_spec 136#usize) fun s h => spec_bind (label_spec l hl) fun v hv =>
      spec_bind (head_spec _ (by simp) hv.2 h) fun s1 h1 =>
      spec_bind (block_spec rate136 h1 (bytepad_length (by decide) _) _ (by simpa [Array.make, Fits] using hk)) fun s2 h2 =>
      spec_bind (owned_strings h2 p hp) fun s3 h3 => spec_bind (absorb_spec rate136 h3 _) fun s4 h4 => ?_
    simp only [Array.val_to_slice, Array.make, Array.from_val, Rust.parts, List.map_cons, List.map_nil, ← encodeString_eq,
      List.append_assoc, hv.1] at h4
    refine spec_mono (cshake_finish (N := [0x4B, 0x4D, 0x41, 0x43]) (labelled_ne l) h4) fun t ⟨f, e⟩ => ⟨f, ?_⟩
    rw [e, moulin_core.hash.prf_owned, hX, kmacXof256, show rightEncode 0 = [0, 1] by rewrite [Fips204.Keccak.rightEncode_fun]; decide +kernel, List.append_assoc]; rfl
  · unfold Gives hash.seeded labels.SEED
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (cshake_spec _ (named_toStr _ (by decide)) _ ?_) fun s h =>
      spec_mono (cshake_finish (labelled_ne _) h) fun t ⟨f, e⟩ => ⟨f, ?_⟩
    · simpa [AllFit, Array.make, Fits] using ⟨h1, h2⟩
    · rw [e, moulin_core.hash.seeded, hX, cshake256, ← Rust.u64_to_le]
      simp only [Array.val_to_slice, Array.make, Array.from_val, Rust.parts, List.map_cons, List.map_nil]
  · refine spec_mono (shake_code r (hr ▸ rate136) p) fun t ⟨f, e⟩ => ⟨f, ?_⟩
    rw [e, moulin_core.hash.shake, if_pos hr, hX, hr, shake256]
  · refine spec_mono (shake_code r (by rw [hr]; unfold Rate; decide) p) fun t ⟨f, e⟩ => ⟨f, ?_⟩
    rw [e, moulin_core.hash.shake, if_neg (by omega), if_pos hr, hX, hr, shake128]
  · refine spec_mono (refill_code hs) fun t ⟨f, a, a', b, c⟩ => ⟨f, congrArg ok ?_⟩
    unfold read
    congr 1
    · rw [b, a']
    · exact alloc.vec.Vec.ext _ _ (Rust.bytes_inj.1 (by rw [c]; simp))
    · exact UScalar.eq_of_val_eq a.symm
end Refine.MoulinCore.Keccak

import Refine.MoulinMajorityFull.Proof.SpongeDigest
open _root_.Rust MoulinMajority
open moulin_majority_full
namespace Refine.MoulinMajorityFull.Keccak
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full_hash Refine.MoulinMajorityFull.Turns
open Common (Bytes)
open Refine.MoulinMajorityFull.Keccak.Spec hiding State leftEncode
open moulin_majority_full.hash (labelled)

theorem head_spec (n : Slice U8) (hn : n.val.length < 2 ^ 61) {v : alloc.vec.Vec U8} (hv : v.val.length < 2 ^ 61)
    {s : moulin_majority_full_hash.hash.Sponge} (h : Holds s 136 (taken 136 [])) : s.block (Array.make 2#usize [n, v.deref]).to_slice ⦃ s' =>
      Holds s' 136 (taken 136 (bytepad (encodeString (bytes n.val) ++ encodeString (bytes v.val)) 136)) ⦄ := by
  refine spec_mono (block_spec rate136 h rfl _ ?_) fun s' h' => ?_
  · simpa [Array.make, alloc.vec.Vec.deref] using ⟨hn, hv⟩
  · rw [encodeString_eq, encodeString_eq, ← Code.encode_append]
    simpa [Array.make, alloc.vec.Vec.deref, parts] using h'
theorem labelled_ne (l : Str) : labelled l ≠ [] := by simp [labelled, text]
theorem cshake_spec (l : Str) (hl : Named l) (p : Slice (Slice U8)) (hp : AllFit p) : hash.cshake l p ⦃ s =>
    Holds s 136 (taken 136 (bytepad (encodeString [] ++ encodeString (labelled l)) 136 ++ encode (parts p.val))) ⦄ := by
  unfold hash.cshake
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (new_spec 136#usize) fun s h => spec_bind (label_spec l hl) fun v hv =>
    spec_bind (head_spec _ (by simp) hv.2 h) fun s1 h1 => spec_mono (strings_spec rate136 h1 p hp) fun s2 h2 => ?_
  rw [← hv.1]; exact h2
theorem kmac_spec (k : Slice U8) (hk : Fits k.val) (l : Str) (hl : Named l) (p : Slice (Slice U8)) (hp : AllFit p) :
    hash.kmac k l p ⦃ s => Holds s 136 (taken 136 (bytepad (encodeString (text "KMAC") ++ encodeString (labelled l)) 136 ++
      (bytepad (encodeString (bytes k.val)) 136 ++ encode (parts p.val) ++ [0, 1]))) ⦄ := by
  unfold hash.kmac
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (new_spec 136#usize) fun s h => spec_bind (label_spec l hl) fun v hv =>
    spec_bind (head_spec _ (by simp) hv.2 h) fun s1 h1 =>
    spec_bind (block_spec rate136 h1 (bytepad_length (by decide) _) _ (by simpa [Array.make, Fits] using hk)) fun s2 h2 =>
    spec_bind (strings_spec rate136 h2 p hp) fun s3 h3 => spec_mono (absorb_spec rate136 h3 _) fun s4 h4 => ?_
  simp only [Array.val_to_slice, Array.make, Array.from_val, parts, List.map_cons, List.map_nil, ← encodeString_eq,
    List.append_assoc, hv.1] at h4 ⊢
  exact h4
theorem cshake_finish {s : moulin_majority_full_hash.hash.Sponge} {N S y : Bytes} (hS : S ≠ [])
    (h : Holds s 136 (taken 136 (bytepad (encodeString N ++ encodeString S) 136 ++ y))) :
    s.finish 4#u8 ⦃ t => Formed t ∧ read t = hash.opened 136#usize (cshake256 N S y) ⦄ :=
  spec_mono (finish_spec rate136 h 136#usize rfl 4#u8 (by decide)) fun t ⟨f, e⟩ => ⟨f, by
    rw [e, cshake256, if_neg (fun c => hS c.2)]; rfl⟩
theorem shake_code (r : Usize) (hr : Rate r.val) (p : Slice (Slice U8)) :
    moulin_majority_full_hash.hash.shake r p ⦃ t => Formed t ∧ read t = hash.opened r (sponge r.val 0x1F (parts p.val).flatten) ⦄ := by
  unfold moulin_majority_full_hash.hash.shake
  exact spec_bind (new_spec r) fun s h => spec_bind (all_from hr p _ 0#usize (Nat.zero_add _) h) fun s1 h1 =>
    finish_spec hr h1 r rfl 31#u8 (by decide)

theorem streams (X : MoulinMajority.Rust.Ext) : Streams X := by
  have gx : ∀ {s y}, GAt X.toTables s y → X.calls.g s y = cshake256 [] s y := fun h => X.calls.g_eq ▸ h
  have px : ∀ {k s y}, PrfAt X.toTables k s y → X.calls.prf k s y = kmacxof256 k y s := fun h => X.calls.prf_eq ▸ h
  refine ⟨fun l p hl hp hX => ?_, fun k l p hk hl hp hX => ?_, fun k l p hk hl hp hX => ?_, fun r p hr hX => ?_,
    fun r p hr hX => ?_, fun s hs => ?_⟩
  · unfold Gives moulin_majority_full_hash.hash.g
    refine spec_bind (cshake_spec l hl p hp) fun s h => spec_mono (cshake_finish (labelled_ne l) h) fun t ⟨f, e⟩ => ⟨f, ?_⟩
    rw [e, moulin_majority_full.hash.g, gx hX]
  · unfold Gives moulin_majority_full_hash.hash.g_under hash.under hash.keyed hash.cshake_under
    simp only [Bool.false_eq_true, if_false, Std.lift, bind_tc_ok, bind_assoc]
    refine spec_bind (cshake_spec l hl _ (by simpa [AllFit, Array.make] using hk)) fun s h =>
      spec_bind (strings_spec rate136 h p hp) fun s1 h1 => ?_
    rw [List.append_assoc, ← Code.encode_append] at h1
    refine spec_mono (cshake_finish (labelled_ne l) h1) fun t ⟨f, e⟩ => ⟨f, ?_⟩
    rw [e, moulin_majority_full.hash.g_under, gx hX]
    simp [Array.make, parts]
  · unfold Gives moulin_majority_full_hash.hash.prf hash.under hash.keyed
    simp only [if_true]
    refine spec_bind (kmac_spec k hk l hl p hp) fun s h => spec_mono (cshake_finish (labelled_ne l) h) fun t ⟨f, e⟩ => ⟨f, ?_⟩
    rw [e, moulin_majority_full.hash.prf, px hX, kmacxof256]
  · refine spec_mono (shake_code r (hr ▸ rate136) p) fun t ⟨f, e⟩ => ⟨f, ?_⟩
    rw [e, moulin_majority_full.hash.shake, if_pos hr, X.calls.shake256_eq, hX, hr, shake256]
  · refine spec_mono (shake_code r (by rw [hr]; unfold Rate; decide) p) fun t ⟨f, e⟩ => ⟨f, ?_⟩
    rw [e, moulin_majority_full.hash.shake, if_neg (by omega), if_pos hr, X.calls.shake128_eq, hX, hr, shake128]
  · refine spec_mono (refill_code hs) fun t ⟨f, a, a', b, c⟩ => ⟨f, congrArg ok ?_⟩
    unfold read
    congr 1
    · rw [b, a']
    · exact alloc.vec.Vec.ext _ _ (bytes_inj.1 (by rw [c]; simp))
    · exact UScalar.eq_of_val_eq a.symm
end Refine.MoulinMajorityFull.Keccak

import Sylvanite.Gen.Transcript
import Sylvanite.Proof.Impl.Shake
import Sylvanite.Proof.Impl.Xof
import Sylvanite.Proof.Math.Hash
/-! The transcript helpers hash the queries of `Spec.Hash`. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Transcript
open Fips202 Hash Keccak Hashing
open Shake (cast_up cast_down wordsV_getD)
variable {𝒪 : List Byte → Block} [Hashing 𝒪]

/-- The transcript has absorbed the tag and the fields `fs`. -/
def Holds (t : transcript.Transcript) (tag : Word) (fs : List (List Byte)) : Prop :=
  Absorbing t.h (frame tag fs)

theorem frame_snoc (tag : Word) (fs : List (List Byte)) (f : List Byte) :
    frame tag (fs ++ [f]) = frame tag fs ++ bytesOfLane (BitVec.ofNat 64 f.length) ++ f := by
  simp [frame]

theorem ofFn_digestV (d : Array U64 num(digestWords)#usize) : List.ofFn (digestV d) = wordsV d.val := by
  apply List.ext_getElem (by simp [wordsV])
  intro i h1 h2
  have hi : i < d.val.length := by simpa [wordsV] using h2
  simp only [List.getElem_ofFn, digestV, wordsV, List.getElem_map]
  rw [getElem!_pos d.val i hi]

@[step] theorem new_spec (tag : U64) : transcript.Transcript.new tag ⦃ t => Holds t tag.bv [] ⦄ := by
  unfold transcript.Transcript.new
  step with Hashing.new_spec as ⟨h, hh⟩
  step with absorb_word_spec _ _ _ hh as ⟨h1, hh1⟩
  simpa [Holds, frame] using hh1

theorem field_spec (t : transcript.Transcript) (tag : Word) (fs : List (List Byte)) (data : Slice U8)
    (ht : Holds t tag fs) : t.field data ⦃ t' => Holds t' tag (fs ++ [bytesV data.val]) ⦄ := by
  unfold transcript.Transcript.field
  simp only [lift, bind_tc_ok]
  step with absorb_word_spec _ _ _ ht as ⟨h1, hh1⟩
  step with absorb_spec _ _ _ hh1 as ⟨h2, hh2⟩
  have e : U64.bv (UScalar.cast .U64 (Slice.len data)) = BitVec.ofNat 64 (bytesV data.val).length := by
    apply BitVec.eq_of_toNat_eq
    simp [bytesV]
  rw [Holds, frame_snoc, ← e]
  exact hh2

theorem field_digest_spec (t : transcript.Transcript) (tag : Word) (fs : List (List Byte))
    (d : Array U64 num(digestWords)#usize) (ht : Holds t tag fs) :
    t.field_digest d ⦃ t' => Holds t' tag (fs ++ [bytes (List.ofFn (digestV d))]) ⦄ := by
  unfold transcript.Transcript.field_digest params.DIGEST_BYTES
  rw [show lift (UScalar.cast .U64 num(digestBytes)#usize) = Result.ok num(digestBytes)#u64 from
    congrArg Result.ok (UScalar.eq_of_val_eq (by simp)), bind_tc_ok]
  step with absorb_word_spec _ _ _ ht as ⟨h1, hh1⟩
  generalize hM : frame tag fs ++ bytesOfLane (U64.bv num(digestBytes)#u64) = M at hh1
  have : transcript.Transcript.field_digest_loop h1 d 0#usize ⦃ s =>
      Absorbing s (M ++ bytes (wordsV d.val)) ⦄ := by
    unfold transcript.Transcript.field_digest_loop
    apply loop.spec_decr_nat (fun (p : HashState.State × Usize) => num(digestWords) - p.2.val)
      (fun p => p.2.val ≤ num(digestWords) ∧ Absorbing p.1 (M ++ bytes (wordsV (d.val.take p.2.val))))
    · rintro ⟨g, i⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold transcript.Transcript.field_digest_loop.body params.HW
      split
      · have hi : i.val < d.val.length := by scalar_tac
        step as ⟨x, hx⟩
        step with absorb_word_spec _ _ _ h2 as ⟨g1, hg⟩
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hj, List.take_succ_eq_append_getElem hi, wordsV, List.map_append, bytes_append,
          ← List.append_assoc, ← hx]
        simpa [bytes, wordsV] using hg
      · have : i.val = d.val.length := by scalar_tac
        simp only [WP.spec_ok]
        rwa [this, List.take_length] at h2
    · exact ⟨by simp, by simpa [wordsV, bytes] using hh1⟩
  step with this as ⟨s, hs⟩
  rw [Holds, frame_snoc, length_bytes, List.length_ofFn, ofFn_digestV]
  rw [← hM] at hs
  exact hs

theorem block_spec (t : transcript.Transcript) (tag : Word) (fs : List (List Byte))
    (ht : Holds t tag fs) : t.block ⦃ r => blockV r = hashFn (frame tag fs) ⦄ :=
  Hashing.block_spec _ _ ht

theorem digest_spec (t : transcript.Transcript) (tag : Word) (fs : List (List Byte))
    (ht : Holds t tag fs) : t.digest ⦃ r => digestV r = digest (hashFn (frame tag fs)) ⦄ := by
  unfold transcript.Transcript.digest
  step with (show Hasher.block t.h ⦃ r => _ ⦄ from block_spec _ _ _ ht) as ⟨b, hb⟩
  simp only [lift, bind_tc_ok]
  exact hb ▸ Xof.digest_of_block b

theorem le64_spec (b : Array U8 num(digestBytes)#usize) (o : Usize) (ho : o.val + 8 ≤ num(digestBytes)) :
    transcript.le64 b o ⦃ w => w.bv = laneOfBytes (((bytesV b.val).drop o.val).take 8) ⦄ := by
  unfold transcript.le64 transcript.le64_loop
  apply loop.spec_decr_nat (fun (p : U64 × Usize) => p.2.val)
    (fun p => p.2.val ≤ 8 ∧
      p.1.bv = laneOfBytes (((bytesV b.val).drop (o.val + p.2.val)).take (8 - p.2.val)))
  · rintro ⟨w, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold transcript.le64_loop.body
    split
    · have hi : 0 < i.val := by scalar_tac
      step as ⟨j, hj⟩
      step as ⟨x, _, hx⟩
      step as ⟨k, hk⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step as ⟨v, _, hv⟩
      refine ⟨by omega, ?_, by omega⟩
      have hl : k.val < (bytesV b.val).length := by simp [bytesV]; omega
      rw [← hk, List.drop_eq_getElem_cons hl, show 8 - j.val = 8 - i.val + 1 by omega,
        List.take_succ_cons, laneOfBytes, show k.val + 1 = o.val + i.val by omega, ← h2]
      refine hv.trans (congrArg₂ _ hx ?_)
      rw [hz, hy]
      simp only [bytesV, List.getElem_map]
      exact cast_up _
    · have : i.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      rw [h2, this]; rfl
  · exact ⟨by simp, by simp [laneOfBytes]⟩

@[step] theorem digest_from_bytes_spec (b : Array U8 num(digestBytes)#usize) :
    transcript.digest_from_bytes b ⦃ d => bytes (List.ofFn (digestV d)) = bytesV b.val ⦄ := by
  unfold transcript.digest_from_bytes transcript.digest_from_bytes_loop
  apply loop.spec_decr_nat (fun (p : Array U64 num(digestWords)#usize × Usize) => num(digestWords) - p.2.val)
    (fun p => p.2.val ≤ num(digestWords) ∧ ∀ k < p.2.val, (p.1.val[k]!).bv = wordAt (bytesV b.val) k)
  · rintro ⟨d, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold transcript.digest_from_bytes_loop.body params.HW
    split
    · have hi : i.val < num(digestWords) := by scalar_tac
      step as ⟨o, ho⟩
      step with le64_spec as ⟨w, hw⟩
      step as ⟨a, ha⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, fun k hk => ?_, by omega⟩
      rw [ha, get_set _ _ _ (by simpa)]
      split_ifs with e
      · rw [hw, ho, e]; rfl
      · exact h2 k (by omega)
    · have : i.val = num(digestWords) := by scalar_tac
      simp only [WP.spec_ok]
      have hl : (bytesV b.val).length = num(digestBytes) := by simp [bytesV]
      have e := bytes_wordAt num(digestWords) (bytesV b.val) (by omega)
      rw [List.take_of_length_le (by omega)] at e
      rw [← e]
      congr 2
      funext k
      exact h2 k (by omega)
  · simp

@[step] theorem digest_to_bytes_spec (d : Array U64 num(digestWords)#usize) :
    transcript.digest_to_bytes d ⦃ b => bytesV b.val = bytes (List.ofFn (digestV d)) ⦄ := by
  unfold transcript.digest_to_bytes transcript.digest_to_bytes_loop
  rw [ofFn_digestV]
  apply loop.spec_decr_nat (fun (p : Array U8 num(digestBytes)#usize × Usize) => num(digestBytes) - p.2.val)
    (fun p => p.2.val ≤ num(digestBytes) ∧
      ∀ j < p.2.val, (p.1.val[j]!).bv = (bytesOfState (wordsV d.val)).getD j 0#8)
  · rintro ⟨o, k⟩ ⟨h1, h3⟩
    dsimp only at h1 h3 ⊢
    unfold transcript.digest_to_bytes_loop.body params.DIGEST_BYTES
    split
    · have hi : k.val < num(digestBytes) := by scalar_tac
      step*
      refine ⟨by omega, fun t ht => ?_, by omega⟩
      rw [a_post, Array.set_val_eq]
      by_cases e : t = k.val
      · subst e
        rw [getElem!_pos _ _ (by simpa using hi), List.getElem_set_self, getD_bytesOfState,
          wordsV_getD _ _ (by simp; omega), i6_post]
        rw [i2_post, i4_post, i3_post] at i5_post1
        simp only [i1_post] at i5_post1
        exact (cast_down _).trans (congrArg _ i5_post1)
      · rw [← h3 t (by omega)]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
    · have : k.val = num(digestBytes) := by scalar_tac
      simp only [WP.spec_ok]
      apply ext_getD 0#8 (by simp [bytesV, wordsV])
      intro t ht
      have ht : t < o.val.length := by simpa [bytesV] using ht
      refine Eq.trans ?_ (h3 t (by simp at ht; omega))
      rw [getElem!_pos o.val t ht, getD_of_lt _ (by simpa [bytesV] using ht)]
      simp [bytesV]
  · exact ⟨by simp, by simp⟩

@[step] theorem fs_spec (tag : U64) (h : Array U64 num(digestWords)#usize) (msg : Slice U64) :
    transcript.fs tag h msg ⦃ r =>
      digestV r = Hash.fs hashFn tag.bv (digestV h) (wordsV msg.val) ⦄ := by
  unfold transcript.fs
  simp only [lift, bind_tc_ok]
  apply WP.spec_mono (Xof.hash2_spec _ _ _)
  intro r hr
  rw [hr, Hash.fs, ofFn_digestV, Array.val_to_slice]

end Sylvanite.Impl.Transcript

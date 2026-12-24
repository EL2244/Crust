import Refine.OwnKeysHash.Statement
import Refine.Mldsa.Proof.Keccak
import Refine.OwnKeys.Proof.Pack
noncomputable section
namespace Refine.OwnKeysHash
open Aeneas Aeneas.Std Result Rust Fips204.Keccak own_keys_hash
open Common (Bytes)
open Refine.Mldsa
open Refine.OwnKeys (Value Holds pack Short)

/-- The sponge has taken the label of a use and then the fields. -/
def Fed (x : mldsa.keccak.Xof) (use : String) (fields : List Bytes) : Prop :=
  Took x 136 24 0x04 (cshakeHead [] (ascii ("own-key-timelock/" ++ use)) ++ fields.flatMap encodeString)
theorem sponge_eq (use : String) (fields : List Bytes) : spongeP 136 24 0x04
    (cshakeHead [] (ascii ("own-key-timelock/" ++ use)) ++ fields.flatMap encodeString) = stream use fields :=
  labelled_eq _ _ (by simp [ascii])
theorem start (use : String) (s : Slice U8) (h : bytes s.val = ascii ("own-key-timelock/" ++ use)) (hl : s.val.length < 2 ^ 61) :
    mldsa.keccak.Xof.labelled s ⦃ x => Fed x use [] ⦄ := by
  refine WP.spec_mono (labelled_spec s (fun e => ?_) hl) fun x hx => by simpa [Fed, ← h] using hx
  rw [e] at h; simp [ascii] at h
theorem feed {use fs} (x : mldsa.keccak.Xof) (s : Slice U8) (h : Fed x use fs) (hs : s.val.length < 2 ^ 61) :
    mldsa.keccak.Xof.absorb_string x s ⦃ y => Fed y use (fs ++ [bytes s.val]) ⦄ :=
  WP.spec_mono (absorb_string_spec x s h hs) fun y hy => by simpa [Fed] using hy
theorem feedA {use fs n} (x : mldsa.keccak.Xof) (a : Array U8 n) (h : Fed x use fs) (hs : n.val < 2 ^ 61) :
    mldsa.keccak.Xof.absorb_string x a.to_slice ⦃ y => Fed y use (fs ++ [bytes a.val]) ⦄ := by
  simpa using feed x a.to_slice h (by simpa using hs)
theorem number_spec {use fs} (x : mldsa.keccak.Xof) (n : U64) (h : Fed x use fs) :
    hash.number x n ⦃ y => Fed y use (fs ++ [le 8 n.val]) ⦄ := by
  unfold hash.number
  simp only [lift, bind_tc_ok]
  exact u64_to_le n ▸ feedA x _ h (by simp)
theorem place_spec {use fs} (x : mldsa.keccak.Xof) (d : Array U8 64#usize) (l : Slice U8) (h : Fed x use fs) (hl : Short l) :
    hash.place x d l ⦃ y => Fed y use (fs ++ [bytes d.val, bytes l.val]) ⦄ := by
  unfold hash.place
  simp only [lift, bind_tc_ok]
  step with feedA x d h (by simp) as ⟨y, hy⟩
  simpa using feed y l hy hl
theorem out32 {use fs} (x : mldsa.keccak.Xof) (h : Fed x use fs) :
    mldsa.keccak.Xof.digest32 x ⦃ y => bytes y.val = read (stream use fs) 0 32 ⦄ := sponge_eq use fs ▸ digest32_spec x h
theorem out64 {use fs} (x : mldsa.keccak.Xof) (h : Fed x use fs) :
    mldsa.keccak.Xof.digest64 x ⦃ y => bytes y.val = read (stream use fs) 0 64 ⦄ := sponge_eq use fs ▸ digest64_spec x h
theorem close {use fs} (x : mldsa.keccak.Xof) (h : Fed x use fs) :
    mldsa.keccak.Xof.finish x ⦃ s => Gives s (stream use fs) 0 ⦄ := sponge_eq use fs ▸ finish_spec x h
theorem encode_spec (a : Array U16 21#usize) (v : Value) (h : Holds a v) : field.encode a ⦃ r => bytes r.val = pack v ⦄ :=
  @Refine.OwnKeys.encode_spec (by constructor <;> intros <;> exact fail .panic) a v h
theorem word_spec {f i} (s : mldsa.keccak.Stream) (h : Gives s f i) :
    hash.word s ⦃ w t => bytes w.val = read f i 32 ∧ Gives t f (i + 32) ⦄ := by
  unfold hash.word
  simp only [Array.to_slice_mut, lift, bind_tc_ok]
  step as ⟨t, y, h1, h2, h3⟩
  have : y.val.length = 32 := by simpa using h1
  rw [Array.from_slice_val _ _ this]
  simpa using ⟨h2, h3⟩

theorem digests : Digests := by
  simp only [Digests, Input.stream, Input.parts]
  refine ⟨fun e u he => ?_, fun root cx j => ?_, fun cx j r => ?_, fun cx salt j r => ?_, fun s hs => ?_, fun s hs => ?_,
    fun d l a σ hl ha => ?_⟩
  · unfold hash.context
    simp only [lift, bind_tc_ok]
    refine WP.spec_bind (start "context" _ (by simp; decide) (by simp)) fun x hx => ?_
    step with feed x e hx he as ⟨x, hx⟩
    step with number_spec x u hx as ⟨x, hx⟩
    exact out64 x hx
  · unfold hash.release
    simp only [lift, bind_tc_ok]
    refine WP.spec_bind (start "release" _ (by simp; decide) (by simp)) fun x hx => ?_
    step with feedA x root hx (by simp) as ⟨x, hx⟩
    step with feedA x cx hx (by simp) as ⟨x, hx⟩
    step with number_spec x j hx as ⟨x, hx⟩
    exact out32 x hx
  · unfold hash.announce
    simp only [lift, bind_tc_ok]
    refine WP.spec_bind (start "announce" _ (by simp; decide) (by simp)) fun x hx => ?_
    step with feedA x cx hx (by simp) as ⟨x, hx⟩
    step with number_spec x j hx as ⟨x, hx⟩
    step with feedA x r hx (by simp) as ⟨x, hx⟩
    exact out32 x hx
  · unfold hash.seed
    simp only [lift, bind_tc_ok]
    refine WP.spec_bind (start "seed" _ (by simp; decide) (by simp)) fun x hx => ?_
    step with feedA x cx hx (by simp) as ⟨x, hx⟩
    step with feedA x salt hx (by simp) as ⟨x, hx⟩
    step with number_spec x j hx as ⟨x, hx⟩
    step with feedA x r hx (by simp) as ⟨x, hx⟩
    exact out64 x hx
  · unfold hash.table
    simp only [lift, bind_tc_ok]
    refine WP.spec_bind (start "table" _ (by simp; decide) (by simp)) fun x hx => ?_
    step with feed x s hx hs as ⟨x, hx⟩
    exact out64 x hx
  · unfold hash.batch
    simp only [lift, bind_tc_ok]
    refine WP.spec_bind (start "batch" _ (by simp; decide) (by simp)) fun x hx => ?_
    step with feed x s hx hs as ⟨x, hx⟩
    exact out64 x hx
  · unfold hash.mask
    simp only [Array.to_slice_mut, lift, bind_tc_ok]
    refine WP.spec_bind (start "mask" _ (by simp; decide) (by simp)) fun x hx => ?_
    step with place_spec x d l hx hl as ⟨x, hx⟩
    step with encode_spec a σ ha as ⟨b, hb⟩
    step with feedA x b hx (by simp) as ⟨x, hx⟩
    step with close x hx as ⟨s, hs⟩
    step with word_spec s hs as ⟨p, s, hp, hs⟩
    step as ⟨t, y, h1, h2, h3⟩
    have : y.val.length = 64 := by simpa using h1
    rw [Array.from_slice_val _ _ this]
    rw [hb] at hp h2
    exact ⟨hp, by simpa using h2⟩
end Refine.OwnKeysHash

-- Copied by test/flat-copies.py. Do not edit.
import Refine.Aggregate.Proof.OracleBytes
import Refine.Flat.Statement.Framing
import Rust.FlatVerifyRegistered.Funs.OraclePlain
/-! # The calls of SHA-512 on whole inputs -/
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate Refine.Aggregate.Oracle Refine.Flat aggregate_flat_verify_registered
open Aggregate.Iop.Entries (Bytes)

@[step] theorem put_spec (input : alloc.vec.Vec U8) (words : Slice U64)
    (h : input.val.length + 8 * words.val.length ≤ 2 ^ 31) :
    oracle.plain.put input words ⦃ r => bytes r.val = bytes input.val ++ bytesOf (wds words.val) ⦄ := by
  have := Rust.usize_big
  unfold oracle.plain.put oracle.plain.put_loop
  refine Rust.range_loop _ words.val.length
    (fun i s => bytes s.val = bytes input.val ++ bytesOf (wds (words.val.take i))) _ _ _ (by simp) (by simp) (by simp [wds])
    ?_ ?_
  · intro i it it' s hi e hI
    have hl := congrArg List.length hI
    simp only [bytes_length, List.length_append, bytesOf_length, wds_length, List.length_take] at hl
    simp only [oracle.plain.put_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    simp only [lift, bind_tc_ok]
    step with Rust.extend_spec as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv, bytes_append, hI, List.take_succ_eq_append_getElem hi, wds_append, bytesOf_append, List.append_assoc, ← hw]
    congr 2
    rw [Rust.to_slice_val]
    exact (Rust.u64_to_le w).trans (bytesOf_one (wd w)).symm
  · intro it s e hI
    simp only [oracle.plain.put_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hI⟩

/-- The slice holds the text of a label. -/
def Spells (label : Slice U8) (text : String) : Prop :=
  (bytes label.val).rightpad 64 0 = (text.toList.map fun c => Fin.ofNat 256 c.toNat).rightpad 64 0 ∧ label.val.length ≤ 64

theorem begun_spec (label : Slice U8) (text : String) (hl : Spells label text) (key : Array U64 8#usize) (head : U64) :
    oracle.plain.begun label key head ⦃ r => bytes r.val = begun text (fn key) ++ le 8 head.val ∧ r.val.length = 136 ⦄ := by
  have := Rust.usize_big
  obtain ⟨hl, h64⟩ := hl
  unfold oracle.plain.begun
  step with Rust.extend_spec as ⟨v, hv⟩
  step with alloc.vec.Vec.resize_spec core.clone.CloneU8 v 64#usize 0#u8 rfl as ⟨v1, h1⟩
  have e1 : bytes v1.val = (bytes label.val).rightpad 64 0 := by
    rw [h1, hv, List.resize, if_pos (Nat.zero_le _)]
    simp only [alloc.vec.Vec.new, List.rightpad, bytes, List.map_append, List.map_replicate, List.length_map]
    rw [List.take_of_length_le (by simpa using h64)]
    simp
    exact .inr rfl
  have l1 : v1.val.length = 64 := by
    have := congrArg List.length e1
    simp only [bytes_length, List.rightpad, List.length_append, List.length_replicate] at this
    omega
  simp only [lift, bind_tc_ok]
  step as ⟨v2, h2⟩
  have l2 := congrArg List.length h2
  simp only [bytes_length, List.length_append, bytesOf_length, wds_length, Array.val_to_slice] at l2
  refine spec_mono (put_spec _ _ (by simp at l2 ⊢; omega)) fun r hr => ?_
  have e : bytes r.val = begun text (fn key) ++ le 8 head.val := by
    rw [hr, h2, e1, hl, begun, ofFn_fn (k := 8) key rfl]
    simp only [Array.val_to_slice]
    congr 1
  refine ⟨e, ?_⟩
  have l3 := congrArg List.length hr
  simp at l2 l3
  omega

theorem fn_noKey : (fn oracle.plain.NO_KEY : Fin 8 → Word) = 0 := by
  funext j
  have : j.val < 8 := j.2
  simp only [fn, oracle.plain.NO_KEY, Array.repeat_val]
  rw [getElem!_pos _ _ (by simpa using this), List.getElem_replicate]
  rfl

variable [X : Ext]

/-- The words d are the hash of the bytes b. -/
def Hashes (b : Bytes) (d : Array U64 8#usize) : Prop := ∀ i < 8, wd d.val[i]! = wordAt (X.sha512 (slice b)) i

theorem hashed_spec (input : Slice U8) {b : Bytes} (e : bytes input.val = b) (h : b.length ≤ 2 ^ 31) :
    oracle.plain.hashed input ⦃ d => Hashes b d ⦄ := by
  unfold oracle.plain.hashed oracle.plain.hashed_loop ext.sha512
  simp only [bind_tc_ok, Hashes, slice_eq e h]
  generalize X.sha512 input = d
  have hd : d.val.length = 64 := by simp
  refine spec_mono (Rust.fill_loop _ (fun i x => wd x = wordAt d i) 0#usize 8#usize _ (by simp) (by simp) ?_ ?_)
    fun r hr i hi => hr.1 i (by simp) (by simpa using hi)
  · intro i it it' x _ hi e _ _
    have hi : i.val < 8 := by simpa using hi
    simp only [oracle.plain.hashed_loop.body, e, bind_tc_ok, lift]
    step*
    refine ⟨_, wordAt_eq d i.val hi _ ?_, by rw [a_post]⟩
    refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
    have hj : j < 8 := by simpa using h1
    simp only [List.getElem_take, List.getElem_drop]
    interval_cases j <;> simp [*]
  · intro it it' x e
    simp only [oracle.plain.hashed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

theorem call_spec (label : Slice U8) (text : String) (hl : Spells label text) (key : Array U64 8#usize) (head : U64)
    (body : Slice U64) (h : body.val.length ≤ 2 ^ 20) :
    oracle.plain.call label key head body ⦃ d =>
      Hashes (begun text (fn key) ++ le 8 head.val ++ bytesOf (wds body.val)) d ⦄ := by
  unfold oracle.plain.call
  step with begun_spec label text hl as ⟨v, hv, lv⟩
  step as ⟨v1, h1⟩
  have l1 := congrArg List.length h1
  simp only [bytes_length, List.length_append, bytesOf_length, wds_length] at l1
  refine hashed_spec _ (by rw [Rust.deref_val, h1, hv]) ?_
  rw [← hv, ← h1, bytes_length]
  omega

/-- The bytes that give block j of the stream at an address. -/
def pairFrame (a j : ℕ) : Bytes := begun "aggregate/flat-pair" 0 ++ le 4 j ++ le 4 1 ++ le 8 a

theorem pair_block_spec (address : U64) (j : Usize) (hj : j.val < 2 ^ 32) :
    oracle.plain.pair_block address j ⦃ d => Hashes (pairFrame address.val j.val) d ⦄ := by
  unfold oracle.plain.pair_block
  simp only [lift, bind_tc_ok]
  step with shift_spec 1#u64 32#i32 32 rfl (by norm_num) (by decide) as ⟨i, hi⟩
  refine spec_mono (call_spec _ "aggregate/flat-pair" (by unfold Spells oracle.plain.PAIR; decide) _ _ _ (by simp)) fun d hd => ?_
  rw [fn_noKey, UScalar.val_or, cast64, hi, or_shift _ hj, show j.val + 2 ^ 32 * 1 = j.val + 256 ^ 4 * 1 from rfl,
    show le 8 = le (4 + 4) from rfl, le_add 4 4 j.val 1 (by omega), ← List.append_assoc] at hd
  simpa [pairFrame, wds, bytesOf_one] using hd

theorem pair_stream_spec (address : U64) : oracle.plain.pair_stream address ⦃ r => r.val.length = 5474 ∧
    ∀ w < 5474, wd r.val[w]! = wordAt (X.sha512 (slice (pairFrame address.val (w / 8)))) (w % 8) ⦄ := by
  have := Rust.usize_big
  have hw : matrix.WORDS.val = 5474 := by simp [matrix.WORDS]
  unfold oracle.plain.pair_stream oracle.plain.pair_stream_loop
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  have hn' : n.val = 685 := by rw [hn, hi, hw]
  refine spec_bind (Rust.range_loop _ 685 (fun j (s : alloc.vec.Vec U64) => s.val.length = 8 * j ∧
    ∀ w < 8 * j, wd s.val[w]! = wordAt (X.sha512 (slice (pairFrame address.val (w / 8)))) (w % 8))
    (fun s => s.val.length = 8 * 685 ∧
    ∀ w < 8 * 685, wd s.val[w]! = wordAt (X.sha512 (slice (pairFrame address.val (w / 8)))) (w % 8)) _ _ hn' (by simp)
    (by simp) ?_ ?_) fun s hs => ?_
  · intro j it it' s hj e ⟨h1, h2⟩
    simp only [oracle.plain.pair_stream_loop.body, e, bind_tc_ok]
    step with pair_block_spec address j (by omega) as ⟨d, hd⟩
    have ld : d.val.length = 8 := by simp
    simp only [lift, bind_tc_ok]
    step with Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) s d.to_slice (by simp; omega) as ⟨v, hv⟩
    rw [Rust.to_slice_val] at hv
    refine ⟨_, rfl, by rw [hv, List.length_append]; omega, fun w hw => ?_⟩
    rw [hv]
    by_cases c : w < 8 * j.val
    · rw [← h2 w c, getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by omega), List.getElem_append_left]
    · rw [show w / 8 = j.val by omega, ← hd (w % 8) (by omega), getElem!_pos _ _ (by simp; omega),
        getElem!_pos _ _ (by omega), List.getElem_append_right (by omega)]
      congr 2
      omega
  · intro it s e hI
    simp only [oracle.plain.pair_stream_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
  · step as ⟨r, hr⟩
    rw [hr, hw]
    refine ⟨by rw [List.length_take]; omega, fun w hw => ?_⟩
    rw [← hs.2 w (by omega), getElem!_pos _ _ (by rw [List.length_take]; omega), getElem!_pos _ _ (by omega), List.getElem_take]

end Refine.FlatRegistered.Code

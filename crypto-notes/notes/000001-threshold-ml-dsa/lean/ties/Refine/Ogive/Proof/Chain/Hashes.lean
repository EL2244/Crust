import Refine.Ogive.Proof.Bytes
import Refine.Ogive.Statement.Chain
/-! # The hashes of a chain -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
variable [X : ogive.Ext] {φ : Fns}

theorem Chain.one_byte (b : U8) : bytes (Array.make 1#usize [b]).to_slice.val = le 1 b.val := lit_bytes (by rw [le_one]; rfl)
omit X in
theorem Chain.word_cast (k : Usize) (hk : k.val < 2 ^ 16) : (UScalar.cast .U16 k).val = k.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hk
omit X in
/-- The first n entries of a slice of n entries. -/
theorem Chain.whole (s : Slice U8) (n : Usize) (h : s.length = n.val) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s { «end» := n } ⦃ r => r.val = s.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ s h.ge) fun r hr => by
    rw [hr.1, List.slice, List.drop_zero, Nat.sub_zero]; exact List.take_of_length_le h.le
omit X in
theorem Chain.whole_array {N : Usize} (a : Array U8 N) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a { «end» := N }
      ⦃ r => r.val = a.val ⦄ :=
  spec_mono (Chain.whole a.to_slice N (by simp)) fun r hr => by simpa using hr
theorem Chain.owned_spec (taken : Slice U8) (h : taken.length = 32) : chain.owned taken ⦃ r => r.val = taken.val ⦄ := by
  unfold chain.owned
  simp only [kept_eq, bind_tc_ok, if_true]
  exact Chain.whole _ _ h

theorem chain_key_spec (hX : Computes φ) (f : params.Form) (link d) (k : Usize) (b : U8) (hk : k.val < 2 ^ 16) :
    chain.key f link d k b ⦃ r => bytes r.val = chainKey φ (form f) (bytes link.val) (bytes d.val) k.val b.val ⦄ := by
  unfold chain.key
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_lit hX f "key") fun _ h => spec_bind (part_spec hX h _) fun _ h => spec_bind (part_spec hX h _) fun _ h =>
    spec_bind (word_spec hX h _) fun _ h => spec_bind (part_spec hX h _) fun _ h => spec_mono (secret_spec hX h _) fun r hr => ?_
  rw [hr, Chain.one_byte, Chain.word_cast k hk, to_slice_val, to_slice_val]; rfl
theorem chain_start_spec (hX : Computes φ) (f : params.Form) (link d) :
    chain.start f link d ⦃ r => bytes r.val = φ.H (form f) "start" [bytes link.val, bytes d.val] 32 ⦄ := by
  unfold chain.start
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_lit hX f "start") fun _ h => spec_bind (part_spec hX h _) fun _ h => spec_bind (part_spec hX h _) fun _ h =>
    spec_mono (secret_spec hX h _) fun r hr => ?_
  rw [hr, to_slice_val, to_slice_val]; rfl
theorem begin_spec (hX : Computes φ) (f : params.Form) (d) (G : U16) (values : Slice U8) :
    chain.begin f d G values ⦃ r => bytes r.val = chainBegin φ (form f) (bytes d.val) G.val (bytes values.val) ⦄ := by
  unfold chain.begin
  simp only [lift, bind_tc_ok, kept_eq, if_true]
  refine spec_bind (h_lit hX f "begin") fun _ h => spec_bind (part_spec hX h _) fun _ h => spec_bind (word_spec hX h _) fun _ h =>
    spec_bind (part_spec hX h _) fun _ h => spec_mono (secret_spec hX h _) fun r hr => ?_
  rw [hr, to_slice_val]; rfl
theorem next_spec (hX : Computes φ) (f : params.Form) (ch) (flag : U8) (keys : Slice U8) (h : keys.length = 64) :
    chain.next f ch flag keys ⦃ r => bytes r.val = chainNext φ (form f) (bytes ch.val) flag.val (bytes keys.val) ⦄ := by
  unfold chain.next
  simp only [lift, bind_tc_ok, kept_eq, if_true]
  refine spec_bind (h_lit hX f "chain") fun _ h' => spec_bind (part_spec hX h' _) fun _ h' => spec_bind (part_spec hX h' _) fun _ h' =>
    spec_bind (Chain.whole _ _ h) fun s hs => spec_bind (part_spec hX h' _) fun _ h' => spec_mono (secret_spec hX h' _) fun r hr => ?_
  rw [hr, to_slice_val, hs, Chain.one_byte]; rfl
theorem body_pad_spec (hX : Computes φ) (f : params.Form) (ch) (j : U16) (taken : Slice U8) (h : taken.length = 32) :
    chain.body_pad f ch j taken ⦃ r => bytes r.val = bodyPad φ (form f) (bytes ch.val) j.val (bytes taken.val) ⦄ := by
  unfold chain.body_pad
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_lit hX f "body") fun _ h' => spec_bind (part_spec hX h' _) fun _ h' => spec_bind (word_spec hX h' _) fun _ h' =>
    spec_bind (Chain.owned_spec _ h) fun s hs => spec_bind (part_spec hX h' _) fun _ h' => spec_mono (secret_spec hX h' _) fun r hr => ?_
  rw [hr, to_slice_val, hs]; rfl
theorem show_spec (hX : Computes φ) (f : params.Form) (ch) (keys : Slice U8) :
    chain.show f ch keys ⦃ r => bytes r.val = showing φ (form f) (bytes ch.val) (bytes keys.val) ⦄ := by
  unfold chain.show
  simp only [lift, bind_tc_ok, kept_eq, if_true]
  refine spec_bind (h_lit hX f "show") fun _ h' => spec_bind (Chain.whole_array ch) fun s hs => spec_bind (part_spec hX h' _) fun _ h' =>
    spec_bind (part_spec hX h' _) fun _ h' => spec_mono (secret_spec hX h' _) fun r hr => ?_
  rw [hr, hs]; rfl
theorem Chain.part_val : params.PART ⦃ r => r.val = 1600 ⦄ := by
  unfold params.PART params.HALF_Z params.L1
  step*
theorem slot_pad_spec (hX : Computes φ) (f : params.Form) (ch shown) (j : U16) (taken : Slice U8) (h : taken.length = 32) :
    chain.slot_pad f ch shown j taken ⦃ r =>
      bytes r.val = slotPad φ (form f) (bytes ch.val) (bytes shown.val) j.val (bytes taken.val) ∧ r.val.length = 1600 ⦄ := by
  unfold chain.slot_pad
  simp only [lift, bind_tc_ok, kept_eq, if_true]
  refine spec_bind (h_lit hX f "slot") fun _ h' => spec_bind (part_spec hX h' _) fun _ h' => spec_bind (Chain.whole_array shown) fun s hs =>
    spec_bind (part_spec hX h' _) fun _ h' => spec_bind (word_spec hX h' _) fun _ h' => spec_bind (Chain.owned_spec _ h) fun t ht =>
    spec_bind (part_spec hX h' _) fun _ h' => spec_bind Chain.part_val fun n hn => spec_mono (stream_spec hX h' _) fun r hr => ?_
  rw [hs, ht, to_slice_val, hn] at hr
  exact ⟨hr, by rw [← bytes_length, hr, read_length]⟩
end Refine.Ogive

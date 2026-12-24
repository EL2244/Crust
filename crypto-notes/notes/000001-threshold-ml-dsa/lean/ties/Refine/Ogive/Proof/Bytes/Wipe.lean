import Refine.Ogive.Proof.Bytes.Std
/-! # Strings of bytes: wipe.rs, joins, names and readers -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
open Rime.Tie (slice_index array_index vec_index fill_list ext_get)

/-! ## Facts on strings -/
@[simp] theorem xor_length (a b : Bytes) : (xor a b).length = min a.length b.length := by simp [xor]
theorem xor_comm (a b : Bytes) : xor a b = xor b a := by
  unfold xor
  rw [List.zipWith_comm]
  simp only [Nat.xor_comm]
theorem xor_assoc (a b c : Bytes) : xor (xor a b) c = xor a (xor b c) := by
  have m (x y : Fin 256) : (x.val ^^^ y.val) % 256 = x.val ^^^ y.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x.2 y.2)
  refine List.ext_getElem (by simp [Nat.min_assoc]) fun i _ _ => ?_
  simp only [xor, List.getElem_zipWith, Fin.val_ofNat, m, Nat.xor_assoc]
theorem xor_zeros (a : Bytes) {n : ℕ} (h : a.length ≤ n) : xor a (zeros n) = a := by
  refine List.ext_getElem (by simp [xor, zeros, h]) fun i _ _ => Fin.ext ?_
  simp [xor, zeros]
theorem zeros_xor (a : Bytes) {n : ℕ} (h : a.length ≤ n) : xor (zeros n) a = a := by rw [xor_comm, xor_zeros a h]
@[simp] theorem zeros_length (n : ℕ) : (zeros n).length = n := by simp [zeros]
theorem bytes_zeros (n : ℕ) : bytes (List.replicate n 0#u8) = zeros n := by simp [bytes, zeros, byte]
@[simp] theorem read_length (x : Stream) (a n : ℕ) : (read x a n).length = n := by simp [Refine.Mldsa.read]
theorem bytes_part (l : List U8) (a n : ℕ) : bytes (part l a n) = part (bytes l) a n := by simp [part, bytes_take, bytes_drop]
theorem part_length {α : Type} (l : List α) {a n : ℕ} (h : a + n ≤ l.length) : (part l a n).length = n := by simp [part]; omega
theorem slice_part {α : Type} (l : List α) (a b : ℕ) : l.slice a b = part l a (b - a) := by
  simp [List.slice, part]
theorem num_one (l : List U8) {a : ℕ} (h : a < l.length) : num (bytes l) a 1 = (l[a]!).val := by
  rw [num, ← bytes_part, show part l a 1 = [l[a]!] by
    rw [getElem!_pos l a h, part, List.drop_eq_getElem_cons h]; rfl]
  exact number_one _
theorem num_two (l : List U8) {a : ℕ} (h : a + 2 ≤ l.length) : num (bytes l) a 2 = number (bytes [l[a]!, l[a + 1]!]) := by
  rw [num, ← bytes_part, show part l a 2 = [l[a]!, l[a + 1]!] by
    rw [getElem!_pos l a (by omega), getElem!_pos l (a + 1) (by omega), part, List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons (i := a + 1) (by omega)]; rfl]
theorem num_lt (b : Bytes) (a n : ℕ) : num b a n < 256 ^ n := by
  refine (number_lt _).trans_le (Nat.pow_le_pow_right (by decide) ?_)
  simp [part]
theorem part_read (x : Stream) (a n i m : ℕ) (h : i + m ≤ n) : part (read x a n) i m = read x (a + i) m := by
  refine List.ext_getElem (by simp [part]; omega) fun j _ _ => ?_
  simp [part, Refine.Mldsa.read, Nat.add_assoc]
@[simp] theorem upTo_length {α : Type} (n : ℕ) (f : ℕ → α) : (upTo n f).length = n := by simp [upTo]
theorem upTo_succ {α : Type} (n : ℕ) (f : ℕ → α) : upTo (n + 1) f = upTo n f ++ [f n] := by simp [upTo, List.range_succ]
theorem upTo_get {α : Type} [Inhabited α] {n i : ℕ} (f : ℕ → α) (h : i < n) : (upTo n f)[i]! = f i := by simp [upTo, h]

/-! ## wipe.rs -/
theorem same_loop_spec (a b : Slice U8) (n : Usize) (ha : n.val ≤ a.val.length) (hb : n.val ≤ b.val.length) :
    wipe.same_loop ⟨0#usize, n⟩ a b 0#u8 ⦃ d => d.val = 0 ↔ ∀ j < n.val, a.val[j]! = b.val[j]! ⦄ := by
  unfold wipe.same_loop
  refine index_loop _ (fun k (d : U8) => d.val = 0 ↔ ∀ j < k, a.val[j]! = b.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' d hi e h
    unfold wipe.same_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index a i (by omega)) fun x hx => spec_bind (slice_index b i (by omega)) fun y hy =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, UScalar.val_xor, Nat.or_eq_zero_iff, Nat.xor_eq_zero_iff, h, Nat.forall_lt_succ_right, ← hx, ← hy]
    exact and_congr_right fun _ => ⟨fun e => UScalar.eq_of_val_eq e, fun e => e ▸ rfl⟩
  · intro it it' d e h
    unfold wipe.same_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
@[step] theorem same_spec (a b : Slice U8) : wipe.same a b ⦃ r => r = decide (bytes a.val = bytes b.val) ⦄ := by
  unfold wipe.same
  dsimp only
  simp only [bytes_inj]
  split_ifs with h
  · have : a.val.length ≠ b.val.length := by scalar_tac
    exact (spec_ok _).2 (decide_eq_false fun e : a.val = b.val => this (by rw [e])).symm
  · have hl : a.val.length = b.val.length := by scalar_tac
    refine spec_bind (same_loop_spec a b _ (by simp) (by simp [hl])) fun d hd => ?_
    step as ⟨x, hx⟩
    rw [hx, ct.open, spec_ok, decide_eq_decide, UScalar.eq_equiv]
    exact hd.trans ⟨fun h => ext_get hl (by simpa using h), fun h j _ => by rw [h]⟩
@[step] theorem cut_spec (N : Usize) (b : Slice U8) (a : Usize) (h : a.val + N.val ≤ b.length) :
    wipe.cut N b a ⦃ r => bytes r.val = part (bytes b.val) a.val N.val ⦄ := by
  unfold wipe.cut
  simp only [wiped_new, bind_tc_ok]
  step as ⟨s, back, hs, hback⟩
  step as ⟨j, hj⟩
  step as ⟨s1, h1, h1'⟩
  step as ⟨s2, h2⟩
  · simp only [Slice.length, hs] at *; simp; omega
  rw [hback, h2, Array.from_slice_val _ _ (by scalar_tac), h1, hj, slice_part, bytes_part]
  simp
@[step] theorem xor_spec (out x : Slice U8) (h : out.length ≤ x.length) :
    wipe.xor out x ⦃ r => r.length = out.length ∧ bytes r.val = xor (bytes out.val) (bytes x.val) ⦄ := by
  unfold wipe.xor wipe.xor_loop
  simp only [Slice.length] at h
  refine spec_mono (fill_list (·.val) _ (fun j (u : U8) => u.val = (out.val[j]!).val ^^^ (x.val[j]!).val) _ _ out (by simp)
    (by simp) ?_ ?_) ?_
  · intro i it it' s _ hi e hl _ h2
    unfold wipe.xor_loop.body
    simp only [e, bind_tc_ok, lift]
    have hi' : i.val < out.val.length := by simpa using hi
    refine spec_bind (slice_index x i (by omega)) fun a ha => spec_bind (slice_index s i (by omega)) fun b hb => ?_
    step as ⟨s', hs'⟩
    exact ⟨_, b ^^^ a, by rw [UScalar.val_xor, hb, ha, h2 _ (.inr le_rfl)], by rw [hs']; simp, rfl⟩
  · intro it it' s e
    unfold wipe.xor_loop.body
    simp [e]
  · rintro r ⟨hl, h1, -⟩
    refine ⟨hl, List.ext_getElem (by simp; omega) fun j h2 h3 => Fin.ext ?_⟩
    have hj : j < out.val.length := by simpa [hl] using h2
    have := h1 j (by simp) (by simpa using hj)
    rw [getElem!_pos _ j (by omega), getElem!_pos _ j hj, getElem!_pos _ j (by omega)] at this
    simp only [xor, bytes, List.getElem_zipWith, List.getElem_map, byte_val, Fin.val_ofNat, ← this]
    exact (Nat.mod_eq_of_lt (byte _).isLt).symm

/-! ## Joins and names -/
@[step] theorem join_spec (a b : Slice U8) (h : a.length + b.length ≤ Usize.max) : pack.join a b ⦃ r => r.val = a.val ++ b.val ⦄ := by
  unfold pack.join
  simp only [Slice.length] at h
  step as ⟨n, hn⟩
  step as ⟨u, hu⟩
  · simp
  step as ⟨v, hv⟩
  · simp [hu]; omega
  simp [hv, hu]
@[step] theorem pool_name_spec (x : pool.Pool) : pool.Pool.name x ⦃ r => bytes r.val = nameOf (bytes x.pid.val) ⦄ := by
  unfold pool.Pool.name
  step as ⟨s, back, hs, hback⟩
  step as ⟨s1, h1⟩
  step as ⟨s2, h2⟩
  rw [hback, h2, Array.from_slice_val _ _ (by simp [h1]), h1, nameOf, ← bytes_take]
  simp [List.slice]
@[step] theorem seen_name_spec (x : seen.Seen) : seen.Seen.name x ⦃ r => bytes r.val = nameOf (bytes x.pid.val) ⦄ := by
  unfold seen.Seen.name
  step as ⟨s, back, hs, hback⟩
  step as ⟨s1, h1⟩
  step as ⟨s2, h2⟩
  rw [hback, h2, Array.from_slice_val _ _ (by simp [h1]), h1, nameOf, ← bytes_take]
  simp [List.slice]
/-- A vector of values whose clone is the identity clones to itself. -/
theorem vec_clone' {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
@[step] theorem kit_zeroize_spec (x : pool.Kit) : pool.Kit.Insts.ZeroizeZeroize.zeroize x ⦃ r => IsKit r ⟨(0, 0), (0, 0)⟩ ⦄ := by
  have two {Z : Type} (f : Z → Result Z) (z : Z) (hf : ∀ y, f y = ok z) (l : List Z) (hl : l.length = 2) :
      ∃ m, zeroize.each f l = ok m ∧ m.val = [z, z] := by
    match l, hl with
    | [a, b], _ => exact ⟨⟨[z, z], rfl⟩, by simp [zeroize.each, hf], rfl⟩
  unfold pool.Kit.Insts.ZeroizeZeroize.zeroize Array.Insts.ZeroizeZeroize.zeroize
  obtain ⟨m, e, hm⟩ := two (zeroize.Zeroize.Blanket.zeroize U8.Insts.ZeroizeDefaultIsZeroes) 0#u8 (fun _ => rfl) x.mask.val (by simp)
  obtain ⟨n, e', hn⟩ := two (zeroize.Zeroize.Blanket.zeroize U128.Insts.ZeroizeDefaultIsZeroes) 0#u128 (fun _ => rfl) x.bits.val (by simp)
  simp only [e, e', bind_tc_ok]
  exact (spec_ok _).2 ⟨by simp [hm, nats], by simp [hn, nats]⟩

/-! ## Readers. Each call has one lemma where the bytes suffice, and one where they do not. -/
/-- The reader stands at place a, and refuses with e. -/
def At (r : pack.Reader) (a : ℕ) (e : Abort) : Prop := r.at.val = a ∧ r.refusal = e
variable {r : pack.Reader} {a : ℕ} {e : Abort} (hr : At r a e) (b : Slice U8)
theorem reader_new (e : Abort) : pack.Reader.new e ⦃ r => At r 0 e ⦄ := (spec_ok _).2 ⟨rfl, rfl⟩
include hr
theorem skip_ok (n : Usize) (h : a + n.val ≤ b.length) :
    pack.Reader.skip r b n ⦃ x r' => (∃ v, x = .Ok v ∧ v.val = a) ∧ At r' (a + n.val) e ⦄ := by
  obtain ⟨h1, h2⟩ := hr
  unfold pack.Reader.skip
  step as ⟨i, hi⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  exact ⟨⟨k, rfl, by omega⟩, by show j.val = _; omega, h2⟩
theorem skip_err (n : Usize) (ha : a ≤ b.length) (h : ¬ a + n.val ≤ b.length) : pack.Reader.skip r b n = ok (.Err e, r) := by
  obtain ⟨h1, h2⟩ := hr
  unfold pack.Reader.skip
  obtain ⟨i, ei, hi⟩ := spec_imp_exists (Usize.sub_spec (x := b.len) (y := r.at) (by scalar_tac))
  simp only [ei, bind_tc_ok]
  rw [if_pos (by scalar_tac), h2]
theorem take_ok (n : Usize) (h : a + n.val ≤ b.length) :
    pack.Reader.take r b n ⦃ x r' => (∃ v, x = .Ok v ∧ v.val = part b.val a n.val) ∧ At r' (a + n.val) e ⦄ := by
  unfold pack.Reader.take
  refine spec_bind (skip_ok hr b n h) ?_
  rintro ⟨_, r'⟩ ⟨⟨v, rfl, hv⟩, h'⟩
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  step as ⟨j, hj⟩
  step as ⟨s, hs⟩
  step as ⟨u, hu⟩
  exact ⟨⟨u, rfl, by rw [hu, hs, slice_part, hj, hv]; simp⟩, h'⟩
theorem take_err (n : Usize) (ha : a ≤ b.length) (h : ¬ a + n.val ≤ b.length) : pack.Reader.take r b n = ok (.Err e, r) := by
  simp [pack.Reader.take, skip_err hr b n ha h]
theorem array_ok (N : Usize) (h : a + N.val ≤ b.length) :
    pack.Reader.array N r b ⦃ x r' => (∃ v, x = .Ok v ∧ v.val = part b.val a N.val) ∧ At r' (a + N.val) e ⦄ := by
  unfold pack.Reader.array
  refine spec_bind (skip_ok hr b N h) ?_
  rintro ⟨_, r'⟩ ⟨⟨v, rfl, hv⟩, h'⟩
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  step as ⟨s, back, hs, hback⟩
  step as ⟨j, hj⟩
  step as ⟨s1, h1, h1'⟩
  step as ⟨s2, h2⟩
  · simp only [Slice.length, hs] at *; simp; omega
  refine ⟨⟨_, rfl, ?_⟩, h'⟩
  rw [hback, h2, Array.from_slice_val _ _ (by scalar_tac), h1, hj, slice_part, hv]
  simp
theorem array_err (N : Usize) (ha : a ≤ b.length) (h : ¬ a + N.val ≤ b.length) : pack.Reader.array N r b = ok (.Err e, r) := by
  simp [pack.Reader.array, skip_err hr b N ha h]
theorem byte_ok (h : a + 1 ≤ b.length) :
    pack.Reader.byte r b ⦃ x r' => (∃ v, x = .Ok v ∧ v.val = num (bytes b.val) a 1) ∧ At r' (a + 1) e ⦄ := by
  unfold pack.Reader.byte
  refine spec_bind (skip_ok hr b 1#usize h) ?_
  rintro ⟨_, r'⟩ ⟨⟨v, rfl, hv⟩, h'⟩
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine spec_bind (slice_index b v (by scalar_tac)) fun x hx => (spec_ok _).2 ⟨⟨x, rfl, ?_⟩, h'⟩
  rw [hx, hv, num_one _ (by scalar_tac)]
theorem byte_err (ha : a ≤ b.length) (h : ¬ a + 1 ≤ b.length) : pack.Reader.byte r b = ok (.Err e, r) := by
  simp [pack.Reader.byte, skip_err hr b 1#usize ha h]
theorem word_ok (h : a + 2 ≤ b.length) :
    pack.Reader.word r b ⦃ x r' => (∃ v, x = .Ok v ∧ v.val = num (bytes b.val) a 2) ∧ At r' (a + 2) e ⦄ := by
  unfold pack.Reader.word
  refine spec_bind (array_ok hr b 2#usize h) ?_
  rintro ⟨_, r'⟩ ⟨⟨v, rfl, hv⟩, h'⟩
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  exact (spec_ok _).2 ⟨⟨_, rfl, by rw [u16_from_le, hv, bytes_part]; rfl⟩, h'⟩
theorem word_err (ha : a ≤ b.length) (h : ¬ a + 2 ≤ b.length) : pack.Reader.word r b = ok (.Err e, r) := by
  simp [pack.Reader.word, array_err hr b 2#usize ha h]
theorem rest_ok (ha : a ≤ b.length) :
    pack.Reader.rest r b ⦃ x r' => (∃ v, x = .Ok v ∧ v.val = b.val.drop a) ∧ At r' b.length e ⦄ := by
  unfold pack.Reader.rest
  have h1 := hr.1
  step as ⟨i, hi⟩
  have k : a + i.val = b.length := by scalar_tac
  refine spec_mono (take_ok hr b i k.le) ?_
  rintro ⟨_, r'⟩ ⟨⟨v, rfl, hv⟩, h'⟩
  exact ⟨⟨v, rfl, by rw [hv, part, List.take_of_length_le (by simp only [List.length_drop, Slice.length] at *; omega)]⟩, k ▸ h'⟩
theorem done_eq : pack.Reader.done r b = ok (if a = b.length then .Ok () else .Err e) := by
  obtain ⟨h1, h2⟩ := hr
  unfold pack.Reader.done
  dsimp only
  split_ifs with k k' k'
  · rfl
  · exact (k' (by scalar_tac)).elim
  · exact (k (by scalar_tac)).elim
  · rw [h2]
end Refine.Ogive

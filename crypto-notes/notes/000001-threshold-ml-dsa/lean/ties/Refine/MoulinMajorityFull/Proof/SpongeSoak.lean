import Refine.MoulinMajorityFull.Proof.CodeEncode
import Refine.MoulinMajorityFull.Proof.SpongeKeccak
open _root_.Rust MoulinMajority
namespace Refine.MoulinMajorityFull.Keccak
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full_hash Refine.MoulinMajorityFull.Turns
open Common (Bytes)
open Refine.MoulinMajorityFull.Keccak.Spec hiding State leftEncode
variable {r : ℕ} {s : hash.Sponge} {M : Bytes} {x : State × ℕ}

@[simp] theorem own_deref {T : Type} (W : secret.Wipe T) (x : T) : secret.Secret.Insts.CoreOpsDerefDeref.deref W x = ok x := rfl
@[simp] theorem own_deref_mut {T : Type} (W : secret.Wipe T) (x : T) :
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut W x = ok (x, fun y => y) := rfl
@[simp] theorem own_new {T : Type} (W : secret.Wipe T) (x : T) : secret.Secret.new W x = ok x := rfl

theorem ok_of_spec {α : Type} {r : Result α} {x : α} (h : r ⦃ y => y = x ⦄) : r = ok x := by
  obtain ⟨y, e, rfl⟩ := spec_imp_exists h; exact e
theorem own_left_encode (x : U64) : hash.left_encode x ⦃ r => Rust.bytes r.val = Code.leftEncode x.val ⦄ := left_encode_spec x
theorem own_prefix (n : Usize) (h : n.val < 2 ^ 61) : hash.prefix n ⦃ r => Rust.bytes r.val = Code.leftEncode (8 * n.val) ⦄ :=
  prefix_spec n h
theorem word_at_spec (bytes : Slice U8) (i : Usize) (h : i.val + 8 ≤ bytes.val.length) : hash.word_at bytes i ⦃ w =>
    ∃ a : Std.Array U8 8#usize, a.val = bytes.val.slice i.val (i.val + 8) ∧ w = core.num.U64.from_le_bytes a ⦄ := by
  unfold hash.word_at
  have := bytes.property
  step as ⟨o, back, o1, o2⟩
  step as ⟨i1, e1⟩
  step as ⟨s2, a1, a2⟩
  have hs : s2.val.length = 8 := a2.trans (by omega)
  have : o.length = s2.length := (congrArg List.length o1).trans ((Array.length_eq _).trans hs.symm)
  step as ⟨s3, a3⟩
  exact ⟨_, by rw [o2, Array.from_slice_val _ _ (a3 ▸ hs), a3, a1, e1], rfl⟩

def Rate (r : ℕ) : Prop := r % 8 = 0 ∧ 8 ≤ r ∧ r ≤ 200
structure Holds (s : hash.Sponge) (r : ℕ) (x : State × ℕ) : Prop where
  (rate : s.rate.val = r) (words : s.state.val.length = 25) (state : lanes s.state.val = x.1) (place : s.at.val = x.2)

theorem new_spec (rate : Usize) : hash.Sponge.new rate ⦃ s => Holds s rate.val (taken rate.val []) ⦄ := by
  unfold hash.Sponge.new
  step as ⟨v, hv, hl⟩
  simp only [own_new, bind_tc_ok, spec_ok]
  exact ⟨rfl, hl, by rw [hv]; exact lanes_zero, rfl⟩
theorem permuted_spec (h : Holds s r x) : hash.Sponge.permute s ⦃ s' => Holds s' r (keccakF x.1, 0) ⦄ := by
  unfold hash.Sponge.permute
  have ix (a : Std.Array U64 25#usize) : core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeFullSlice U64)) a () = ok (a.to_slice, fun o => a.from_slice o) := by
    exact Std.bind_ok (a.to_slice, id) _
  simp only [own_new, own_deref_mut, ix, Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (permute_spec 1#usize (by decide) _ _ h.words (by simp)) ?_
  rintro ⟨a, b⟩ ⟨h1, -, h2⟩
  have h3 : stateOf 1 0 a.val = keccakF (stateOf 1 0 s.state.val) := h2 0 (by decide)
  rw [stateOf_one, stateOf_one] at h3
  exact (spec_ok _).2 ⟨h.rate, h1, h3.trans (congrArg keccakF h.state), rfl⟩
theorem lanes_byte {l : List U64} (hl : l.length = 25) {p : ℕ} (hp : p < 200) (b : U8) {w : U64}
    (hw : w.bv = (UScalar.cast .U64 b).bv <<< (8 * (p % 8))) :
    lanes (l.set (p / 8) (l[p / 8]! ^^^ w)) = xorByte (lanes l) p (Rust.byte b) := by
  rw [lanes_set hl, xorByte, lane_lanes _ (by omega)]
  exact congrArg _ (congrArg (_ ^^^ ·) (hw.trans (congrArg (· <<< _) (bv_byte b).symm)))

theorem take_spec (hr : Rate r) (h : Holds s r x) (hx : x.2 < r) (bytes : Slice U8) (i : Usize) (hi : i.val < bytes.val.length) :
    hash.Sponge.take s bytes i ⦃ y => 0 < y.1.val ∧ i.val + y.1.val ≤ bytes.val.length ∧
      Holds y.2 r ((Rust.bytes (bytes.val.slice i.val (i.val + y.1.val))).foldl (soak r) x) ⦄ := by
  unfold hash.Sponge.take
  obtain ⟨r8, r0, r1⟩ := hr
  obtain ⟨A, p⟩ := x
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at hx h3 h4
  have := bytes.property
  step as ⟨j, hj⟩
  refine spec_bind (Pₘ := fun c => c = 1#usize ∨ c = 8#usize ∧ p % 8 = 0 ∧ i.val + 8 ≤ bytes.val.length) ?_ fun c hc => ?_
  · split
    · step as ⟨i2, e2⟩
      split <;> rw [spec_ok]
      · exact .inr ⟨rfl, by scalar_tac, by scalar_tac⟩
      · exact .inl rfl
    · exact (spec_ok _).2 (.inl rfl)
  have size : 0 < c.val ∧ i.val + c.val ≤ bytes.val.length ∧ p + c.val ≤ r := by
    rcases hc with rfl | ⟨rfl, _, _⟩ <;> simp <;> omega
  have len : (Rust.bytes (bytes.val.slice i.val (i.val + c.val))).length = c.val := by simp [List.slice]; omega
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec U64 => v.val.length = 25 ∧
    lanes v.val = xorAt A p (Rust.bytes (bytes.val.slice i.val (i.val + c.val)))) ?_ fun v ⟨v1, v2⟩ => ?_
  · rcases hc with rfl | ⟨rfl, p8, _⟩
    · simp only [show ¬ 1#usize = 8#usize by decide, if_false, own_deref_mut, Std.lift, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨b, hb⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨w, _, hw⟩
      step as ⟨i6, e6⟩
      step as ⟨y, back, hy, hback⟩
      refine ⟨by simp [hback, h2], ?_⟩
      rw [hback, alloc.vec.Vec.set_val_eq, hy, ← getElem!_pos s.state.val, e6, h4,
        lanes_byte h2 (by omega) b (hw.trans (by rw [e4, e3, h4])), h3, show bytes.val.slice i.val (i.val + (1#usize).val) = [b] by
          simp [List.slice, hb, List.take_one, hi]]
      rfl
    · simp only [if_true, own_deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (word_at_spec bytes i ‹_›) ?_
      rintro _ ⟨a, ea, rfl⟩
      simp only [Std.lift, bind_tc_ok]
      step as ⟨i3, e3⟩
      step as ⟨y, back', hy, hback⟩
      refine ⟨by simp [hback, h2], ?_⟩
      rw [hback, alloc.vec.Vec.set_val_eq, e3, h4, lanes_word h2 a p8 ?_, h3, ea]
      · rfl
      · rw [lane_lanes _ (by omega), hy, ← getElem!_pos s.state.val, e3, h4]; rfl
  · step as ⟨i1, e1⟩
    split
    · rename_i e
      refine spec_bind (permuted_spec (r := r) (x := (_, i1.val)) ⟨h1, v1, v2, rfl⟩) fun s' hs => (spec_ok _).2 ⟨size.1, size.2.1, ?_⟩
      rwa [soak_end _ (by rw [len, ← h1, ← e]; omega) hx]
    · rename_i e
      have : i1.val ≠ r := fun e' => e (UScalar.eq_of_val_eq (e'.trans h1.symm))
      refine (spec_ok _).2 ⟨size.1, size.2.1, ?_⟩
      dsimp only
      rw [soak_run _ (by omega), len]
      exact ⟨h1, v1, v2, by dsimp only; omega⟩
theorem taken_lt (hr : Rate r) (M : Bytes) : (taken r M).2 < r := by
  rw [taken_place (by have := hr.2.1; omega)]; exact Nat.mod_lt _ (by have := hr.2.1; omega)

variable (hr : Rate r) (h : Holds s r (taken r M))
include hr h
theorem absorb_spec (bytes : Slice U8) : hash.Sponge.absorb s bytes ⦃ s' => Holds s' r (taken r (M ++ Rust.bytes bytes.val)) ⦄ := by
  unfold hash.Sponge.absorb hash.Sponge.absorb_loop
  refine loop.spec_decr_nat (fun y => bytes.val.length - y.2.val) (fun y => y.2.val ≤ bytes.val.length ∧
    Holds y.1 r (taken r (M ++ Rust.bytes (bytes.val.take y.2.val)))) _ _ _ ?_ ⟨Nat.zero_le _, by simpa using h⟩
  rintro ⟨s, i⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  unfold hash.Sponge.absorb_loop.body
  dsimp only
  split
  · refine spec_bind (take_spec hr h2 (taken_lt hr _) bytes i (by scalar_tac)) ?_
    rintro ⟨c, s'⟩ ⟨c0, c1, c2⟩
    dsimp only at c0 c1 c2
    have := bytes.property
    step as ⟨j, hj⟩
    refine ⟨by omega, ?_, by omega⟩
    rwa [← taken_append, List.append_assoc, ← bytes_append, List.slice, Nat.add_sub_cancel_left, ← List.take_add, ← hj] at c2
  · rw [spec_ok]
    rwa [List.take_of_length_le (by scalar_tac)] at h2
theorem string_spec (bytes : Slice U8) (hb : bytes.val.length < 2 ^ 61) :
    hash.Sponge.string s bytes ⦃ s' => Holds s' r (taken r (M ++ encode [Rust.bytes bytes.val])) ⦄ := by
  unfold hash.Sponge.string
  refine spec_bind (own_prefix _ (by simpa using hb)) fun v hv => spec_bind (absorb_spec hr h _) fun s1 h1 => ?_
  refine spec_mono (absorb_spec hr h1 bytes) fun s2 h2 => ?_
  rw [Code.deref_val, hv, Slice.len_val, List.append_assoc] at h2
  rwa [Code.encode_cons, Code.encode_nil, List.append_nil, Code.one, bytes_length]
omit h in
theorem strings_from (parts : Slice (Slice U8)) (hb : ∀ x ∈ parts.val, x.val.length < 2 ^ 61) : ∀ (k : ℕ) (i : Usize)
    {s : hash.Sponge} {M : Bytes}, i.val + k = parts.val.length → Holds s r (taken r M) →
    hash.Sponge.strings s parts i ⦃ s' => Holds s' r (taken r (M ++ encode (Rust.parts (parts.val.drop i.val)))) ⦄
  | 0, i, s, M, e, h => by
    rw [hash.Sponge.strings, if_neg (by scalar_tac), spec_ok, List.drop_of_length_le (by omega)]
    simpa [Rust.parts, encode_form] using h
  | k + 1, i, s, M, e, h => by
    have lt : i.val < parts.val.length := by omega
    have := parts.property
    rw [hash.Sponge.strings, if_pos (by scalar_tac)]
    step as ⟨x, hx⟩
    step as ⟨_, _⟩
    refine spec_bind (string_spec hr h x (hb x (hx ▸ List.getElem_mem lt))) fun s1 h1 => ?_
    step as ⟨j, hj⟩
    refine spec_mono (strings_from parts hb k j (by omega) h1) fun s2 h2 => ?_
    rw [List.drop_eq_getElem_cons lt, ← hx, ← hj]
    rwa [List.append_assoc, ← Code.encode_append] at h2
theorem strings_spec (parts : Slice (Slice U8)) (hb : ∀ x ∈ parts.val, x.val.length < 2 ^ 61) :
    hash.Sponge.strings s parts 0#usize ⦃ s' => Holds s' r (taken r (M ++ encode (Rust.parts parts.val))) ⦄ :=
  strings_from hr parts hb _ 0#usize (Nat.zero_add _) h
omit h in
theorem all_from (parts : Slice (Slice U8)) : ∀ (k : ℕ) (i : Usize) {s : hash.Sponge} {M : Bytes},
    i.val + k = parts.val.length → Holds s r (taken r M) →
    hash.Sponge.absorb_all s parts i ⦃ s' => Holds s' r (taken r (M ++ (Rust.parts (parts.val.drop i.val)).flatten)) ⦄
  | 0, i, s, M, e, h => by
    rw [hash.Sponge.absorb_all, if_neg (by scalar_tac), spec_ok, List.drop_of_length_le (by omega)]
    simpa [Rust.parts] using h
  | k + 1, i, s, M, e, h => by
    have lt : i.val < parts.val.length := by omega
    have := parts.property
    rw [hash.Sponge.absorb_all, if_pos (by scalar_tac)]
    step as ⟨x, hx⟩
    step as ⟨_, _⟩
    refine spec_bind (absorb_spec hr h x) fun s1 h1 => ?_
    step as ⟨j, hj⟩
    refine spec_mono (all_from parts k j (by omega) h1) fun s2 h2 => ?_
    rw [List.drop_eq_getElem_cons lt, ← hx, ← hj]
    simpa [Rust.parts] using h2
theorem block_spec (hM : M.length % r = 0) (parts : Slice (Slice U8)) (hb : ∀ x ∈ parts.val, x.val.length < 2 ^ 61) :
    hash.Sponge.block s parts ⦃ s' => Holds s' r (taken r (M ++ bytepad (encode (Rust.parts parts.val)) r)) ⦄ := by
  unfold hash.Sponge.block
  have hc : (UScalar.cast .U64 s.rate).val = r := by
    rw [UScalar.cast_val_eq, h.rate]; exact Nat.mod_eq_of_lt (show r < 2 ^ 64 by have := hr.2.2; omega)
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (own_left_encode _) fun v hv => spec_bind (absorb_spec hr h _) fun s1 h1 =>
    spec_bind (strings_spec hr h1 parts hb) fun s2 h2 => ?_
  rw [show Rust.bytes (alloc.vec.Vec.deref v).val = Code.leftEncode r by simpa [alloc.vec.Vec.deref, hc] using hv, List.append_assoc] at h2
  rw [bytepad, leftEncode_eq, taken_fill (by have := hr.2.1; omega) _ _ hM, ← h2.place]
  by_cases c : s2.at.val = 0
  · rw [if_pos c, if_neg (by scalar_tac)]; exact (spec_ok _).2 h2
  · rw [if_neg c, if_pos (by scalar_tac)]; exact permuted_spec h2
end Refine.MoulinMajorityFull.Keccak

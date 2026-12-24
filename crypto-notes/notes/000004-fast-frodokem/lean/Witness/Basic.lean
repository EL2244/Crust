import Spec.Basic

/-! # The small definitions of `Spec/Basic.lean` at chosen values -/

namespace FrodoAsm

theorem nth_inside_and_past_the_end : nth 1 [5, 6] = 6 ∧ nth 2 [5, 6] = 0 := by decide

theorem of_bit_fn_low_bit_first : of_bit_fn (· == 1) 3 = 2#3 := by decide

theorem of_bit_fn_each_bit :
    of_bit_fn (fun _ => true) 5 = 31#5 ∧ of_bit_fn (fun _ => false) 5 = 0#5 ∧
      of_bit_fn (· % 3 == 0) 8 = 0x49#8 ∧ of_bit_fn (· == 63) 64 = 0x8000000000000000#64 ∧
      of_bit_fn (· == 4) 4 = 0#4 := by
  decide

theorem le_bytes_little_endian : le_bytes 2 0x030201 = [1, 2] ∧ le_bytes 1 0x1ff = [0xff] := by decide

theorem le_bytes_pads_with_zeros :
    le_bytes 4 0x8001 = [1, 0x80, 0, 0] ∧ le_bytes 0 0x8001 = [] := by
  decide

theorem Arm.bytes_of_words_little_endian :
    Arm.bytes_of_words [0x04030201, 0x08070605] = [1, 2, 3, 4, 5, 6, 7, 8] := by decide

/-- A memory that holds the low byte of each address. -/
private def ramp : Memory := fun a => a.setWidth 8

theorem memory_words_wrap_around :
    memory_words (-8) 2 ramp = [0xfffefdfcfbfaf9f8, 0x0706050403020100] ∧
      memory_words 3 1 ramp = [0x0a09080706050403] ∧ memory_words 3 0 ramp = [] := by
  decide +kernel

/-! ## Regions that have no address in common -/

theorem no_overlap_side_by_side : no_overlap (16, 8) (24, 8) ∧ no_overlap (24, 8) (16, 8) := by
  unfold no_overlap; decide

theorem overlap_in_one_byte : ¬no_overlap (16, 9) (24, 8) ∧ ¬no_overlap (24, 8) (16, 9) := by
  unfold no_overlap; decide

theorem overlap_in_the_middle : ¬no_overlap (16, 8) (19, 2) ∧ ¬no_overlap (19, 2) (16, 8) := by
  unfold no_overlap; decide

theorem overlap_with_itself : ¬no_overlap (16, 1) (16, 1) := by
  unfold no_overlap; decide

/-- A region that passes the last address goes on at address 0. -/
theorem overlap_past_the_last_address :
    ¬no_overlap (-2, 3) (0, 1) ∧ ¬no_overlap (0, 1) (-2, 3) ∧ ¬no_overlap (-2, 4) (-1, 1) ∧
      no_overlap (-2, 2) (0, 4) ∧ no_overlap (-2, 3) (1, 4) := by
  unfold no_overlap; decide

/-- An empty region is apart from every region, also from one around its address. -/
theorem no_overlap_empty (a : BitVec 64) (r : BitVec 64 × Nat) :
    no_overlap (a, 0) r ∧ no_overlap r (a, 0) :=
  ⟨fun _ h => (nomatch h), fun _ _ _ h => nomatch h⟩

/-- A region of `2 ^ 64` bytes has every address. -/
theorem overlap_with_all (a b : BitVec 64) : ¬no_overlap (a, 1) (b, 2 ^ 64) := fun h =>
  h 0 Nat.one_pos (a - b).toNat (a - b).isLt (by
    show a + 0#64 = b + BitVec.ofNat 64 (a - b).toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_zero, BitVec.add_comm,
      BitVec.sub_add_cancel])

/-! ## A region inside another -/

theorem inside_at_both_ends :
    inside (16, 8) (16, 8) ∧ inside (16, 3) (16, 8) ∧ inside (21, 3) (16, 8) ∧
      inside (18, 2) (16, 8) := by
  unfold inside; decide

theorem not_inside_by_one_byte :
    ¬inside (15, 2) (16, 8) ∧ ¬inside (22, 3) (16, 8) ∧ ¬inside (16, 9) (16, 8) ∧
      ¬inside (24, 1) (16, 8) := by
  unfold inside; decide

/-- The larger region is not inside the smaller one. -/
theorem inside_has_a_direction : inside (18, 2) (16, 8) ∧ ¬inside (16, 8) (18, 2) := by
  unfold inside; decide

theorem inside_past_the_last_address :
    inside (0, 2) (-2, 4) ∧ inside (-1, 2) (-2, 4) ∧ ¬inside (0, 3) (-2, 4) ∧
      ¬inside (-1, 2) (-2, 2) ∧ ¬inside (-1, 2) (0, 8) := by
  unfold inside; decide

/-- An empty region is inside every region, and no other region is inside an empty one. -/
theorem inside_empty (a b : BitVec 64) (r : BitVec 64 × Nat) (k : Nat) :
    inside (a, 0) r ∧ ¬inside (a, k + 1) (b, 0) :=
  ⟨fun _ h => (nomatch h), fun h => let ⟨_, hj, _⟩ := h 0 (Nat.succ_pos k); nomatch hj⟩

end FrodoAsm

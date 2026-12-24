import Proof.X86.Routines.FrodoShakeRows4VlLaid
import Proof.X86.Routines.FrodoShakeRows8

/-!
# `frodo_shake_rows4_vl`: `_CORRECT` and `_SAFE`

The routine is `frodo_shake_rows8` in 256 bits, with four states. Its lists have `rows8_form`.
-/

namespace FrodoAsm.X86

open Frodo Keccak Wide trace_event

set_option maxRecDepth 8000 in
/-- The two lists of the inner loop are rounds. -/
theorem rows4v_rounds : rows8_round 4 frodo_rows4_even 0#64 rows8_home rows8_away ∧
    rows8_round 4 frodo_rows4_odd 8#64 rows8_away rows8_home := by
  constructor <;> rintro ⟨g, z, zf, m, ev⟩ <;> rw [file16_eta g, file32_eta z]
  · wide_eval frodo_rows4_even [List.cons_append, List.nil_append, true_and]
    intro ir r hr hrc
    have hl : r / 2 < wlanes V256 := Nat.div_lt_of_lt_mul hr
    simp only [rows8_state, rows8_home, rows8_away, List.map_cons, List.map_nil, file32_read,
      keccak_round_lanes, rows8_xor hl, rows8_logic hl, rows8_rol hl, rows8_dup hl, rows8_copy hl,
      rows8_low_dup, truth_table_xor, truth_table_chi, hrc, rows8_orders]
  · wide_eval frodo_rows4_odd [List.cons_append, List.nil_append, true_and]
    intro ir r hr hrc
    have hl : r / 2 < wlanes V256 := Nat.div_lt_of_lt_mul hr
    simp only [rows8_state, rows8_home, rows8_away, List.map_cons, List.map_nil, file32_read,
      keccak_round_lanes, rows8_xor hl, rows8_logic hl, rows8_rol hl, rows8_dup hl, rows8_copy hl,
      rows8_low_dup, truth_table_xor, truth_table_chi, hrc, rows8_orders]

/-- The head: the padded inputs of the four rows. -/
theorem rows4v_head : rows8_start 4 frodo_shake_rows4_vl_0 := by
  intro rr ws out seed first n v hn hw hr hs hno hf h7 h6 h1
  replace hno : no_overlap (seed, 16) (out, 32) := hno
  rw [frodo_state_eta v, h7, h6, h1]
  wide_eval frodo_shake_rows4_vl_0 [load_store, Arm.add_ofNat_add_ofNat, true_and]
  refine ⟨?_, fun r hr => ?_⟩
  · repeat first
      | exact frodo_added_nil
      | refine frodo_added_store (inside_offset hw (by omega)) ?_
      | refine frodo_added_store (inside_start hw (by omega)) ?_
      | refine frodo_added_load (inside_offset hs (by omega)) ?_
      | refine frodo_added_load (inside_start hs (by omega)) ?_
      | refine frodo_added_load (inside_start hr (by omega)) ?_
  · have hz : field 64 0#512 r = 0 := by simp [field, bits_at]
    have hl : r / 2 < wlanes V256 := Nat.div_lt_of_lt_mul hr
    simp only [rows8_state, rows8_home, List.map_cons, List.map_nil, file32_read, rows8_dup hl,
      rows8_copy hl, field_zx (w := 64) (n := 512) (j := r) _ (by omega), rows8_low_dup,
      rows8_low_zx, hz, field64_read256 hr, rows8_middle, rows8_pad, row_state,
      ← rows8_number _ (show first + r < 65536 by omega)]
    refine congrArg (· :: _) ?_
    clear hl
    revert r
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
      Nat.reduceMul, BitVec.add_zero, load_store, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd,
      and_self]

/-- The stores of the lanes in the registers `a` and `b` at offset `d` of each row. -/
def rows4v_pair (a b : BitVec 5) (d : BitVec 64) : List instruction := [
  VPUNPCKLQDQ (Y 30) (Y a) (Y b), VMOVDQU64 (InMem M128 (A 7 d)) (X 30),
  VEXTRACTI32X4 (InMem M128 (AX 7 9 1 d)) (Y 30) (Imm8 1), VPUNPCKHQDQ (Y 31) (Y a) (Y b),
  VMOVDQU64 (InMem M128 (A 6 d)) (X 31),
  VEXTRACTI32X4 (InMem M128 (AX 6 9 1 d)) (Y 31) (Imm8 1)]

/-- A group of the four rows. -/
theorem rows4v_pair_run : rows8_group 4 rows4v_pair := by
  rintro rr out stride n k a b ev0 ⟨g, z, zf, m, ev⟩ hst hn ha hb ⟨p7, p6, p9, -⟩ he _ rfl
  dsimp only at p7 p6 p9 he
  have at1 := fun c s => (rows8_at out (stride := stride) (n := n) (k := k) c s).1
  have at2 := fun c s => (rows8_at out (stride := stride) (n := n) (k := k) c s).2
  wide_eval rows4v_pair [p7, p6, p9, upd_same, upd_ne _ _ _ _ ha, upd_ne _ _ _ _ hb,
    zlane_wextract, true_and, at1 (8 * n) 0 (by omega), at2 (8 * n) 2 (by omega),
    at1 (stride + 8 * n) 1 (by omega), at2 (stride + 8 * n) 3 (by omega)]
  refine ⟨?_, fun j h30 h31 => ?_, fun r t hr ht => ?_⟩
  · repeat first
      | exact he
      | refine frodo_added_store (inside_offset List.mem_cons_self (by omega)) ?_
  · rw [upd_ne _ _ _ _ h31, upd_ne _ _ _ _ h30]
  · have hw := fun s hs => rows8_word_write (out := out) (r := r) (s := s) hst hn (by omega) hs ht
    rw [hw 3 (by decide), hw 1 (by decide), hw 2 (by decide), hw 0 (by decide)]
    by_cases hlo : n + 2 * k ≤ t
    · rw [ite_eq_left hlo, ← rows8_unpack (sz := V256) (Nat.div_lt_of_lt_mul hr) (z a) (z b)
        (j := t - (n + 2 * k)) (by omega)]
      clear hw
      revert r
      simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, hlo,
        and_true, Nat.reduceEqDiff, ite_true, ite_false, Nat.reduceMod, Nat.reduceDiv,
        Nat.reduceMul]
    · simp only [hlo, and_false, ite_false]

/-- The pointer to row 1. -/
def rows4v_lea : List instruction := [LEA (R 6) (AX 7 9 0 0)]

theorem rows4v_pointers : rows8_aims 4 rows4v_lea := by
  refine fun out stride n v h7 h9 => ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [frodo_state_eta v, h7, h9]
  wide_eval rows4v_lea [rows8_points, Arm.add_ofNat_add_ofNat, true_and]
  exact ⟨congrArg (out + BitVec.ofNat 64 ·) (by omega), nofun⟩

theorem rows4v_lists :
    rows8_form 4 frodo_shake_rows4_vl_0 frodo_rows4_even frodo_rows4_odd frodo_shake_rows4_vl_5 :=
  ⟨rows4v_head, rows4v_rounds, ⟨_, _, by decide +kernel, rows4v_pointers, rows4v_pair_run⟩,
    by decide +kernel, by decide +kernel⟩

/-- A call leaves the first blocks of SHAKE128 of the inputs of four rows. -/
theorem FRODO_SHAKE_ROWS4_VL_SUBROUTINE_CORRECT :
    shake_rows_correct frodo_shake_rows4_vl_mc 4 0 high_zero :=
  rows8_correct rows4v_lists frodo_shake_rows4_vl_mc_bridge frodo_shake_rows4_vl_ok

theorem FRODO_SHAKE_ROWS4_VL_SUBROUTINE_SAFE : shake_rows_safe frodo_shake_rows4_vl_mc 4 0 :=
  rows8_safe rows4v_lists frodo_shake_rows4_vl_mc_bridge frodo_shake_rows4_vl_ok

end FrodoAsm.X86

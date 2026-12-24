import Proof.X86.LaneRegs
import Proof.X86.Routines.FrodoAesStart
import Proof.X86.Routines.FrodoShakeRows8Laid
import Proof.X86.WideLanes

/-!
# The lists of `frodo_shake_rows8`

Field `r` of 64 bits of a vector register is a lane of state `r`. Lane `l` is in register `l`
before and after two rounds, and in entry `l` of `rows8_away` between them. A block is stored in
eleven groups, each two lanes of the eight states. What does not depend on the count `L` of the
states serves `frodo_shake_rows4_vl` too.
-/

namespace FrodoAsm.X86

open Frodo Keccak Wide trace_event

/-! ## Fields of 64 bits of a register of any width -/

section fields
variable {sz : vec_width} {r : Nat} (hl : r / 2 < wlanes sz) (x y z : BitVec 512)
include hl

theorem rows8_xor : field 64 (wmap2 sz pxor x y) r = field 64 x r ^^^ field 64 y r := by
  simp only [field_eq_zlane (k := 2) (v := 64) rfl _ r, zlane_wmap2 hl, field_pxor]

/-- A field of the logic of three registers. -/
theorem rows8_logic (i : BitVec 8) : field 64 (wmap3 sz (truth_table i) x y z) r =
    truth_table i (field 64 x r) (field 64 y r) (field 64 z r) := by
  simp only [field_eq_zlane (k := 2) (v := 64) rfl _ r, zlane_wmap3 hl,
    field_truth_table (w := 64) (j := r % 2) (by omega)]

theorem rows8_rol (k : Nat) :
    field 64 (wmap1 sz (prolq k) x) r = BitVec.rotateLeft (field 64 x r) k := by
  simp only [field_eq_zlane (k := 2) (v := 64) rfl _ r, zlane_wmap1 hl,
    field_prolq (j := r % 2) (by omega)]

theorem rows8_dup : field 64 (wdup sz (pdup 64) x) r = field 64 x 0 := by
  rw [field_eq_zlane (k := 2) (v := 64) rfl _ r, zlane_wdup hl,
    field_pdup (w := 64) (j := r % 2) (by omega), field_zlane (k := 2) rfl _ _ (by decide)]

theorem rows8_copy : field 64 (wlow sz x) r = field 64 x r := by
  simp only [field_eq_zlane (k := 2) (v := 64) rfl _ r, zlane_wlow hl]

/-- The lane of the interleaving that has field `r` of the two registers. -/
theorem rows8_unpack {j : Nat} (hj : j < 2) :
    field 64 (zlane (wmap2 sz (punpckqdq (64 * (r % 2))) x y) (r / 2)) j =
      field 64 (if j = 0 then x else y) r := by
  rw [zlane_wmap2 hl, field_eq_zlane (k := 2) (v := 64) rfl _ r]
  rcases Nat.mod_two_eq_zero_or_one r with e | e <;> rw [e]
  · rw [field_punpcklqdq hj]
    split <;> rfl
  · rw [field_punpckhqdq hj]
    split <;> rfl

end fields

/-- The low field of a broadcast source in memory. -/
theorem rows8_low_dup (x : BitVec 64) : field 64 (replicate_to x : BitVec 512) 0 = x :=
  field_duplicate_self x (by decide)

/-- The low field of a broadcast source in a general register. -/
theorem rows8_low_zx (x : BitVec 64) : field 64 (zero_ext x : BitVec 512) 0 = x := by
  rw [field_zx _ (by decide), field_zero, zero_ext, BitVec.setWidth_eq]

/-! ## The rounds -/

/-- State `r`, whose lanes are in the registers `p`. -/
def rows8_state (p : List (BitVec 5)) (z : BitVec 5 → BitVec 512) (r : Nat) : List (BitVec 64) :=
  p.map fun j => field 64 (z j) r

/-- The registers of the lanes before an even round. -/
def rows8_home : List (BitVec 5) :=
  [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5,
    15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5]

/-- The registers of the lanes before an odd round. -/
def rows8_away : List (BitVec 5) :=
  [0#5, 12#5, 24#5, 6#5, 18#5, 16#5, 3#5, 10#5, 22#5, 9#5, 7#5, 19#5, 1#5, 13#5, 20#5,
    23#5, 5#5, 17#5, 4#5, 11#5, 14#5, 21#5, 8#5, 15#5, 2#5]

/-- Lane `l` of a state at home. -/
theorem nth_rows8_home (z : BitVec 5 → BitVec 512) (r : Nat) :
    ∀ l, l < 25 → nth l (rows8_state rows8_home z r) = field 64 (z (BitVec.ofNat 5 l)) r :=
  fun _ hl => nth_map_range (fun l => field 64 (z (BitVec.ofNat 5 l)) r) hl

/-- The list `is` loads the constant at offset `d`, and is a round of each of `L` states
from the registers `p` to the registers `q`. -/
def rows8_round (L : Nat) (is : List instruction) (d : BitVec 64) (p q : List (BitVec 5)) : Prop :=
  ∀ v : wide_state, (wide_run is v).ev = [Loads (v.regs 2#4 + (v.regs 0#4 + d)) 8] ++ v.ev ∧
    (wide_run is v).regs = v.regs ∧ (wide_run is v).mem = v.mem ∧
    ∀ ir r, r < L → load64 (v.regs 2#4 + (v.regs 0#4 + d)) v.mem = round_constant ir →
      rows8_state q (wide_run is v).zmm r = keccak_round (rows8_state p v.zmm r) ir

/-- The orders of operands in which the lists differ from `keccak_round_lanes`. -/
theorem rows8_orders : (∀ x y : BitVec 64, BitVec.rotateLeft x 1 ^^^ y = y ^^^ BitVec.rotateLeft x 1) ∧
    (∀ x : BitVec 64, BitVec.rotateLeft x 0 = x) ∧ ∀ (ir : Nat) (x y : BitVec 64),
      round_constant ir ^^^ x ^^^ y = x ^^^ y ^^^ round_constant ir :=
  ⟨fun _ _ => BitVec.xor_comm _ _, fun x => by rw [op_rol_eq x (by decide), ite_eq_left rfl],
    fun _ _ _ => by ac_rfl⟩

set_option maxRecDepth 8000 in
/-- The two lists of the inner loop are rounds. -/
theorem rows8_rounds : rows8_round 8 frodo_rows8_even 0#64 rows8_home rows8_away ∧
    rows8_round 8 frodo_rows8_odd 8#64 rows8_away rows8_home := by
  constructor <;> rintro ⟨g, z, zf, m, ev⟩ <;> rw [file16_eta g, file32_eta z]
  · wide_eval frodo_rows8_even [List.cons_append, List.nil_append, true_and]
    intro ir r hr hrc
    have hl : r / 2 < wlanes V512 := Nat.div_lt_of_lt_mul hr
    simp only [rows8_state, rows8_home, rows8_away, List.map_cons, List.map_nil, file32_read,
      keccak_round_lanes, rows8_xor hl, rows8_logic hl, rows8_rol hl, rows8_dup hl, rows8_low_dup,
      truth_table_xor, truth_table_chi, hrc, rows8_orders]
  · wide_eval frodo_rows8_odd [List.cons_append, List.nil_append, true_and]
    intro ir r hr hrc
    have hl : r / 2 < wlanes V512 := Nat.div_lt_of_lt_mul hr
    simp only [rows8_state, rows8_home, rows8_away, List.map_cons, List.map_nil, file32_read,
      keccak_round_lanes, rows8_xor hl, rows8_logic hl, rows8_rol hl, rows8_dup hl, rows8_low_dup,
      truth_table_xor, truth_table_chi, hrc, rows8_orders]

/-! ## The first states -/

/-- The eight bytes from byte 6 of two words. -/
theorem rows8_middle (a : BitVec 64) (m : Memory) : load64 (a + 6#64) m =
    load64 a m >>> 48 ||| load64 (a + 8#64) m <<< 16 := by
  have h : ∀ (b : BitVec 64) (z : Nat), z < 64 → (load64 b m).getLsbD z =
      (m (b + BitVec.ofNat 64 (z / 8))).getLsbD (z % 8) := fun b z hz =>
    getLsbD_load (n := 64) (k := 8) b m hz hz
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, h _ z hz,
    Arm.add_ofNat_add_ofNat]
  by_cases h16 : z < 16
  · rw [h _ _ (by omega), show (48 + z) / 8 = 6 + z / 8 by omega,
      show (48 + z) % 8 = z % 8 by omega]
    simp [h16]
  · rw [h _ (z - 16) (by omega), BitVec.getLsbD_of_ge _ (48 + z) (by omega),
      Arm.add_ofNat_add_ofNat, show 8 + (z - 16) / 8 = 6 + z / 8 by omega,
      show (z - 16) % 8 = z % 8 by omega]
    simp [h16, hz]

/-- The number of a row added to a word with sixteen low zeros. -/
theorem rows8_number (s : BitVec 64) {i : Nat} (hi : i < 65536) :
    s <<< 16 + BitVec.ofNat 64 i = BitVec.ofNat 64 i ||| s <<< 16 := by
  rw [BitVec.add_comm]
  refine BitVec.add_eq_or_of_and_eq_zero _ _ (BitVec.eq_of_getLsbD_eq fun z hz => ?_)
  by_cases h16 : z < 16
  · simp [h16]
  · have : i.testBit z = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (n := 2) (i := 16)
        (by decide) (by omega)))
    simp [BitVec.getLsbD_ofNat, this]

/-- The first byte of the padding added to two bytes. -/
theorem rows8_pad (s : BitVec 64) : s >>> 48 + 0x1f0000#64 = s >>> 48 ||| 0x1f0000#64 := by
  have h := rows8_number 0x1f#64 (i := (s >>> 48).toNat) (by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega)
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm] at h

/-- The list `is` makes the padded inputs of `L` rows. -/
def rows8_start (L : Nat) (is : List instruction) : Prop :=
  ∀ (rr ws : List (BitVec 64 × Nat)) (out seed : BitVec 64) (first n : Nat) (v : wide_state),
    8 * L ≤ n → (out, n) ∈ ws → (out, n) ∈ rr → (seed, 16) ∈ rr →
    no_overlap (seed, 16) (out, 8 * L) → first + L ≤ 65536 → v.regs 7#4 = out →
    v.regs 6#4 = seed → v.regs 1#4 = BitVec.ofNat 64 first →
    frodo_added rr ws v.ev (wide_run is v).ev ∧ (wide_run is v).regs 1#4 = 0#64 ∧
      ∀ r, r < L → rows8_state rows8_home (wide_run is v).zmm r =
        row_state (load64 seed v.mem) (load64 (seed + 8#64) v.mem) (first + r)

/-- The head: the padded inputs of the eight rows. -/
theorem rows8_head : rows8_start 8 frodo_shake_rows8_0 := by
  intro rr ws out seed first n v hn hw hr hs hno hf h7 h6 h1
  replace hno : no_overlap (seed, 16) (out, 64) := hno
  rw [frodo_state_eta v, h7, h6, h1]
  wide_eval frodo_shake_rows8_0 [load_store, Arm.add_ofNat_add_ofNat, true_and]
  refine ⟨?_, fun r hr => ?_⟩
  · repeat first
      | exact frodo_added_nil
      | refine frodo_added_store (inside_offset hw (by omega)) ?_
      | refine frodo_added_store (inside_start hw (by omega)) ?_
      | refine frodo_added_load (inside_offset hs (by omega)) ?_
      | refine frodo_added_load (inside_start hs (by omega)) ?_
      | refine frodo_added_load (inside_start hr (by omega)) ?_
  · have hz : field 64 0#512 r = 0 := by simp [field, bits_at]
    have hl : r / 2 < wlanes V512 := Nat.div_lt_of_lt_mul hr
    simp only [rows8_state, rows8_home, List.map_cons, List.map_nil, file32_read, rows8_dup hl,
      rows8_low_dup, rows8_low_zx, hz, field64_read512 hr, rows8_middle, rows8_pad, row_state,
      ← rows8_number _ (show first + r < 65536 by omega)]
    refine congrArg (· :: _) ?_
    clear hl
    revert r
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
      Nat.reduceMul, BitVec.add_zero, load_store, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd,
      and_self]

/-! ## The stores -/

/-- Word `t` of row `r`. -/
abbrev rows8_word (out : BitVec 64) (stride : Nat) (m : Memory) (r t : Nat) : BitVec 64 :=
  load64 (out + BitVec.ofNat 64 (r * stride + 8 * t)) m

/-- A word after a store of words `n` and `n + 1` of row `s`. -/
theorem rows8_word_write {out : BitVec 64} {stride n r s t : Nat} (hst : stride ≤ 4096)
    (hn : 8 * n + 16 ≤ stride) (hr : r < 8) (hs : s < 8) (ht : t < n + 2) (x : BitVec 128)
    (m : Memory) :
    rows8_word out stride (store128 (out + BitVec.ofNat 64 (s * stride + 8 * n)) x m) r t =
      if r = s ∧ n ≤ t then field 64 x (t - n) else rows8_word out stride m r t := by
  have up : ∀ {a b : Nat}, a < b → a * stride + stride ≤ b * stride := fun h => by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ h
  have := up hr
  have := up hs
  split
  · next h =>
    rw [← read64_write128 (by omega) (out + BitVec.ofNat 64 (s * stride + 8 * n)) x m,
      Arm.add_ofNat_add_ofNat, h.1, show s * stride + 8 * n + 8 * (t - n) = s * stride + 8 * t by
        omega]
  · refine load_write_outside (n := 64) (k := 8) (K := 16) out m ?_ (by omega) (by omega)
    rcases Nat.lt_trichotomy r s with h | h | h
    · have := up h
      omega
    · subst h
      omega
    · have := up h
      omega

/-- The stores of the lanes in the registers `a` and `b` at offset `d` of each row. -/
def rows8_pair (a b : BitVec 5) (d : BitVec 64) : List instruction := [
  VPUNPCKLQDQ (Z 30) (Z a) (Z b), VMOVDQU64 (InMem M128 (A 7 d)) (X 30),
  VEXTRACTI32X4 (InMem M128 (AX 7 9 1 d)) (Z 30) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 10 d)) (Z 30) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 10 9 1 d)) (Z 30) (Imm8 3), VPUNPCKHQDQ (Z 31) (Z a) (Z b),
  VMOVDQU64 (InMem M128 (A 6 d)) (X 31),
  VEXTRACTI32X4 (InMem M128 (AX 6 9 1 d)) (Z 31) (Imm8 1),
  VEXTRACTI32X4 (InMem M128 (A 11 d)) (Z 31) (Imm8 2),
  VEXTRACTI32X4 (InMem M128 (AX 11 9 1 d)) (Z 31) (Imm8 3)]

/-- The first `k` groups of stores. -/
def rows8_pairs (pair : BitVec 5 → BitVec 5 → BitVec 64 → List instruction) (k : Nat) :
    List instruction :=
  (List.range k).flatMap fun i =>
    pair (BitVec.ofNat 5 (2 * i)) (BitVec.ofNat 5 (2 * i + 1)) (BitVec.ofNat 64 (16 * i))

/-- The pointers to word `n` of the rows 0 and 1, the stride, and the pointers to the rows 4 and 5
where there are such rows. -/
def rows8_points (L : Nat) (out : BitVec 64) (stride n : Nat) (g : BitVec 4 → BitVec 64) : Prop :=
  g 7#4 = out + BitVec.ofNat 64 (8 * n) ∧ g 6#4 = out + BitVec.ofNat 64 (stride + 8 * n) ∧
    g 9#4 = BitVec.ofNat 64 stride ∧ (4 < L → g 10#4 = out + BitVec.ofNat 64 (4 * stride + 8 * n) ∧
      g 11#4 = out + BitVec.ofNat 64 (5 * stride + 8 * n))

/-- Group `k` stores the lanes in two registers as the words `n + 2 * k` and `n + 2 * k + 1` of each
row, and keeps the words before them, the general registers and the states. -/
def rows8_group (L : Nat) (pair : BitVec 5 → BitVec 5 → BitVec 64 → List instruction) : Prop :=
  ∀ (rr : List (BitVec 64 × Nat)) (out : BitVec 64) (stride n k : Nat) (a b : BitVec 5)
    (ev : List trace_event) (v : wide_state), stride ≤ 4096 → 8 * (n + 2 * k) + 16 ≤ stride →
    a ≠ 30#5 → b ≠ 30#5 → rows8_points L out stride n v.regs →
    frodo_added rr [(out, L * stride)] ev v.ev → ∀ w,
    w = wide_run (pair a b (BitVec.ofNat 64 (16 * k))) v →
    frodo_added rr [(out, L * stride)] ev w.ev ∧ w.regs = v.regs ∧
      (∀ j, j ≠ 30#5 → j ≠ 31#5 → w.zmm j = v.zmm j) ∧
      ∀ r t, r < L → t < n + 2 * k + 2 → rows8_word out stride w.mem r t =
        if n + 2 * k ≤ t then field 64 (if t - (n + 2 * k) = 0 then v.zmm a else v.zmm b) r
        else rows8_word out stride v.mem r t

/-- The addresses of group `k` in row `s`, from a pointer and from a pointer and two strides. -/
theorem rows8_at (out : BitVec 64) {stride n k : Nat} (c s : Nat) :
    (c + 16 * k = s * stride + 8 * (n + 2 * k) →
      out + BitVec.ofNat 64 c + BitVec.ofNat 64 (16 * k) =
        out + BitVec.ofNat 64 (s * stride + 8 * (n + 2 * k))) ∧
    (c + (2 * stride + 16 * k) = s * stride + 8 * (n + 2 * k) →
      out + BitVec.ofNat 64 c + (2#64 * BitVec.ofNat 64 stride + BitVec.ofNat 64 (16 * k)) =
        out + BitVec.ofNat 64 (s * stride + 8 * (n + 2 * k))) :=
  ⟨fun e => by rw [Arm.add_ofNat_add_ofNat, e], fun e => by
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Arm.add_ofNat_add_ofNat, e]⟩

/-- A group of the eight rows. -/
theorem rows8_pair_run : rows8_group 8 rows8_pair := by
  rintro rr out stride n k a b ev0 ⟨g, z, zf, m, ev⟩ hst hn ha hb ⟨p7, p6, p9, p⟩ he _ rfl
  obtain ⟨p10, p11⟩ := p (by decide)
  dsimp only at p7 p6 p9 p10 p11 he
  have at1 := fun c s => (rows8_at out (stride := stride) (n := n) (k := k) c s).1
  have at2 := fun c s => (rows8_at out (stride := stride) (n := n) (k := k) c s).2
  wide_eval rows8_pair [p7, p6, p10, p11, p9, upd_same, upd_ne _ _ _ _ ha, upd_ne _ _ _ _ hb,
    zlane_wextract, true_and,
    at1 (8 * n) 0 (by omega), at2 (8 * n) 2 (by omega), at1 (stride + 8 * n) 1 (by omega),
    at2 (stride + 8 * n) 3 (by omega), at1 (4 * stride + 8 * n) 4 (by omega),
    at2 (4 * stride + 8 * n) 6 (by omega), at1 (5 * stride + 8 * n) 5 (by omega),
    at2 (5 * stride + 8 * n) 7 (by omega)]
  refine ⟨?_, fun j h30 h31 => ?_, fun r t hr ht => ?_⟩
  · repeat first
      | exact he
      | refine frodo_added_store (inside_offset List.mem_cons_self (by omega)) ?_
  · rw [upd_ne _ _ _ _ h31, upd_ne _ _ _ _ h30]
  · have hw := fun s hs => rows8_word_write (out := out) (s := s) hst hn hr hs ht
    rw [hw 7 (by decide), hw 5 (by decide), hw 3 (by decide), hw 1 (by decide), hw 6 (by decide),
      hw 4 (by decide), hw 2 (by decide), hw 0 (by decide)]
    by_cases hlo : n + 2 * k ≤ t
    · rw [ite_eq_left hlo, ← rows8_unpack (sz := V512) (Nat.div_lt_of_lt_mul hr) (z a) (z b)
        (j := t - (n + 2 * k)) (by omega)]
      clear hw
      revert r
      simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, hlo,
        and_true, Nat.reduceEqDiff, ite_true, ite_false, Nat.reduceMod, Nat.reduceDiv,
        Nat.reduceMul]
    · simp only [hlo, and_false, ite_false]

/-- From `v` to `w`, the words `n` to `n + k - 1` of each row are the lanes from 0 on, and the
words before them, the general registers and the states are kept. -/
def rows8_stored (L : Nat) (rr : List (BitVec 64 × Nat)) (out : BitVec 64) (stride n k : Nat)
    (v w : wide_state) : Prop :=
  frodo_added rr [(out, L * stride)] v.ev w.ev ∧ w.regs = v.regs ∧
    (∀ j, j ≠ 30#5 → j ≠ 31#5 → w.zmm j = v.zmm j) ∧
    ∀ r t, r < L → t < n + k → rows8_word out stride w.mem r t =
      if t < n then rows8_word out stride v.mem r t else field 64 (v.zmm (BitVec.ofNat 5 (t - n))) r

/-- The groups of stores. -/
theorem rows8_pairs_run {L : Nat} {pair : BitVec 5 → BitVec 5 → BitVec 64 → List instruction}
    (hpair : rows8_group L pair) (rr : List (BitVec 64 × Nat)) {out : BitVec 64} {stride n : Nat}
    (hst : stride ≤ 4096) (hn : 8 * n + 176 ≤ stride) (v : wide_state)
    (hp : rows8_points L out stride n v.regs) (k : Nat) (hk : k ≤ 11) :
    rows8_stored L rr out stride n (2 * k) v (wide_run (rows8_pairs pair k) v) := by
  induction k with
  | zero => exact ⟨frodo_added_nil, rfl, fun _ _ _ => rfl, fun r t _ ht => (ite_eq_left ht).symm⟩
  | succ k ih =>
    rw [rows8_pairs, List.range_succ, List.flatMap_append, wide_run_append, List.flatMap_singleton]
    obtain ⟨he, hg, hz, hm⟩ := ih (by omega)
    have ne : ∀ i, i < 30 → BitVec.ofNat 5 i ≠ 30#5 ∧ BitVec.ofNat 5 i ≠ 31#5 := by decide
    have ha := ne (2 * k) (by omega)
    have hb := ne (2 * k + 1) (by omega)
    obtain ⟨he', hg', hz', hm'⟩ :=
      hpair rr out stride n k _ _ _ _ hst (by omega) ha.1 hb.1 (hg ▸ hp) he _ rfl
    refine ⟨he', hg'.trans hg, fun j h h' => (hz' j h h').trans (hz j h h'), fun r t hr ht =>
      (hm' r t hr (by omega)).trans ?_⟩
    split
    · rw [ite_eq_right (show ¬t < n by omega), hz _ ha.1 ha.2, hz _ hb.1 hb.2]
      split <;> congr 3 <;> omega
    · exact hm r t hr (by omega)

/-- The pointers to the rows 1, 4 and 5. -/
def rows8_lea : List instruction :=
  [LEA (R 6) (AX 7 9 0 0), LEA (R 10) (AX 7 9 2 0), LEA (R 11) (AX 6 9 2 0)]

/-- The counts after a block. -/
def rows8_add : List instruction := [ADD (R 7) (Imm32 168), ADD (R 1) (Imm8 1), CMP (R 1) (R 8)]

/-- The last list of a block: the pointers, the groups and the counts. -/
theorem rows8_tail_eq : frodo_shake_rows8_5 =
    rows8_lea ++ (rows8_pairs rows8_pair 11 ++ rows8_add) := by
  decide +kernel

/-- The list `is` sets the pointers to the rows. -/
def rows8_aims (L : Nat) (is : List instruction) : Prop :=
  ∀ (out : BitVec 64) (stride n : Nat) (v : wide_state),
    v.regs 7#4 = out + BitVec.ofNat 64 (8 * n) → v.regs 9#4 = BitVec.ofNat 64 stride →
    rows8_points L out stride n (wide_run is v).regs ∧ (wide_run is v).ev = v.ev ∧
      (wide_run is v).mem = v.mem ∧ (wide_run is v).zmm = v.zmm ∧
      (wide_run is v).regs 1#4 = v.regs 1#4 ∧ (wide_run is v).regs 8#4 = v.regs 8#4

theorem rows8_pointers : rows8_aims 8 rows8_lea := by
  refine fun out stride n v h7 h9 => ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [frodo_state_eta v, h7, h9]
  wide_eval rows8_lea [rows8_points, ← BitVec.ofNat_mul, Arm.add_ofNat_add_ofNat, true_and]
  refine ⟨?_, fun _ => ⟨?_, ?_⟩⟩ <;> exact congrArg (out + BitVec.ofNat 64 ·) (by omega)

theorem rows8_counts (v : wide_state) :
    (wide_run rows8_add v).ev = v.ev ∧ (wide_run rows8_add v).mem = v.mem ∧
      (wide_run rows8_add v).regs 7#4 = v.regs 7#4 + 168#64 ∧
      (wide_run rows8_add v).regs 1#4 = v.regs 1#4 + 1#64 ∧
      (wide_run rows8_add v).zf = some (decide (v.regs 1#4 + 1#64 = v.regs 8#4)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end FrodoAsm.X86

import Proof.X86.Routines.FrodoAesStart
import Proof.X86.Routines.FrodoRowsSaVnniLaid
import Proof.X86.WideLanes

/-!
# What the variants of `rows_sa` for AVX-512 share

A block is 16 or 32 columns. Its head pairs the eight rows in 32-bit fields, the even columns in
one register and the odd columns in the next, and its loop adds the eight products to each row of
the output. The operations have the length `sz`. `sa5_row` describes the list of that loop.
-/

namespace FrodoAsm.X86

open Frodo trace_event

/-! ## Values -/

/-- The word of 16 bits at byte `o` from `a`. -/
abbrev sa5_word (a : BitVec 64) (m : Memory) (o : Nat) : BitVec 16 :=
  load16 (a + BitVec.ofNat 64 o) m

/-- The halves that the shifts and the two blends move. -/
theorem sa5_halves :
    (∀ x : BitVec 32, field 16 (x <<< 16) 1 = field 16 x 0) ∧
      (∀ x : BitVec 32, field 16 (x >>> 16) 0 = field 16 x 1) ∧
      (∀ x y, field 16 (truth_table 0xe4#8 x y 0xffff#32) 0 = field 16 x 0) ∧
      (∀ x y, field 16 (truth_table 0xe4#8 x y 0xffff#32) 1 = field 16 y 1) ∧
      (∀ x y, field 16 (truth_table 0xd8#8 x y 0xffff#32) 0 = field 16 y 0) ∧
      ∀ x y, field 16 (truth_table 0xd8#8 x y 0xffff#32) 1 = field 16 x 1 := by
  have lo : ∀ i, i < 16 → (0xffff#32).getLsbD i = true := by decide
  have hi : ∀ i, i < 16 → (0xffff#32).getLsbD (16 + i) = false := by decide
  refine ⟨fun x => ?_, fun x => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  all_goals
    refine BitVec.eq_of_getLsbD_eq fun i h => ?_
    have h1 : i < 32 := by omega
    have h2 : 16 + i < 32 := by omega
    have h3 : ¬16 + i < 16 := by omega
    simp only [getLsbD_field, getLsbD_truth_table, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, h, h1, h2, h3, lo i h, hi i h, decide_true, decide_false,
      Bool.true_and, Bool.not_false, Nat.mul_zero, Nat.mul_one, Nat.zero_add,
      Nat.add_sub_cancel_left]
  all_goals
    generalize x.getLsbD _ = a
    generalize y.getLsbD _ = b
    revert a b
    decide

/-- A field of 32 bits after each operation on whole registers. -/
theorem sa5_fields {sz : vec_width} {j : Nat} (h : j < 4 * wlanes sz) :
    (∀ x, field 32 (wmap1 sz (pslld 16) x) j = field 32 x j <<< 16) ∧
      (∀ x, field 32 (wmap1 sz (psrld 16) x) j = field 32 x j >>> 16) ∧
      (∀ i x y z, field 32 (wmap3 sz (truth_table i) x y z) j =
        truth_table i (field 32 x j) (field 32 y j) (field 32 z j)) ∧
      (∀ x y z, field 32 (wmap3 sz pdpwssd x y z) j =
        field 32 x j + madd32 (field 32 y j) (field 32 z j)) ∧
      ∀ t : BitVec 32, field 32 (wdup sz (pdup 32) (replicate_to t)) j = t := by
  have hl : j / 4 < wlanes sz := Nat.div_lt_of_lt_mul h
  have he : j % 4 < 4 := Nat.mod_lt _ (by decide)
  simp only [field_eq_zlane (v := 32) (k := 4) rfl, zlane_wmap1 hl, zlane_wmap3 hl, zlane_wdup hl,
    field_pslld he, field_psrld he, field_pdpwssd he, implies_true, and_self,
    field_truth_table (w := 32) (j := j % 4) (by omega),
    field_pdup (w := 32) (j := j % 4) (by omega),
    zlane_duplicate (n := 32) _ rfl (Nat.zero_lt_succ 3),
    field_duplicate_self (w := 32) (n := 128) (j := 0) _ (by decide)]

/-- The mask of the low half, from any field. -/
theorem sa5_ones (x : BitVec 32) : truth_table 0xff#8 x x x >>> 16 = 0xffff#32 := by
  have : truth_table 0xff#8 x x x = BitVec.allOnes 32 := BitVec.eq_of_getLsbD_eq fun i h => by
    simp only [getLsbD_truth_table, BitVec.getLsbD_allOnes, h]
    cases x.getLsbD i <;> rfl
  rw [this]
  rfl

/-- The load of `L` lanes. -/
def sa5_load (L : Nat) (a : BitVec 64) (m : Memory) : BitVec 512 :=
  if L = 2 then wlow V256 (zero_ext (load256 a m)) else load512 a m

/-- The store of `L` lanes. -/
def sa5_store (L : Nat) (a : BitVec 64) (x : BitVec 512) (m : Memory) : Memory :=
  if L = 2 then store256 a (zero_ext x) m else store512 a x m

/-- The loads of the two lengths. -/
theorem sa5_load_eq (a : BitVec 64) (m : Memory) :
    wlow V256 (zero_ext (load256 a m)) = sa5_load 2 a m ∧
      load512 a m = sa5_load 4 a m :=
  ⟨rfl, rfl⟩

/-- A word from an offset of an address. -/
theorem sa5_word_offset (a : BitVec 64) (m : Memory) (o i : Nat) :
    sa5_word (a + BitVec.ofNat 64 o) m i = sa5_word a m (o + i) := by
  rw [sa5_word, Arm.add_ofNat_add_ofNat]

variable {L : Nat} (hL : L = 2 ∨ L = 4) {sz : vec_width} (hsz : L ≤ wlanes sz)

include hL in
/-- A word of a load. -/
theorem sa5_load_word (a : BitVec 64) (m : Memory) {j b : Nat} (hj : j < 4 * L) (hb : b < 2) :
    field 16 (field 32 (sa5_load L a m) j) b = sa5_word a m (2 * (2 * j + b)) := by
  rw [field_field (k := 2) rfl _ _ hb]
  rcases hL with rfl | rfl
  · have hl : (2 * j + b) / 8 < wlanes V256 := Nat.div_lt_of_lt_mul (by show _ < 16; omega)
    rw [sa5_load, ite_eq_left rfl, field_eq_zlane (k := 8) rfl, zlane_wlow hl,
      ← field_eq_zlane (k := 8) rfl, field_zx _ (by omega), field16_read256 (by omega)]
  · exact field16_read512 (by omega) a m

include hL in
/-- A word inside a store, and one outside it. -/
theorem sa5_store_word (a : BitVec 64) (x : BitVec 512) (m : Memory) {o i : Nat}
    (ho : o + 64 ≤ 2 ^ 64) (hi : i + 2 ≤ 2 ^ 64) (h2 : i % 2 = o % 2) :
    sa5_word a (sa5_store L (a + BitVec.ofNat 64 o) x m) i =
      if o ≤ i ∧ i < o + 16 * L then field 16 x ((i - o) / 2) else sa5_word a m i := by
  split
  · have e : a + BitVec.ofNat 64 i =
        a + BitVec.ofNat 64 o + BitVec.ofNat 64 (2 * ((i - o) / 2)) := by
      rw [Arm.add_ofNat_add_ofNat]
      congr 2
      omega
    rw [sa5_word, e]
    rcases hL with rfl | rfl
    · exact (read16_write256 (by omega) _ _ m).trans (field_zx _ (by omega))
    · exact read16_write512 (by omega) _ _ m
  · rcases hL with rfl | rfl
    · exact load_write_outside (n := 16) (k := 2) (K := 32) a m (by omega) hi (by omega)
    · rw [sa5_store, ite_eq_right (by decide), store512]
      exact load_write_outside (n := 16) (k := 2) (K := 64) a m (by omega) hi (by omega)

/-- Register 31 has the mask of the low half in each field. -/
def sa5_mask (sz : vec_width) (z : BitVec 5 → BitVec 512) : Prop :=
  ∀ j, j < 4 * wlanes sz → field 32 (z 31#5) j = 0xffff#32

/-- Registers 16 to 23 have the entries `a r j` of eight rows in pairs. -/
def sa5_pairs (L : Nat) (a : Nat → Nat → BitVec 16) (z : BitVec 5 → BitVec 512) : Prop :=
  ∀ j, j < 4 * L → ∀ p, p < 4 → ∀ b, b < 2 → ∀ h, h < 2 →
    field 16 (field 32 (z (BitVec.ofNat 5 (16 + 2 * p + b))) j) h = a (2 * p + h) (2 * j + b)

/-- The sum of `x` and the products of the registers from `16 + b` by the words at `a`. -/
def sa5_sum (sz : vec_width) (x : BitVec 512) (z : BitVec 5 → BitVec 512) (b : Nat)
    (a : BitVec 64) (m : Memory) : Nat → BitVec 512
  | 0 => x
  | p + 1 => wmap3 sz pdpwssd (sa5_sum sz x z b a m p) (z (BitVec.ofNat 5 (16 + 2 * p + b)))
      (wdup sz (pdup 32) (replicate_to (load32 (a + BitVec.ofNat 64 (4 * p)) m)))

/-- What a pass stores. -/
def sa5_out (sz : vec_width) (x : BitVec 512) (z : BitVec 5 → BitVec 512) (a : BitVec 64)
    (m : Memory) : BitVec 512 :=
  wmap3 sz (truth_table 0xe4#8) (sa5_sum sz x z 0 a m 4)
    (wmap1 sz (pslld 16) (sa5_sum sz (wmap1 sz (psrld 16) x) z 1 a m 4)) (z 31#5)

include hsz in
/-- A word of what a pass stores. -/
theorem sa5_out_word {A : Nat → Nat → BitVec 16} {z : BitVec 5 → BitVec 512}
    (hm : sa5_mask sz z) (hp : sa5_pairs L A z) (x : BitVec 512) (a : BitVec 64) (m : Memory)
    {j b : Nat} (hj : j < 4 * L) (hb : b < 2) :
    field 16 (field 32 (sa5_out sz x z a m) j) b = field 16 (field 32 x j) b +
      bsum 8 fun r => sa5_word a m (2 * r) * A r (2 * j + b) := by
  have h16 : j < 4 * wlanes sz := by omega
  have sum : ∀ y c, c < 2 → ∀ p, p ≤ 4 → field 16 (field 32 (sa5_sum sz y z c a m p) j) 0 =
      field 16 (field 32 y j) 0 + bsum (2 * p) fun r => sa5_word a m (2 * r) * A r (2 * j + c) := by
    intro y c hc p hp4
    induction p with
    | zero => exact (BitVec.add_zero _).symm
    | succ p ih =>
      have w : ∀ h, h < 2 → field 16 (load32 (a + BitVec.ofNat 64 (4 * p)) m) h =
          sa5_word a m (2 * (2 * p + h)) := fun h hh => by
        refine (field_load_nat_for (k := 2) (n := 32) _ m (by omega)).trans ?_
        rw [Arm.add_ofNat_add_ofNat, show 4 * p + 2 * h = 2 * (2 * p + h) by omega]
        rfl
      rw [Nat.mul_succ 2 p, bsum_succ, bsum_succ]
      simp only [sa5_sum, sa5_fields h16, field_add32, field_madd32, ih (by omega),
        hp j hj p (by omega) c hc 0 (by decide), hp j hj p (by omega) c hc 1 (by decide),
        w 0 (by decide), w 1 (by decide), Nat.add_zero, BitVec.add_assoc, BitVec.mul_comm (A _ _)]
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals simp only [sa5_out, sa5_fields h16, hm j h16, sa5_halves, sum _ 0 (by decide) 4
    (Nat.le_refl 4), sum _ 1 (by decide) 4 (Nat.le_refl 4)]

/-! ## The lists -/

/-- The list `is` is a pass of the loop of a block of `L` lanes. -/
def sa5_row (is : List instruction) (sz : vec_width) (L : Nat) : Prop :=
  ∀ v : wide_state,
    (wide_run is v).ev = [Stores (v.regs 10#4) (16 * L), Loads (v.regs 0#4 + 12#64) 4,
      Loads (v.regs 0#4 + 8#64) 4, Loads (v.regs 0#4 + 4#64) 4, Loads (v.regs 0#4) 4,
      Loads (v.regs 10#4) (16 * L)] ++ v.ev ∧
    (wide_run is v).regs 0#4 = v.regs 0#4 + v.regs 1#4 ∧
    (wide_run is v).regs 10#4 = v.regs 10#4 + v.regs 1#4 ∧
    (wide_run is v).zf = some (decide (v.regs 0#4 + v.regs 1#4 = v.regs 9#4)) ∧
    (wide_run is v).mem = sa5_store L (v.regs 10#4)
      (sa5_out sz (sa5_load L (v.regs 10#4) v.mem) v.zmm (v.regs 0#4) v.mem) v.mem ∧
    (∀ i : BitVec 4, i ≠ 0#4 → i ≠ 10#4 → (wide_run is v).regs i = v.regs i) ∧
    ∀ j : BitVec 5, 16 ≤ j.toNat → (wide_run is v).zmm j = v.zmm j

/-- The list `is` is the head of a block of `L` lanes. -/
def sa5_head (is : List instruction) (sz : vec_width) (L : Nat) : Prop :=
  ∀ (v : wide_state) (a : BitVec 64) (o t : Nat), v.regs 2#4 = a + BitVec.ofNat 64 o →
    v.regs 8#4 = BitVec.ofNat 64 t → sa5_mask sz v.zmm →
    (wide_run is v).ev = ((List.range 8).reverse.map fun r =>
      Loads (a + BitVec.ofNat 64 (o + r * t)) (16 * L)) ++ v.ev ∧
    (wide_run is v).regs 0#4 = v.regs 6#4 ∧ (wide_run is v).regs 10#4 = v.regs 7#4 ∧
    (wide_run is v).mem = v.mem ∧ (wide_run is v).zmm 31#5 = v.zmm 31#5 ∧
    sa5_pairs L (fun r j => sa5_word a v.mem (o + r * t + 2 * j)) (wide_run is v).zmm ∧
    ∀ i : BitVec 4, i ≠ 0#4 → i ≠ 10#4 → (wide_run is v).regs i = v.regs i

theorem sa5_heads :
    sa5_head frodo_sa5_head_ymm V512 2 ∧ sa5_head frodo_sa5_head_zmm V512 4 := by
  refine ⟨fun v a o t h2 h8 hm => ?_, fun v a o t h2 h8 hm => ?_⟩
  all_goals
    refine ⟨?_, rfl, rfl, wide_run_keeps_mem (by decide) v, wide_run_keeps_vec (by decide) v,
      fun j hj => ?_, fun i h h' => wide_run_keeps_gpr (by revert i; decide +kernel) v⟩
  all_goals
    obtain ⟨r, z, zf, m, ev⟩ := v
    dsimp only at h2 h8 hm
    rw [file16_eta r, file32_eta z, h2, h8]
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
      Nat.reduceAdd, Nat.reduceMul, true_and, frodo_sa5_head_zmm, frodo_sa5_head_ymm]
    wide_eval id [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Arm.add_ofNat_add_ofNat, sa5_load_eq,
      Nat.add_assoc, ← Nat.add_mul, Nat.reduceAdd, Nat.zero_mul, Nat.zero_add]
  all_goals first
    | have h16 : j < 4 * wlanes V512 := Nat.lt_of_lt_of_le hj (by decide)
      simp only [sa5_fields h16, hm j h16, sa5_halves, sa5_word_offset, Nat.add_assoc, and_self,
        sa5_load_word (by decide) _ _ hj Nat.zero_lt_two,
        sa5_load_word (by decide) _ _ hj Nat.one_lt_two]
    | simp [List.range_succ]

/-! ## A call -/

/-- The arguments of a call and the memory before it. -/
structure sa5_call where
  out : BitVec 64
  /-- The small matrix. -/
  s : BitVec 64
  /-- The eight rows. -/
  rows : BitVec 64
  /-- The first column of the small matrix. -/
  first : Nat
  /-- The count of columns. -/
  n : Nat
  /-- The distance of the rows. -/
  stride : Nat
  /-- The memory before the call. -/
  m0 : Memory

namespace sa5_call

variable (c : sa5_call)

def ok : Prop :=
  (valid_n c.n ∧ c.first + 8 ≤ c.n ∧ 2 * c.n ≤ c.stride ∧ c.stride ≤ 4096) ∧
    no_overlap (c.s, 16 * c.n) (c.out, 16 * c.n) ∧
    no_overlap (c.rows, 8 * c.stride) (c.out, 16 * c.n)

abbrev rr : List (BitVec 64 × Nat) := [(c.s, 16 * c.n), (c.rows, 8 * c.stride), (c.out, 16 * c.n)]

abbrev ws : List (BitVec 64 × Nat) := [(c.out, 16 * c.n)]

/-- What a call adds to entry `j` of row `k`. -/
def added (k j : Nat) : BitVec 16 :=
  bsum 8 fun r => sa5_word c.s c.m0 (2 * (k * c.n + c.first + r)) *
    sa5_word c.rows c.m0 (r * c.stride + 2 * j)

/-- The columns below `col` are done, and the next `w` columns of the rows below `u`. -/
def mem (col w u : Nat) (m : Memory) : Prop :=
  agrees_outside c.ws c.m0 m ∧ ∀ k j, k < 8 → j < c.n →
    sa5_word c.out m (2 * (k * c.n + j)) = sa5_word c.out c.m0 (2 * (k * c.n + j)) +
      if j < col ∨ j < col + w ∧ k < u then c.added k j else 0#16

/-- The registers that no block changes. -/
def fixed (sz : vec_width) (r : BitVec 4 → BitVec 64) (z : BitVec 5 → BitVec 512) : Prop :=
  r 1#4 = BitVec.ofNat 64 (2 * c.n) ∧ r 6#4 = c.s + BitVec.ofNat 64 (2 * c.first) ∧
    r 8#4 = BitVec.ofNat 64 c.stride ∧ r 9#4 = c.s + BitVec.ofNat 64 (2 * (8 * c.n + c.first)) ∧
    r 11#4 = c.rows + BitVec.ofNat 64 (2 * c.n) ∧ sa5_mask sz z

/-- The registers in the block at column `col`. -/
def top (sz : vec_width) (col : Nat) (r : BitVec 4 → BitVec 64) (z : BitVec 5 → BitVec 512) :
    Prop :=
  r 7#4 = c.out + BitVec.ofNat 64 (2 * col) ∧ r 2#4 = c.rows + BitVec.ofNat 64 (2 * col) ∧
    c.fixed sz r z

variable {c}

/-- The head and the loop of a block keep those registers. -/
theorem top_kept {col : Nat} {r r' : BitVec 4 → BitVec 64} {z z' : BitVec 5 → BitVec 512}
    (h : c.top sz col r z) (hr : ∀ i : BitVec 4, i ≠ 0#4 → i ≠ 10#4 → r' i = r i)
    (hz : z' 31#5 = z 31#5) : c.top sz col r' z' := by
  simpa (disch := decide) only [top, fixed, sa5_mask, hr, hz] using h

/-- A word of a region that is only read. -/
theorem word_kept {m : Memory} (h : agrees_outside c.ws c.m0 m) {a : BitVec 64} {len o : Nat}
    (hno : no_overlap (a, len) (c.out, 16 * c.n)) (ho : o + 2 ≤ len) :
    sa5_word a m o = sa5_word a c.m0 o :=
  congrArg (BitVec.ofNat 16)
    (load_nat_of_agrees_outside_offset h (List.forall_mem_singleton.2 hno) o 2 ho)

end sa5_call

/-- Two addresses from one base are equal where their offsets are. -/
theorem sa5_address_eq (a : BitVec 64) {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 j ↔ i = j := by
  rw [BitVec.add_right_inj, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

variable {c : sa5_call} (hc : c.ok) {pc : Nat} {sp : BitVec 64}

include hL hsz hc in
/-- The output after pass `u` of the block at column `col`. -/
theorem sa5_pass {col u k j : Nat} (hcol : col + 8 * L ≤ c.n) (hu : u < 8)
    {z : BitVec 5 → BitVec 512} {m : Memory} (hz : sa5_mask sz z)
    (hp : sa5_pairs L (fun r j => sa5_word c.rows c.m0 (r * c.stride + 2 * (col + j))) z)
    (hm : c.mem col (8 * L) u m) (hk : k < 8) (hj : j < c.n) :
    sa5_word c.out (sa5_store L (c.out + BitVec.ofNat 64 (2 * (u * c.n + col)))
      (sa5_out sz (sa5_load L (c.out + BitVec.ofNat 64 (2 * (u * c.n + col))) m) z
        (c.s + BitVec.ofNat 64 (2 * (u * c.n + c.first))) m) m) (2 * (k * c.n + j)) =
      sa5_word c.out c.m0 (2 * (k * c.n + j)) +
        if j < col ∨ j < col + 8 * L ∧ k < u + 1 then c.added k j else 0#16 := by
  obtain ⟨⟨hn, hf, -, -⟩, hno, -⟩ := hc
  have old := hm.2 k j hk hj
  have hit : (2 * (u * c.n + col) ≤ 2 * (k * c.n + j) ∧
      2 * (k * c.n + j) < 2 * (u * c.n + col) + 16 * L ↔ k = u ∧ col ≤ j ∧ j < col + 8 * L) ∧
      k * c.n ≤ 7 * c.n ∧ u * c.n ≤ 7 * c.n ∧ c.n ≤ 1344 := by
    rcases hn with h | h | h <;> rw [h] at hj hcol ⊢ <;> omega
  obtain ⟨hit, hk7, hu7, hn7⟩ := hit
  rw [sa5_store_word hL _ _ _ (by omega) (by omega) (by omega)]
  simp only [hit]
  clear hit
  split
  · rename_i h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨d, b, hb, rfl⟩ : ∃ d b, b < 2 ∧ j = col + (2 * d + b) :=
      ⟨(j - col) / 2, (j - col) % 2, by omega, by omega⟩
    rw [ite_eq_right (by omega), BitVec.add_zero] at old
    rw [show (2 * (k * c.n + (col + (2 * d + b))) - 2 * (k * c.n + col)) / 2 = 2 * d + b by omega,
      ← field_field (w := 32) rfl _ _ hb, ite_eq_left (by omega),
      sa5_out_word hsz hz hp _ _ _ (by omega) hb, sa5_load_word hL _ _ (by omega) hb,
      sa5_word_offset, ← old, ← Nat.mul_add, Nat.add_assoc]
    refine congrArg _ (bsum_congr fun r hr => ?_)
    rw [sa5_word_offset, sa5_call.word_kept hm.1 hno (by omega), ← Nat.mul_add]
  · rw [old]
    exact congrArg _ (ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl)

include hL hsz hc in
/-- The head and the loop of a block, before a program. -/
theorem sa5_block {hd row : List instruction} (hh : sa5_head hd sz L) (hr : sa5_row row sz L)
    {col o1 o2 : Nat} (hcol : col + 8 * L ≤ c.n) {q : prog} {R : wide_state → Prop}
    {v : wide_state} (ht : c.top sz col v.regs v.zmm) (hm : c.mem col 0 0 v.mem)
    (hq : ∀ x, c.top sz col x.regs x.zmm → c.mem (col + 8 * L) 0 0 x.mem →
      reaches ⟨pc, sp, 0⟩ c.rr c.ws q x R) :
    reaches ⟨pc, sp, 0⟩ c.rr c.ws (.seq (.run hd) (.seq (.loop o1 o2 (.run row)) q)) v R := by
  have ⟨⟨hn, hf, hs, hs'⟩, _, hno'⟩ := hc
  unfold valid_n at hn
  have h7 : ∀ k t, k < 8 → k * t ≤ 7 * t := fun k t h => Nat.mul_le_mul_right t (by omega)
  let I (u : Nat) (r : BitVec 4 → BitVec 64) (z : BitVec 5 → BitVec 512) (m : Memory) : Prop :=
    c.top sz col r z ∧ r 0#4 = c.s + BitVec.ofNat 64 (2 * (u * c.n + c.first)) ∧
      r 10#4 = c.out + BitVec.ofNat 64 (2 * (u * c.n + col)) ∧
      sa5_pairs L (fun r j => sa5_word c.rows c.m0 (r * c.stride + 2 * (col + j))) z ∧
      c.mem col (8 * L) u m
  obtain ⟨e0, r0, r10, m0, z0, p0, k0⟩ := hh v _ _ _ ht.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2.2.2
  refine reaches_seq (M := fun y => I 0 y.regs y.zmm y.mem) (reaches_run [] e0 ?_ nofun fun _ => ?_)
    fun y _ hy => reaches_seq (reaches_loop (n := 8) I (by decide) ?_ hy) fun w _ hw =>
      hq w hw.1 ⟨hw.2.2.2.2.1, fun k j hk hj => (hw.2.2.2.2.2 k j hk hj).trans ?_⟩
  · refine inbounds_loads fun i hi => ?_
    have := h7 i c.stride (List.mem_range.1 (List.mem_reverse.1 hi))
    exact inside_offset (n := 8 * c.stride) (by simp) (by omega)
  · refine ⟨sa5_call.top_kept ht k0 z0, by rw [r0, ht.2.2.2.1, Nat.zero_mul, Nat.zero_add],
      by rw [r10, ht.1, Nat.zero_mul, Nat.zero_add], fun j hj p hp b hb h hh => ?_, ?_⟩
    · have := h7 (2 * p + h) c.stride (by omega)
      refine (p0 j hj p hp b hb h hh).trans ((sa5_call.word_kept hm.1 hno' (by omega)).trans ?_)
      exact congrArg _ (by omega)
    · rw [m0]
      exact ⟨hm.1, fun k j hk hj => by simp only [hm.2 k j hk hj, Nat.not_lt_zero, and_false]⟩
  · rintro u y hu ⟨it, i0, i10, ip, im⟩
    obtain ⟨e1, r0, r10, zf, m1, k1, z1⟩ := hr y
    have hu7 := h7 u c.n hu
    have hu1 : (u + 1) * c.n = u * c.n + c.n := Nat.succ_mul _ _
    simp only [i0, i10, it.2.2.1, it.2.2.2.2.2.1, Arm.add_ofNat_add_ofNat] at e1 r0 r10 zf m1
    refine reaches_run c.ws e1 ?_ (fun _ h => ⟨h, no_overlap_empty _ _⟩) fun hag =>
      ⟨⟨sa5_call.top_kept it k1 (z1 _ (by decide)), r0.trans (by congr 2; omega),
        r10.trans (by congr 2; omega), fun j hj p hp b hb => ?_,
        agrees_outside_trans im.1 hag, fun k j hk hj => ?_⟩, ?_⟩
    · simp only [inbounds_store_iff, inbounds_load_iff, trace_within_nil, and_true]
      refine ⟨inside_offset (n := 16 * c.n) (by simp) (by omega), ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact inside_offset (n := 16 * c.n) (by simp) (by omega)
    · rw [z1 _ (by rw [BitVec.toNat_ofNat]; omega)]
      exact ip j hj p hp b hb
    · rw [m1]
      exact sa5_pass hL hsz hc hcol hu it.2.2.2.2.2.2.2 ip im hk hj
    · rw [zf, Option.some.injEq, decide_eq_decide, sa5_address_eq _ (by omega) (by omega)]
      rcases hn with h | h | h <;> rw [h] <;> omega
  · exact congrArg _ (ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl)

/-- The program of a variant, from the lists of its two inner loops. -/
def sa5_prog (ry rz : List instruction) (o1 o2 o3 o4 o5 o6 o7 : Nat) : prog :=
  .seq (.run frodo_sa5_start) <|
  .seq (.skip false o1 o2 <|
    .seq (.run frodo_sa5_head_ymm) <| .seq (.loop o3 o4 <| .run ry) <| .run frodo_sa5_end_ymm) <|
  .seq (.loop o2 o5 <|
    .seq (.run frodo_sa5_head_zmm) <| .seq (.loop o6 o7 <| .run rz) <| .run frodo_sa5_end_zmm) <|
  .run frodo_leave_evex

/-- The start: the fixed registers, and whether sixteen columns go first. -/
theorem sa5_start (hn : valid_n c.n) (v : wide_state)
    (hv : called [c.out, c.s + BitVec.ofNat 64 (2 * c.first), c.rows, BitVec.ofNat 64 c.n,
      BitVec.ofNat 64 c.stride] sp v.regs) :
    c.top V512 0 (wide_run frodo_sa5_start v).regs (wide_run frodo_sa5_start v).zmm ∧
      (wide_run frodo_sa5_start v).zf = some (decide (c.n % 32 = 0)) := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  obtain ⟨h7, h6, h2, h1, h8⟩ : r 7#4 = c.out ∧ r 6#4 = c.s + BitVec.ofNat 64 (2 * c.first) ∧
      r 2#4 = c.rows ∧ r 1#4 = BitVec.ofNat 64 c.n ∧ r 8#4 = BitVec.ofNat 64 c.stride := by
    simpa [arg_regs] using hv.2
  rw [file16_eta r, file32_eta z, h7, h6, h2, h1, h8]
  unfold sa5_call.top sa5_call.fixed sa5_mask
  wide_eval frodo_sa5_start [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Arm.add_ofNat_add_ofNat,
    Nat.mul_zero, ← Nat.two_mul, Nat.one_mul, true_and]
  refine ⟨⟨by congr 2; omega, fun j hj => ?_⟩, ?_⟩
  · simp only [sa5_fields (sz := V512) hj, sa5_ones]
  rcases hn with h | h | h <;> rw [h] <;> rfl

include hc in
theorem sa5_run {ry rz : List instruction} (hy : sa5_row ry V512 2)
    (hz : sa5_row rz V512 4) {o1 o2 o3 o4 o5 o6 o7 : Nat} (v : wide_state) (hm : v.mem = c.m0)
    (hv : called [c.out, c.s + BitVec.ofNat 64 (2 * c.first), c.rows, BitVec.ofNat 64 c.n,
      BitVec.ofNat 64 c.stride] sp v.regs) :
    reaches ⟨pc, sp, 0⟩ c.rr c.ws (sa5_prog ry rz o1 o2 o3 o4 o5 o6 o7) v fun w =>
      high_zero w.zmm ∧ c.mem c.n 0 0 w.mem := by
  have hn := hc.1.1
  obtain ⟨t0, zf⟩ := sa5_start hn v hv
  unfold valid_n at hn
  let I (u : Nat) (r : BitVec 4 → BitVec 64) (z : BitVec 5 → BitVec 512) (m : Memory) : Prop :=
    c.top V512 (c.n % 32 + 32 * u) r z ∧ c.mem (c.n % 32 + 32 * u) 0 0 m
  refine reaches_seq (M := fun x => c.top V512 0 x.regs x.zmm ∧ c.mem 0 0 0 x.mem ∧
      x.zf = some (decide (c.n % 32 = 0)))
    (reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ => ⟨t0, ?_, zf⟩)
    fun x _ ⟨xt, xm, xz⟩ => reaches_seq (M := fun y => I 0 y.regs y.zmm y.mem) ?_ fun y _ hy =>
      reaches_seq (reaches_loop (n := c.n / 32) I (by omega) ?_ hy) fun w _ hw =>
        reaches_imp (leave_evex_run _ _ _ w) fun x _ hx => ⟨hx.1, ?_⟩
  · rw [wide_run_keeps_mem (by decide), hm]
    exact ⟨agrees_outside_refl _ _, fun k j _ _ => by rw [ite_eq_right (by omega), BitVec.add_zero]⟩
  · by_cases h : c.n % 32 = 0
    · exact reaches_over (by rw [xz, decide_eq_true h]; rfl) (by simp only [I, h]; exact ⟨xt, xm⟩)
    · have h16 : c.n % 32 = 16 := by omega
      refine reaches_into (by rw [xz, decide_eq_false h])
        (sa5_block (.inl rfl) (by decide) hc sa5_heads.1 hy (by omega) xt xm fun y yt ym =>
          reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ => ?_)
      simp only [I, h16]
      refine ⟨⟨?_, ?_, yt.2.2⟩, ym⟩
      · show y.regs 7#4 + 32#64 = _
        rw [yt.1, Arm.add_ofNat_add_ofNat]
      · show y.regs 2#4 + 32#64 = _
        rw [yt.2.1, Arm.add_ofNat_add_ofNat]
  · rintro u x hu ⟨xt, xm⟩
    refine sa5_block (.inr rfl) (by decide) hc sa5_heads.2 hz (by omega) xt xm fun y yt ym =>
      reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ =>
        ⟨⟨⟨?_, ?_, yt.2.2⟩, ym⟩, ?_⟩
    · show y.regs 7#4 + 64#64 = _
      rw [yt.1, Arm.add_ofNat_add_ofNat]
      rfl
    · show y.regs 2#4 + 64#64 = _
      rw [yt.2.1, Arm.add_ofNat_add_ofNat]
      rfl
    · show some (decide (y.regs 2#4 + 64#64 = y.regs 11#4)) = _
      rw [yt.2.1, yt.2.2.2.2.2.2.1, Arm.add_ofNat_add_ofNat, Option.some.injEq, decide_eq_decide,
        sa5_address_eq _ (by omega) (by omega)]
      omega
  · rw [hx.2.2]
    exact (show c.n % 32 + 32 * (c.n / 32) = c.n by omega) ▸ hw.2

/-- The two statements of a routine, from the run of its program. -/
theorem sa5_of_run {mc tmc : List (BitVec 8)} (hb : mc = [0xf3, 0x0f, 0x1e, 0xfa] ++ tmc)
    {p : prog} {o : Nat} (hok : routine_ok tmc p o 5 = true)
    (hk : ∀ i : BitVec 4, i = 4 ∨ i = 3 ∨ i = 5 ∨ 12 ≤ i.toNat → p.keeps_gpr i = true)
    (hp : ∀ (c : sa5_call) (pc : Nat) (sp : BitVec 64), c.ok → ∀ v : wide_state, v.mem = c.m0 →
      called [c.out, c.s + BitVec.ofNat 64 (2 * c.first), c.rows, BitVec.ofNat 64 c.n,
        BitVec.ofNat 64 c.stride] sp v.regs →
      reaches ⟨pc, sp, 0⟩ c.rr c.ws p v fun w => high_zero w.zmm ∧ c.mem c.n 0 0 w.mem) :
    rows_sa_correct mc 8 high_zero ∧ rows_sa_safe mc 8 := by
  have run : ∀ {out s rows first n stride pc sp}
      (_ : valid_n n ∧ first + 8 ≤ n ∧ 2 * n ≤ stride ∧ stride ≤ 4096)
      (_ : separate pc mc.length sp [(s, 16 * n), (rows, 8 * stride)] [(out, 16 * n)])
      (v : wide_state) (_ : called [out, s + BitVec.ofNat 64 (2 * first), rows, BitVec.ofNat 64 n,
        BitVec.ofNat 64 stride] sp v.regs),
      reaches ⟨pc + 4, sp, 0⟩ [(s, 16 * n), (rows, 8 * stride), (out, 16 * n)] [(out, 16 * n)]
        p v fun w => abi_kept v w ∧ high_zero w.zmm ∧
        sa5_call.mem ⟨out, s, rows, first, n, stride, v.mem⟩ n 0 0 w.mem :=
    fun h hs v hv => reaches_imp (hp ⟨_, _, _, _, _, _, v.mem⟩ _ _
      ⟨h, hs.2.2 _ (.head _) _ (.head _), hs.2.2 _ (.head _) _ (.tail _ (.head _))⟩
      v rfl hv) fun _ hw h => ⟨fun i hi => runs_keeps_abi hw hk i hi, h⟩
  refine ⟨fun out s rows first n stride S A B pc sp ra h hs => prog_correct hb hok rfl _ _
      (Post := fun m z m' => high_zero z ∧
        sa5_call.mem ⟨out, s, rows, first, n, stride, m⟩ n 0 0 m') hs.1 (run h hs) ?_,
    fun args pc sp ra => laid_events p o 0 args pc sp sp ra,
    fun e out s rows first n stride pc sp _ _ h hs ha => ?_⟩
  case refine_2 =>
    subst ha
    exact prog_safe hb hok rfl e (Post := fun m z m' => high_zero z ∧
      sa5_call.mem ⟨out, s, rows, first, n, stride, m⟩ n 0 0 m') hs.1 (run h hs)
  rintro m z m' ⟨rfl, rfl, rfl⟩ ⟨h0, -, h1⟩
  refine ⟨h0, adds_rows_of (ofInt_stored _ _) fun k j hk hj => ?_⟩
  have h7 : ∀ k t, k < 8 → k * t ≤ 7 * t := fun k t h => Nat.mul_le_mul_right t (by omega)
  have := h7 k n hk
  have h2 := h1 k j hk hj
  rw [ite_eq_left (.inl hj)] at h2
  rw [show place false n k j = k * n + j from rfl, w16_load_list out m' (by omega),
    w16_load_list out m (by omega)]
  refine h2.trans (congrArg _ (bsum_congr fun r hr => ?_))
  have := h7 r stride hr
  rw [w16_load_list s m (by omega), stored16_read rows m (by omega)]

/-- The two statements of a variant of 512 bits, from the lists of its inner loops. -/
theorem sa5_statements {mc tmc : List (BitVec 8)} (hb : mc = [0xf3, 0x0f, 0x1e, 0xfa] ++ tmc)
    {ry rz : List instruction} {o o1 o2 o3 o4 o5 o6 o7 : Nat}
    (hok : routine_ok tmc (sa5_prog ry rz o1 o2 o3 o4 o5 o6 o7) o 5 = true)
    (hk : ∀ i : BitVec 4, i = 4 ∨ i = 3 ∨ i = 5 ∨ 12 ≤ i.toNat →
      (sa5_prog ry rz o1 o2 o3 o4 o5 o6 o7).keeps_gpr i = true)
    (hy : sa5_row ry V512 2) (hz : sa5_row rz V512 4) :
    rows_sa_correct mc 8 high_zero ∧ rows_sa_safe mc 8 :=
  sa5_of_run hb hok hk fun _ _ _ hc => sa5_run hc hy hz

end FrodoAsm.X86

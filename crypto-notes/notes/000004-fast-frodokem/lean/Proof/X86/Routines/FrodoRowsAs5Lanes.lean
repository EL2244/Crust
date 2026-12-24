import Proof.Frodo.Sums
import Proof.X86.Routines.FrodoRowsAsVnniLaid
import Proof.X86.WideEval
import Proof.X86.WideLanes

/-!
# The values of the variants of `rows_as` for AVX-512

Register `4 r + c` sums products of row `r` and row `c` of `s` in the low halves of its fields of
32 bits below the length `sz`. The definitions say what each list of instructions leaves, and the
lemmas show it of lists of `frodo_rows_as_vnni`. A half of a pass is four rows by four of the eight
rows of `s`.
-/

namespace FrodoAsm.X86

open Frodo trace_event

/-- The sum of the low halves of the fields of 32 bits. -/
def as5_total (sz : vec_width) (x : BitVec 512) : BitVec 16 :=
  bsum (wlanes sz) fun l => bsum 4 fun e => field 16 (zlane x l) (2 * e)

/-- The product of word `i` from `p` and word `i` from `q`. -/
def as5_term (m : Memory) (p q : BitVec 64) (i : Nat) : BitVec 16 :=
  load16 (p + BitVec.ofNat 64 (2 * i)) m * load16 (q + BitVec.ofNat 64 (2 * i)) m

/-- The low half of each field of 32 bits is set. -/
def as5_mask (sz : vec_width) (x : BitVec 512) : Prop :=
  ∀ l, l < wlanes sz → zlane x l = 0x0000ffff0000ffff0000ffff0000ffff#128

/-- The two parts of the sum of row `r` and column `c`, after `frodo_as5_end`. -/
def as5_folded (x : BitVec 512) (r c : Nat) : BitVec 16 :=
  field 16 (zlane x (2 * (r % 2) + 1)) (4 * (r / 2) + c) +
    field 16 (zlane x (2 * (r % 2))) (4 * (r / 2) + c)

/-- The addresses of four rows, from those of the first and the third. -/
def as5_four (a d b : BitVec 64) : Nat → BitVec 64
  | 0 => a
  | 1 => a + d
  | 2 => b
  | _ => b + d

/-- A statement of four indices. -/
theorem as5_forall {P : Nat → Prop} : (∀ r, r < 4 → P r) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and,
    and_assoc]

theorem as5_total_zero (sz : vec_width) : as5_total sz 0#512 = 0#16 := by
  cases sz <;> decide +kernel

/-- A step adds the products of the words. -/
theorem as5_total_mac (sz : vec_width) (d a b : BitVec 512) :
    as5_total sz (wmap3 sz pdpwssd d a b) =
      as5_total sz d + bsum (8 * wlanes sz) fun j => field 16 a j * field 16 b j := by
  rw [as5_total, as5_total, bsum_blocks' 8, ← bsum_add_distrib]
  refine bsum_congr fun l hl => ?_
  rw [bsum_pairs 4, ← bsum_add_distrib]
  refine bsum_congr fun e he => ?_
  have low : ∀ x : BitVec 128, field 16 x (2 * e) = field 16 (field 32 x e) 0 := fun x =>
    (field_field (k := 2) (j := 0) rfl x e (by decide)).symm
  rw [zlane_wmap3 hl, low, field_pdpwssd he, field_add32, field_madd32, ← low]
  simp (disch := omega) only [field_field (v := 16) (w := 32) (k := 2) rfl,
    field_zlane (v := 16) (k := 8) rfl, Nat.add_zero]

/-- A step over 64 bytes. -/
theorem as5_total_512 (d : BitVec 512) (m : Memory) (p q : BitVec 64) :
    as5_total V512 (wmap3 V512 pdpwssd d (load512 p m) (load512 q m)) =
      as5_total V512 d + bsum 32 (as5_term m p q) := by
  rw [as5_total_mac]
  exact congrArg _ (bsum_congr fun j hj => by rw [field16_read512 hj, field16_read512 hj]; rfl)

/-- A step over 32 bytes under zeros. -/
theorem as5_total_256 {sz : vec_width} (h : 2 ≤ wlanes sz) (d : BitVec 512) (m : Memory)
    (p q : BitVec 64) :
    as5_total sz (wmap3 sz pdpwssd d (wlow V256 (zero_ext (load256 p m)))
      (wlow V256 (zero_ext (load256 q m)))) =
      as5_total sz d + bsum 16 (as5_term m p q) := by
  have low : ∀ a j, j < 16 → field 16 (wlow V256 (zero_ext (load256 a m))) j =
      load16 (a + BitVec.ofNat 64 (2 * j)) m := fun a j hj => by
    rw [field_eq_zlane (k := 8) rfl, zlane_wlow (sz := V256) (Nat.div_lt_of_lt_mul hj),
      ← field_eq_zlane (k := 8) rfl, field_zx _ (by omega), field16_read256 hj]
  rw [as5_total_mac, bsum_of_zero_tail (m := 16) (by omega) fun j hj _ => ?_]
  · exact congrArg _ (bsum_congr fun j hj => by rw [low _ _ hj, low _ _ hj]; rfl)
  · rw [field_eq_zlane (k := 8) rfl, wlow, zlane_wjoin_above (sz := V256)
      ((Nat.le_div_iff_mul_le (by decide)).2 hj)]
    simp [field, bits_at]

section words
variable {j : Nat} (h : j < 8) (x y : BitVec 128)
include h

/-- A word of the low halves of `x` under those of `y`. -/
theorem as5_blend : field 16 (truth_table 0xe4#8 x (pslld 16 y)
    0x0000ffff0000ffff0000ffff0000ffff#128) j =
      field 16 (if j % 2 = 0 then x else y) (j / 2 * 2) := by
  have h1 : ∀ a b : BitVec 16, truth_table 0xe4#8 a b 0xffff#16 = a ∧
      truth_table 0xe4#8 a b 0#16 = b := fun a b => by
    have one : ∀ i, i < 16 → (0xffff#16).getLsbD i = true := by decide
    constructor <;> refine BitVec.eq_of_getLsbD_eq fun i hi => ?_ <;>
      simp only [getLsbD_truth_table, hi, one, BitVec.getLsbD_zero] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  have h2 : ∀ a : BitVec 32, field 16 (a <<< 16) 1 = field 16 a 0 := fun a =>
    BitVec.eq_of_getLsbD_eq fun i hi => by
      simp only [getLsbD_field, BitVec.getLsbD_shiftLeft, hi]
      simp [show 16 + i < 32 by omega, show ¬16 + i < 16 by omega]
  have h3 : ∀ j, j < 8 → field 16 0x0000ffff0000ffff0000ffff0000ffff#128 j =
      if j % 2 = 0 then 0xffff#16 else 0#16 := by decide
  rw [field_truth_table (by omega), h3 j h]
  split
  · rw [(h1 _ _).1, show j / 2 * 2 = j by omega]
  · rw [(h1 _ _).2, show j = 2 * (j / 2) + 1 by omega, ← field_field (w := 32) rfl _ _ (by decide),
      field_pslld (by omega), h2, field_field (k := 2) rfl _ _ (by decide)]
    exact congrArg _ (by omega)

/-- A word of `punpckldq` and of `punpckhdq`. -/
theorem as5_dq : field 16 (punpckdq 0 x y) j =
      field 16 (if j / 2 % 2 = 0 then x else y) (j / 4 * 2 + j % 2) ∧
    field 16 (punpckdq 64 x y) j =
      field 16 (if j / 2 % 2 = 0 then x else y) (4 + j / 4 * 2 + j % 2) := by
  have e : ∀ z : BitVec 128, field 16 z j = field 16 (field 32 z (j / 2)) (j % 2) := fun z => by
    rw [field_field (k := 2) rfl _ _ (by omega), Nat.div_add_mod]
  rw [e, e, field_punpckldq (by omega), field_punpckhdq (by omega)]
  split <;> constructor <;> rw [field_field (k := 2) rfl _ _ (by omega)] <;>
    exact congrArg _ (by omega)

/-- A word of `punpcklqdq` and of `punpckhqdq`. -/
theorem as5_qdq : field 16 (punpckqdq 0 x y) j = field 16 (if j / 4 = 0 then x else y) (j % 4) ∧
    field 16 (punpckqdq 64 x y) j = field 16 (if j / 4 = 0 then x else y) (4 + j % 4) := by
  have e : ∀ z : BitVec 128, field 16 z j = field 16 (field 64 z (j / 4)) (j % 4) := fun z => by
    rw [field_field (k := 4) rfl _ _ (by omega), Nat.div_add_mod]
  rw [e, e, field_punpcklqdq (by omega), field_punpckhqdq (by omega)]
  split <;> constructor <;> rw [field_field (k := 4) rfl _ _ (by omega)] <;>
    exact congrArg _ (by omega)

end words

/-- What a list of products of `k` columns does. -/
def as5_pass (is : List instruction) (sz : vec_width) (k : Nat) : Prop :=
  ∀ v : wide_state,
    (wide_run is v).ev = [Loads (v.regs 10#4 + v.regs 1#4) (2 * k),
      Loads (v.regs 10#4) (2 * k), Loads (v.regs 6#4 + v.regs 1#4) (2 * k),
      Loads (v.regs 6#4) (2 * k), Loads (v.regs 0#4 + v.regs 8#4) (2 * k),
      Loads (v.regs 0#4) (2 * k), Loads (v.regs 2#4 + v.regs 8#4) (2 * k),
      Loads (v.regs 2#4) (2 * k)] ++ v.ev ∧ (wide_run is v).mem = v.mem ∧
    (∀ i ∈ [0#4, 2#4, 6#4, 10#4], (wide_run is v).regs i = v.regs i + BitVec.ofNat 64 (2 * k)) ∧
    (∀ i ∈ [1#4, 7#4, 8#4, 9#4, 11#4], (wide_run is v).regs i = v.regs i) ∧
    (wide_run is v).zmm 30#5 = v.zmm 30#5 ∧ (wide_run is v).zmm 31#5 = v.zmm 31#5 ∧
    (k = 8 * wlanes sz →
      (wide_run is v).zf = some (decide (v.regs 2#4 + BitVec.ofNat 64 (2 * k) = v.regs 11#4))) ∧
    ∀ r, r < 4 → ∀ c, c < 4 → as5_total sz ((wide_run is v).zmm (BitVec.ofNat 5 (4 * r + c))) =
      as5_total sz (v.zmm (BitVec.ofNat 5 (4 * r + c))) + bsum k (as5_term v.mem
        (as5_four (v.regs 2#4) (v.regs 8#4) (v.regs 0#4) r)
        (as5_four (v.regs 6#4) (v.regs 1#4) (v.regs 10#4) c))

/-- A list without a store, which keeps the registers `gs` and `zs`. -/
def as5_quiet (is : List instruction) (gs : List (BitVec 4)) (zs : List (BitVec 5))
    (v : wide_state) : Prop :=
  (wide_run is v).mem = v.mem ∧ (∀ i ∈ gs, (wide_run is v).regs i = v.regs i) ∧
    ∀ i ∈ zs, (wide_run is v).zmm i = v.zmm i

theorem as5_quiet_of {is : List instruction} {gs : List (BitVec 4)} {zs : List (BitVec 5)}
    (h : is.all (fun i => (wide_op i).keeps_mem) = true ∧
      (∀ r ∈ gs, is.all (fun i => (wide_op i).keeps_gpr r) = true) ∧
      ∀ r ∈ zs, is.all (fun i => (wide_op i).keeps_vec r) = true) (v : wide_state) :
    as5_quiet is gs zs v :=
  ⟨wide_run_keeps_mem h.1 v, fun r hr => wide_run_keeps_gpr (h.2.1 r hr) v,
    fun r hr => wide_run_keeps_vec (h.2.2 r hr) v⟩

def as5_starts (is : List instruction) (sz : vec_width) : Prop :=
  ∀ v : wide_state, (wide_run is v).ev = [] ++ v.ev ∧
    (wide_run is v).regs 1#4 = v.regs 1#4 + v.regs 1#4 ∧
    (wide_run is v).regs 9#4 = v.regs 9#4 >>> 1 ∧ as5_mask sz ((wide_run is v).zmm 31#5) ∧
    as5_quiet is [8#4, 2#4, 6#4, 7#4] [] v

/-- What the head of a half does: the sums are zero. -/
def as5_heads (is : List instruction) (sz : vec_width) : Prop :=
  ∀ v : wide_state, as5_quiet is [1#4, 8#4, 2#4, 6#4, 7#4, 9#4] [31#5] v ∧
    (wide_run is v).regs 10#4 = v.regs 6#4 + 2#64 * v.regs 1#4 ∧
    (wide_run is v).regs 0#4 = v.regs 2#4 + 2#64 * v.regs 8#4 ∧ ∀ r, r < 4 → ∀ c, c < 4 →
      as5_total sz ((wide_run is v).zmm (BitVec.ofNat 5 (4 * r + c))) = 0#16

/-- What the end of a half does: `F` finds the sixteen sums in register 0. -/
def as5_ends (is : List instruction) (sz : vec_width) (F : BitVec 512 → Nat → Nat → BitVec 16) :
    Prop :=
  ∀ v : wide_state, as5_mask sz (v.zmm 31#5) → as5_quiet is [1#4, 8#4, 7#4] [30#5, 31#5] v ∧
    (wide_run is v).ev = [] ++ v.ev ∧ (wide_run is v).regs 6#4 = v.regs 10#4 + v.regs 1#4 ∧
    (wide_run is v).regs 2#4 = v.regs 2#4 - v.regs 1#4 ∧
    (wide_run is v).regs 9#4 = v.regs 9#4 - 1#64 ∧
    (wide_run is v).zf = some (decide (v.regs 9#4 - 1#64 &&& 1#64 = 0#64)) ∧
    ∀ r, r < 4 → ∀ c, c < 4 →
      F ((wide_run is v).zmm 0#5) r c = as5_total sz (v.zmm (BitVec.ofNat 5 (4 * r + c)))

/-- What the store of four rows of the product does. -/
def as5_stores (is : List instruction) (F : BitVec 512 → Nat → Nat → BitVec 16) : Prop :=
  ∀ v : wide_state, (∀ i ∈ [1#4, 8#4, 9#4], (wide_run is v).regs i = v.regs i) ∧
    (wide_run is v).zmm 31#5 = v.zmm 31#5 ∧
    (∃ evs, (wide_run is v).ev = evs ++ v.ev ∧ ∀ rr ws,
      (∀ o k, o + k ≤ 64 → inside (v.regs 7#4 + BitVec.ofNat 64 o) k ws) →
      trace_within evs rr ws) ∧
    (wide_run is v).regs 6#4 = v.regs 6#4 - v.regs 1#4 <<< 3 ∧
    (wide_run is v).regs 2#4 = v.regs 2#4 + 4#64 * v.regs 8#4 ∧
    (wide_run is v).regs 7#4 = v.regs 7#4 + 64#64 ∧
    (wide_run is v).zf = some (decide (v.regs 9#4 = 0#64)) ∧
    ∀ r, r < 4 → ∀ k, k < 8 →
      load16 (v.regs 7#4 + BitVec.ofNat 64 (2 * (8 * r + k))) (wide_run is v).mem =
        F (if k < 4 then v.zmm 30#5 else v.zmm 0#5) r (k % 4)

/-- The mask, from any lane. -/
theorem as5_ones (x : BitVec 128) :
    psrld 16 (truth_table 0xff#8 x x x) = 0x0000ffff0000ffff0000ffff0000ffff#128 := by
  have h : truth_table 0xff#8 x x x = BitVec.allOnes 128 :=
    BitVec.eq_of_getLsbD_eq fun i hi => by
      simp only [getLsbD_truth_table, hi, BitVec.getLsbD_allOnes]
      cases x.getLsbD i <;> rfl
  rw [h]
  decide +kernel

theorem as5_start_run : as5_starts frodo_as5_start V512 := fun v =>
  ⟨rfl, rfl, rfl, fun _ hl => (zlane_wmap1 hl _ _).trans
    ((congrArg _ (zlane_wmap3 hl _ _ _ _)).trans (as5_ones _)), as5_quiet_of (by decide +kernel) v⟩

theorem as5_head_run : as5_heads frodo_as5_head V512 := by
  refine fun v => ⟨as5_quiet_of (by decide +kernel) v, ?_⟩
  obtain ⟨r, z, zf, m, ev⟩ := v
  rw [file16_eta r, file32_eta z]
  simp only [as5_forall, Nat.reduceMul, Nat.reduceAdd]
  wide_eval frodo_as5_head [as5_total_zero, and_self]

/-- The end of a half: each sum is in two parts. -/
theorem as5_end_run : as5_ends frodo_as5_end V512 as5_folded := by
  refine fun v h => ⟨as5_quiet_of (by decide +kernel) v, ?_⟩
  obtain ⟨r, z, zf, m, ev⟩ := v
  obtain ⟨h0, h1, h2, h3⟩ := as5_forall.1 h
  rw [file16_eta r, file32_eta z]
  simp only [as5_forall, Nat.reduceMul, Nat.reduceAdd] at h0 h1 h2 h3 ⊢
  wide_eval frodo_as5_end [true_and, List.nil_append]
  simp (disch := decide) only [as5_folded, as5_total, wlanes, bsum_four, zlane_wmap1, zlane_wmap2,
    zlane_wmap3, zlane_shufi64x2, field_paddw, h0, h1, h2, h3, as5_blend, as5_dq, as5_qdq,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.reduceLT,
    Nat.reduceEqDiff, BitVec.reduceToNat, ↓reduceIte]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> ac_rfl

theorem as5_store_run : as5_stores frodo_as5_store as5_folded := by
  refine fun v => ⟨fun i hi => wide_run_keeps_gpr (by revert i; decide +kernel) v,
    wide_run_keeps_vec (by decide +kernel) v, ⟨[Stores (v.regs 7#4 + 0#64) 64], rfl,
      fun _ _ h => inbounds_store_iff.2 ⟨h 0 64 (by decide), trace_within_nil _ _⟩⟩, ?_⟩
  obtain ⟨g, z, zf, m, ev⟩ := v
  rw [file16_eta g, file32_eta z]
  wide_eval frodo_as5_store [true_and]
  intro r hr k hk
  rw [read16_write512 (by omega), ← field_zlane (k := 8) rfl _ _ hk]
  revert r k
  simp (disch := decide) only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff,
    implies_true, as5_folded, zlane_wmap2, zlane_shufi64x2, field_paddw,
    as5_qdq, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow,
    Nat.reduceLT, Nat.reduceEqDiff, BitVec.reduceToNat, ↓reduceIte, and_self]

end FrodoAsm.X86

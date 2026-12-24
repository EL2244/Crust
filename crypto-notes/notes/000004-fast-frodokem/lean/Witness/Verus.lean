import Lean.Elab.Tactic.Basic
import Proof.Frodo.Contracts
import Proof.Verus.Products
import Witness.AesFips197Vectors
import Witness.Frodo
import Witness.FrodoSample

/-!
# Tests of the translation from Verus

vstd's lemmas of sequences, known answers that the kernel computes with the translated definitions,
arguments that meet each `requires`, and outputs that an `ensures` refuses.
-/

namespace FrodoAsm.Witness.Verus

open FrodoAsm.Verus

/-! ## vstd's lemmas hold of `Spec/Verus.lean` -/

section
variable [U : Unspecified]

theorem index_lt {A : Type} [Inhabited A] (s : List A) {i : Int} (h0 : 0 ≤ i)
    (h : i.toNat < s.length) : Seq.index s i = s[i.toNat] := by
  simp [Seq.index, h0, h]

theorem subrange_index : lemma_seq_subrange_index := fun s j k i h hi => by
  simp only [Seq.len] at h
  rw [Seq.subrange, ite_eq_left h, index_lt _ hi.1 (by simp; omega), index_lt _ (by omega) (by omega)]
  simp only [List.getElem_drop, List.getElem_take]
  congr 1; omega

omit U in
theorem seq_new_len : lemma_seq_new_len := fun _ _ => length_new _ _

theorem seq_new_index : lemma_seq_new_index := fun len f i h => by
  rw [index_lt _ h.1 (by rw [length_new]; omega)]
  simp [Seq.new, Int.toNat_of_nonneg h.1]

omit U in
theorem seq_add_len : lemma_seq_add_len := fun _ _ => List.length_append

theorem seq_add_index1 : lemma_seq_add_index1 := fun s t i h => by
  simp only [Seq.len] at h
  by_cases h0 : 0 ≤ i
  · rw [index_lt s h0 (by omega), Seq.add, index_lt _ h0 (by simp; omega),
      List.getElem_append_left]
  · simp [Seq.index, h0]

theorem seq_add_index2 : lemma_seq_add_index2 := fun s t i h => by
  simp only [Seq.len] at h ⊢
  rw [Seq.add, index_lt _ (by omega) (by simp; omega), index_lt t (by omega) (by omega),
    List.getElem_append_right (by omega)]
  congr 1; omega

theorem seq_subrange_len : lemma_seq_subrange_len := fun s j k h => by
  simp only [Seq.len] at h ⊢
  rw [Seq.subrange, ite_eq_left h, List.length_drop, List.length_take]; omega

theorem seq_two_subranges_index : lemma_seq_two_subranges_index := fun s j k1 k2 i h1 h2 h3 h4 => by
  rw [subrange_index s j k1 i h1 h3, subrange_index s j k2 i h2 h4]

omit U in
theorem seq_update_len : lemma_seq_update_len := fun s i a => by
  simp only [Seq.len, Seq.update]; split <;> simp

theorem seq_update_same : lemma_seq_update_same := fun s i a h => by
  simp only [Seq.len] at h
  rw [Seq.update, ite_eq_left h.1, index_lt _ h.1 (by simp; omega), List.getElem_set_self]

theorem seq_update_different : lemma_seq_update_different := fun s i j a h => by
  rw [Seq.update]
  split
  · by_cases h0 : 0 ≤ i
    · simp [Seq.index, h0, List.getElem?_set_ne (show j.toNat ≠ i.toNat by omega)]
    · simp [Seq.index, h0]
  · rfl

theorem seq_ext_equal : lemma_seq_ext_equal := fun s t => by
  refine ⟨fun h => h ▸ ⟨rfl, fun _ _ => rfl⟩, fun ⟨hl, h⟩ => List.ext_getElem hl fun i hs ht => ?_⟩
  have := h i (by simp only [Seq.len]; omega)
  rwa [index_lt s (i := i) (by omega) hs, index_lt t (i := i) (by omega) ht] at this

end

/-! ## Known answers -/

open Lean Elab Tactic Meta in
/-- `decide +kernel` for a goal with a variable: the kernel evaluates `decide` of it to `true`. -/
elab "kernel_decide" : tactic => do
  let goal ← getMainGoal
  let p ← instantiateMVars (← goal.getType)
  goal.assign (mkApp3 (mkConst ``of_decide_eq_true) p (← mkDecide p).appArg!
    (← mkEqRefl (mkConst ``true)))

theorem find_spec {l : List u8} (hl : ∀ c, c ∈ l) (p : u8 → Bool) (c : u8) (h : p c = true) :
    p ((l.find? p).getD 0) = true := by
  cases hf : l.find? p with
  | none => exact absurd h (by simpa using List.find?_eq_none.mp hf c (hl c))
  | some d => exact List.find?_some hf

def bytes_up : List u8 := (List.range 256).map (BitVec.ofNat 8)

theorem mem_bytes_up (c : u8) : c ∈ bytes_up :=
  List.mem_map.mpr ⟨c.toNat, List.mem_range.mpr c.isLt, by simp⟩

/-- `U` with the least byte chosen. -/
@[reducible] def least (U : Unspecified) : Unspecified :=
  { U with choose p := (bytes_up.find? p).getD 0, choose_spec := find_spec mem_bytes_up }

/-- `U` with the greatest byte chosen. -/
@[reducible] def greatest (U : Unspecified) : Unspecified :=
  { U with
    choose p := (bytes_up.reverse.find? p).getD 0
    choose_spec := find_spec fun c => List.mem_reverse.mpr (mem_bytes_up c) }

/-- An instance for each number `k`. -/
@[reducible] def constant (k : Nat) : Unspecified where
  index _ _ := default
  subrange s _ _ := List.take k s
  div_zero _ := k
  mod_zero _ := k
  asNat _ := k
  asU w _ := BitVec.ofNat w k
  choose p := (bytes_up.find? p).getD 0
  choose_spec := find_spec mem_bytes_up

/-- Outside their ranges the definitions give what the instance gives. -/
theorem undefined_cases_give_constant : ∀ k ∈ [0, 1, 7], let _ := constant k
    div 5 0 = k ∧ mod 5 0 = k ∧ asNat (-1) = k ∧ asU 8 256 = BitVec.ofNat 8 k ∧
      (Seq.subrange (List.range 9) 3 10).length = k := by
  decide +kernel

/-- The bytes of a number as FIPS 197 prints them, the first on the left. -/
def printed (n x : Nat) : List u8 :=
  (List.range n).map fun i => BitVec.ofNat 8 (x >>> (8 * (n - 1 - i)))

def schedule (w : List Nat) : List u8 := w.flatMap (printed 4)

/-- The key schedule of appendix A.1 of FIPS 197. -/
def a1 : List u8 := schedule (Fips197.Examples.a1_words.map BitVec.toNat)

/-- The key schedule of the key `00 01 … 0f`. -/
def c1 : List u8 := schedule
  [0x00010203, 0x04050607, 0x08090a0b, 0x0c0d0e0f, 0xd6aa74fd, 0xd2af72fa, 0xdaa678f1, 0xd6ab76fe,
   0xb692cf0b, 0x643dbdf1, 0xbe9bc500, 0x6830b3fe, 0xb6ff744e, 0xd2c2c9bf, 0x6c590cbf, 0x0469bf41,
   0x47f7f7bc, 0x95353e03, 0xf96c32bc, 0xfd058dfd, 0x3caaa3e8, 0xa99f9deb, 0x50f3af57, 0xadf622aa,
   0x5e390f7d, 0xf7a69296, 0xa7553dc1, 0x0aa31f6b, 0x14f9701a, 0xe35fe28c, 0x440adf4d, 0x4ea9c026,
   0x47438735, 0xa41c65b9, 0xe016baf4, 0xaebf7ad2, 0x549932d1, 0xf0855768, 0x1093ed9c, 0xbe2c974e,
   0x13111d7f, 0xe3944a17, 0xf307a78b, 0x4d2b30c5]

/-- Appendix B of FIPS 197. -/
theorem cipher_b (U : Unspecified) :
    @cipher (least U) (printed 16 0x3243f6a8885a308d313198a2e0370734) 10 a1 =
      printed 16 0x3925841d02dc09fbdc118597196a0b32 := by
  kernel_decide

/-- NIST's vector for AES-128 (appendix C.1 of the first edition of FIPS 197). -/
theorem cipher_c1 (U : Unspecified) :
    @cipher (greatest U) (printed 16 0x00112233445566778899aabbccddeeff) 10 c1 =
      printed 16 0x69c4e0d86a7b0430d8cdb78070b4c55a := by
  kernel_decide

/-- An entry of `FrodoAesTests.AES_ENTRY_KAT`. -/
theorem aes_entry_kat (U : Unspecified) :
    @aes_entry (least U) a1 258 1343 = 0x7b41 := by
  kernel_decide

section
variable [Unspecified]
open FrodoTests

theorem keccak_p_kat :
    (keccak_p zero_lanes).drop 22 =
      [0x16f53526e70465c2, 0x75f644e97f30a13b, 0xeaf1ff7b5ceca249] := by
  kernel_decide

theorem shake128_empty : shake128 [] 16 = printed 16 0x7f9c2ba4e88f827d616045507605853e := by
  kernel_decide

/-- Two blocks in, from the `hashlib` of Python. -/
theorem shake128_two_in :
    shake128 (counting 200) 16 = printed 16 0x0c4234ca1e31801ae606f8b8d8e0665c := by
  kernel_decide

/-- `FrodoTests.SHAKE128_SECOND_BLOCK_KAT`. -/
theorem shake128_two_out :
    (shake128 (counting 3) 176).drop 160 = printed 16 0x42e10855260cb02c51c31c6bb54f507b := by
  kernel_decide

/-- Two bytes of `FrodoTests.SQUEEZED_KAT`, at the end of a block. -/
theorem squeezed_kat :
    (squeezed (xor_block zero_lanes (pad (counting 5) 136 0x1f)) 136 137).drop 135 =
      [0x1c, 0x56] := by
  kernel_decide

theorem sample_word_kat :
    [0, 1, 11277, 11278, 11279, 31831, 31833, 65532, 65533, 65534, 65535].map
      (sample_word table_976) = [0, 0, 0, 1, -1, -1, -2, 9, -9, 10, -10] := by
  kernel_decide

end

/-! ## Each `requires` can be met -/

section
variable [Unspecified]
set_option linter.unusedSectionVars false

/-- `n` bytes. -/
abbrev fill (n : Nat) : List u8 := List.replicate n 1

/-- `n` words. -/
abbrev fill64 (n : Nat) : List u64 := List.replicate n 1

/-- A clause on lengths and counts. -/
local macro "sizes" : tactic =>
  `(tactic| (simp only [Seq.len, List.length_replicate] <;> decide +kernel))

theorem sample_requires_met : sample.requires (fill 65536) FrodoTests.table_976 ∧ FrodoTests.table_976.length = 24 :=
  ⟨⟨by sizes, by sizes, forall_range (n := 12).mpr (by kernel_decide)⟩, rfl⟩

theorem aes_as_requires_met (form : AesForm) : aes_as.requires form (fill 15616) (fill 15616) (fill 176) (fill 15776)
    (fill 46592) 976 116 136 := by
  unfold aes_as.requires; sizes

theorem aes_sa_requires_met (form : AesForm) : aes_sa.requires form (fill 21504) (fill 21504) (fill 176) (fill 26712)
    (fill 52480) 1344 159 168 := by
  unfold aes_sa.requires; sizes

theorem sponge2_requires_met : sponge2.requires (fill64 50) (fill 139264) (fill 172032) 1024 136 168 := by
  unfold sponge2.requires; sizes

theorem shake_rows_requires_met (form : ShakeRows) :
    shake_rows.requires form (fill (shake_lanes form * 2048)) (fill 16) 968 12 2048 := by
  unfold shake_rows.requires; cases form <;> sizes

theorem rows_as_requires_met (form : RowsForm) :
    rows_as.requires form (fill 128) (fill 15616) (fill 16384) 976 2048 8 := by
  unfold rows_as.requires; sizes

theorem rows_sa_requires_met (form : RowsForm) : rows_sa.requires form (fill 15616) (fill 15616) 968
    (fill (rows_per_call form * 2048)) 976 2048 := by
  unfold rows_sa.requires; cases form <;> sizes

theorem squeeze_rows_requires_met (form : Squeeze) : squeeze_rows.requires form (fill (squeeze_lanes form * 2048)) 2048
    (fill64 (25 * squeeze_lanes form)) 12 := by
  unfold squeeze_rows.requires; cases form <;> sizes

theorem kernel_permute_requires_met : kernel_permute.requires (fill64 25) := by
  unfold kernel_permute.requires; sizes

theorem permute_pair_requires_met : kernel_permute_pair.requires (fill64 50) := trivial

omit [Unspecified] in
theorem nth_map {n i : Nat} (f : Nat → u8) (h : i < n) : nth i ((List.range n).map f) = f i := by
  simp [nth, h]

/-- The matrix of ones. -/
def ones (n : Nat) : List u8 := (List.range (16 * n)).map fun i => if i % 2 = 0 then 1 else 0

omit [Unspecified] in
theorem length_ones (n : Nat) : (ones n).length = 16 * n := by simp [ones]

omit [Unspecified] in
theorem word_ones {n i : Nat} (h : i < 8 * n) : Frodo.word (ones n) i = 1 := by
  rw [Frodo.word, ones, nth_map _ (by omega), nth_map _ (by omega), ite_eq_left (by omega),
    ite_eq_right (by omega)]
  rfl

theorem small_ones (n : Nat) : all_small (ones n) :=
  (all_small_iff _).mpr fun i hi => by
    rw [length_ones] at hi
    rw [word_ones (by omega)]
    exact .inl (by decide)

omit [Unspecified] in
theorem sum_ones {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i = 1) : Frodo.sum n f = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Frodo.sum, ih fun i hi => h i (by omega), h n (by omega)]; rfl

/-- Byte `t` of the table of the matrix of ones at `n = 976`. 128 times 976 is `0xe800` modulo
`2 ^ 16`. -/
def table_byte (layout : Layout) (rk : List u8) (by_column : Bool) (t : Nat) : u8 :=
  match layout with
  | .Mla =>
    if t % 32 < 16 then nth (t % 32) (Frodo.index_term rk by_column (t / 32))
    else if t % 2 = 0 then 1 else 0
  | .Dot =>
    if 31232 ≤ t then (if t % 2 = 0 then 0 else 0xe8)
    else if t % 128 < 64 then
      nth (t % 16) (Frodo.index_term rk by_column (4 * (t / 128) + t % 128 / 16))
    else 1

def table (layout : Layout) (rk : List u8) (by_column : Bool) : List u8 :=
  (List.range 31488).map (table_byte layout rk by_column)

omit [Unspecified] in
theorem length_table (layout rk by_column) : (table layout rk by_column).length = 31488 := by
  rw [table, List.length_map, List.length_range]

theorem table_operand (layout rk by_column) :
    holds_operand layout (table layout rk by_column) (ones 976) 976 := by
  rw [holds_operand_iff layout rfl (length_table ..) (length_ones _)]
  cases layout
  · intro k i hk hi
    rw [word_ones (by omega), Frodo.word, table, nth_map _ (by omega), nth_map _ (by omega)]
    simp only [table_byte]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  · refine ⟨fun k i hk hi => ?_, fun k hk => ?_⟩
    · rw [word_ones (by omega), table, nth_map _ (by omega)]
      simp only [table_byte]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl
    · rw [sum_ones fun i hi => word_ones (by omega), Frodo.word, table, nth_map _ (by omega),
        nth_map _ (by omega)]
      simp only [table_byte]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
      rfl

theorem table_terms (layout) {rk : List u8} (hk : rk.length = 176) (by_column) :
    holds_terms layout (table layout rk by_column) rk by_column 976 := by
  rw [holds_terms_iff layout by_column rfl (by decide) (length_table ..) hk]
  intro i hi
  have hlen : (Frodo.index_term rk by_column i).length = 16 := by simp [Frodo.index_term]
  have hat : Frodo.term_at layout.spec i + 16 ≤ 31232 := by
    cases layout <;> simp only [Layout.spec, Frodo.term_at] <;> omega
  have hsub := Frodo.length_subrange (l := table layout rk by_column)
    (i := Frodo.term_at layout.spec i) (k := 16) (by rw [length_table]; omega)
  refine Frodo.ext_nth (hsub.trans hlen.symm) fun t ht => ?_
  rw [hsub] at ht
  rw [Frodo.nth_subrange _ ht, table, nth_map _ (by omega)]
  cases layout <;> simp only [Layout.spec, Frodo.term_at] at hat ⊢ <;> simp only [table_byte]
  · rw [ite_eq_left (by omega)]; congr 2 <;> omega
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 2 <;> omega

/-- A clause on lengths and counts, with the table and the matrix above. -/
local macro "sizes'" : tactic =>
  `(tactic| (simp only [Seq.len, List.length_replicate, length_table, length_ones]; decide +kernel))

theorem prepare_requires_met (layout : Layout) (by_column : Bool) :
    prepare.requires layout (fill 31488) (ones 976) (fill 176) 976 by_column :=
  ⟨by decide, by sizes', by sizes', small_ones _⟩

theorem sa_tile_requires_met (layout : Layout) : sa_tile.requires layout (fill 128) (table layout (fill 176) false)
    (fill 176) 976 968 (fill64 50) (ones 976) :=
  ⟨by decide, by sizes', by sizes', small_ones _, table_operand .., table_terms _ rfl _, by sizes'⟩

theorem as_tile_requires_met (layout : Layout) : as_tile.requires layout (fill (16 * tile_rows layout))
    (table layout (fill 176) true) (fill 176) 976 968 (fill64 (25 * (tile_rows layout / 4)))
    (ones 976) :=
  ⟨by decide, by sizes', by sizes', small_ones _, table_operand .., table_terms _ rfl _,
    by cases layout <;> sizes'⟩

theorem table_rows_as_requires_met (layout : Layout) : table_rows_as.requires layout (fill 64) (fill 8192) 2048
    (table layout [] true) 976 (ones 976) :=
  ⟨by decide, by sizes', by sizes', small_ones _, table_operand .., by sizes'⟩

theorem table_rows_sa_requires_met (layout : Layout) : table_rows_sa.requires layout (fill 15616) (fill 49152) 2048
    (table layout [] false) 952 976 24 (ones 976) :=
  ⟨by decide, by sizes', by sizes', small_ones _, table_operand .., by sizes'⟩

end

section
variable [Unspecified]

/-! ## An `ensures` refuses a wrong output -/

open FrodoTests in
theorem sample_ensures_refuses_wrong : sample.ensures (bytes_of [11279, 65534]) table_976 (bytes_of [65535, 10]) ∧
    ¬ sample.ensures (bytes_of [11279, 65534]) table_976 (bytes_of [65535, 9]) :=
  ⟨⟨rfl, rfl, forall_range (n := 2).mpr (by kernel_decide)⟩,
    fun h => absurd (h.2.2 1 (by decide)) (by kernel_decide)⟩

theorem permute_ensures_refuses_zero : ¬ kernel_permute.ensures zero_lanes zero_lanes := fun h =>
  absurd ((congrArg (List.drop 22) h).trans keccak_p_kat) (by kernel_decide)

/-- The product of two rows of three words with eight, by plain loops. -/
def small_product : List Nat :=
  [13332, 36408, 59484, 17024, 40100, 63176, 20716, 43792,
   44100, 9976, 41388, 7264, 38676, 4552, 35964, 1840]

open FrodoTests in
theorem rows_as_ensures_refuses_wrong (form : RowsForm) :
    rows_as.ensures form (fill 32) (counting 48) (counting 16) 3 8 2 (bytes_of small_product) ∧
    ¬ rows_as.ensures form (fill 32) (counting 48) (counting 16) 3 8 2
      (bytes_of (small_product.set 15 1841)) :=
  ⟨⟨rfl, forall_range₂ (m := 2) (n := 8).mpr fun r k hr hk => by
      revert k; revert r; kernel_decide⟩,
    fun h => absurd (h.2 1 7 (by decide)) (by kernel_decide)⟩

open FrodoTests in
/-- Entry `[3,9]` of a sum in tiles is word 89, and has one value. -/
theorem tiled_sum_entry_determined (layout out)
    (h : table_rows_sa.ensures layout (counting 256) (counting 128) 32 [] 4 16 4
    (counting 256) out) : word out 89 = 1866 :=
  (h.2 3 9 (by decide)).trans (by kernel_decide)

end

end FrodoAsm.Witness.Verus

import FaestRefine.Proof.Env
/-! The models of `BitMatrix` as steps. -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable {M N : BitMatrix} {a b c d : Nat} {f g : Nat → Nat → Bool}

theorem Is.ofFn (a b : Nat) (f : Nat → Nat → Bool) : Is (.ofFn a b f) a b f :=
  ⟨rfl, rfl, fun r hr l hl => by simp [BitMatrix.entry, BitMatrix.ofFn, hr, hl]⟩
theorem Is.congr (h : Is M a b f) (e : ∀ r < a, ∀ l < b, f r l = g r l) : Is M a b g :=
  ⟨h.rows, h.lanes, fun r hr l hl => (h.entry r hr l hl).trans (e r hr l hl)⟩
/-- Padding is zero. -/
theorem getD_bits_bytes (n : Nat) (x : Bits) (l : Nat) :
    (bits (bytes n x)).getD l false = (decide (l < 8 * n) && x.getD l false) := by
  rw [getD_bits]
  by_cases h : l < 8 * n
  · have h8 : l / 8 < n := by omega
    have := getLsbD_ofBits 8 (x.drop (8 * (l / 8))) (l % 8)
    simp [Nat.mod_lt, Nat.div_add_mod, -getLsbD_ofBits, -BitVec.getLsbD_eq_getElem] at this
    simp [bytes, h, h8, ← this, -getLsbD_ofBits, -BitVec.getLsbD_eq_getElem]
    rfl
  · have h8 : ¬ l / 8 < n := by omega
    simp [bytes, h, h8]
theorem Is.getD_row (h : Is M a b f) {row : Nat} (hr : row < a) (l : Nat) :
    (bits (M.rowBytes row)).getD l false = (decide (l < b) && f row l) := by
  rw [BitMatrix.rowBytes, getD_bits_bytes, h.lanes]
  by_cases hl : l < b
  · simp [tab, hl, h.entry row hr l hl]; omega
  · simp [tab, hl]

theorem matrix_from_bytes_spec (rows lanes : Usize) (s : Slice U8) (h : s.length = rows.val * ((lanes.val + 7) / 8)) :
    BitMatrix.from_bytes rows lanes s ⦃ M => Is M rows.val lanes.val fun r l =>
      (bits s.val).getD (8 * ((lanes.val + 7) / 8) * r + l) false ⦄ := by
  simp only [BitMatrix.from_bytes, if_pos h, spec_ok]
  exact (Is.ofFn ..).congr fun _ _ _ _ => by simp
theorem matrix_to_bytes_spec {n m : Nat} {v : Vector (BitVec n) m} (h : Rows M v) (hn : n % 8 = 0) (hs : m * n < 2 ^ 32) :
    M.to_bytes ⦃ r => bits r.val = bitsL v.toList ⦄ := by
  have row : ∀ r < m, bits (M.rowBytes r) = toBits (v.getD r 0) := fun r hr => by
    rw [← toBits_ofBits (n := n) (l := bits _) (by simp [BitMatrix.rowBytes, length_bytes, h.lanes]; omega)]
    exact congrArg _ (bv_ext fun l hl => by rw [getLsbD_ofBits, h.getD_row hr]; simp [hl])
  have e : bits ((List.range M.rows).flatMap M.rowBytes) = bitsL v.toList := by
    have : v.toList = (List.range m).map (v.getD · 0) := List.ext_getElem (by simp) fun i h _ => by
      simp at h; simp [Vector.getD, h]
    rw [this, h.rows, bits, bitsL, List.flatMap_assoc, List.flatMap_map]
    exact List.flatMap_congr fun r hr => row r (List.mem_range.1 hr)
  have := congrArg List.length e
  rw [length_bits, bitsL_length, Vector.length_toList] at this
  simp only [BitMatrix.to_bytes]
  rw [dif_pos (by scalar_tac), spec_ok, alloc.vec.Vec.from_val, e]
theorem row_bytes_spec (h : Is M a b f) (row : Usize) (hr : row.val < a) (hb : b < 2 ^ 32) :
    M.row_bytes row ⦃ s => s.length = (b + 7) / 8 ∧ ∀ l, (bits s.val).getD l false = (decide (l < b) && f row.val l) ⦄ := by
  have e : (M.rowBytes row.val).length = (b + 7) / 8 := by rw [BitMatrix.rowBytes, length_bytes, h.lanes]
  rw [BitMatrix.row_bytes, dif_pos ⟨.inl (h.rows ▸ hr), by scalar_tac⟩, spec_ok]
  simpa only [Slice.length, Slice.from_val] using ⟨e, h.getD_row hr⟩
theorem from_elements_spec (s : Slice K) :
    BitMatrix.from_elements s ⦃ M => Is M s.length 128 fun r => (s.val.getD r 0).val.getLsbD ⦄ := by
  rw [BitMatrix.from_elements, spec_ok]; exact Is.ofFn ..
theorem to_elements_spec (h : Is M a 128 f) (ha : a < 2 ^ 32) :
    M.to_elements ⦃ r => r.val = tab a fun row => ⟨bvOfFn 128 (f row)⟩ ⦄ := by
  simp only [BitMatrix.to_elements]
  rw [dif_pos ⟨h.lanes, by simp [tab, h.rows]; scalar_tac⟩, spec_ok, alloc.vec.Vec.from_val, h.rows]
  exact List.map_congr_left fun r hr => congrArg _ (bvOfFn_congr (h.entry r (List.mem_range.1 hr)))
theorem get_spec (h : Is M a b f) (row lane : Usize) (hr : row.val < a) (hl : lane.val < b) :
    M.get row lane ⦃ r => r = f row.val lane.val ⦄ := by
  simp [BitMatrix.get, h.rows, h.lanes, hr, hl, h.entry]
theorem slice_lanes_spec (h : Is M a b f) (x y : Usize) (hy : y.val ≤ b) :
    M.slice_lanes ⟨x, y⟩ ⦃ r => Is r a (y.val - x.val) fun row l => f row (x.val + l) ⦄ := by
  simp only [BitMatrix.slice_lanes, h.rows, h.lanes, if_pos hy, spec_ok]
  exact (Is.ofFn ..).congr fun r hr l hl => h.entry r hr _ (by omega)
theorem xor_row_spec (h : Is M a b f) (h' : Is N c d g) (row src : Usize) (hd : d ≤ b) (hr : row.val < a) (hs : src.val < c) :
    M.xor_row row N src ⦃ r => Is r a b fun r l => f r l ^^ (r = row.val && l < d && g src.val l) ⦄ := by
  simp only [BitMatrix.xor_row, BitMatrix.Has, h.rows, h.lanes, h'.rows, h'.lanes, hd, hr, hs, true_or, and_self, if_true, spec_ok]
  refine (Is.ofFn ..).congr fun r hr l hl => ?_
  by_cases c : l < d <;> simp [h.entry r hr l hl, c, h'.entry _ hs]
theorem mix_rows_spec (h : Is M a b f) (h' : Is N c a g) :
    M.mix_rows N ⦃ r => Is r c b fun row l => parity a fun j => g row j && f j l ⦄ := by
  simp only [BitMatrix.mix_rows, h.rows, h.lanes, h'.rows, h'.lanes, if_true, spec_ok]
  exact (Is.ofFn ..).congr fun r hr l hl => parity_congr fun j hj => by rw [h.entry j hj l hl, h'.entry r hr j hj]
theorem transpose_spec (h : Is M a b f) : M.transpose ⦃ r => Is r b a fun row l => f l row ⦄ := by
  simp only [BitMatrix.transpose, h.rows, h.lanes, spec_ok]
  exact (Is.ofFn ..).congr fun r hr l hl => h.entry l hl r hr
theorem matrix_xor_spec (h : Is M a b f) (h' : Is N a b g) :
    BitMatrix.Insts.CoreOpsBitBitXorShared0BitMatrixBitMatrix.bitxor M N ⦃ r => Is r a b fun row l => f row l ^^ g row l ⦄ := by
  simp only [BitMatrix.Insts.CoreOpsBitBitXorShared0BitMatrixBitMatrix.bitxor, h.rows, h.lanes, h'.rows, h'.lanes,
    and_self, if_true, spec_ok]
  exact (Is.ofFn ..).congr fun r hr l hl => by rw [h.entry r hr l hl, h'.entry r hr l hl]

end FaestRefine

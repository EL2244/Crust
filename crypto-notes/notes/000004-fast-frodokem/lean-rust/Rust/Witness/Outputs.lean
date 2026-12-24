import Rust.Proof.Math.Defs

/-! For each contract, outputs that meet its `ensures`. -/

namespace FrodoAsm.Verus.Kem.Witness

variable [Unspecified]

theorem sum_congr {n : Nat} {f g : Int → Int} (h : ∀ k : Int, 0 ≤ k → k < n → f k = g k) :
    sum n f = sum n g := by
  induction n with
  | zero => rw [sum_zero, sum_zero]
  | succ n ih => rw [sum_succ, sum_succ, ih fun k a b => h k a (by omega), h n (by omega) (by omega)]

/-- The bytes of `len` words. -/
def ofWords (len : Nat) (f : Int → Int) : Seq u8 :=
  Seq.new (2 * len) fun t => asU 8 (if t % 2 = 0 then f (t / 2) % 65536 % 256 else f (t / 2) % 65536 / 256)

theorem len_ofWords (len : Nat) (f : Int → Int) : Seq.len (ofWords len f) = 2 * len := Seq.len_new ..

theorem word_ofWords {len : Nat} (f : Int → Int) {i : Int} (h0 : 0 ≤ i) (h : i < len) :
    word (ofWords len f) i = f i % 65536 := by
  have a : 2 * i / 2 = i := by omega
  have b : (2 * i + 1) / 2 = i := by omega
  rw [word, ofWords, Seq.index_new _ _ (by omega) (by omega), Seq.index_new _ _ (by omega) (by omega),
    if_pos (by omega), if_neg (by omega), a, b, asU8_toNat _ (by omega) (by omega),
    asU8_toNat _ (by omega) (by omega)]
  omega

theorem word_range (m : Seq u8) (i : Int) : 0 ≤ word m i ∧ word m i < 65536 := by
  have := (Seq.index m (2 * i)).isLt
  have := (Seq.index m (2 * i + 1)).isLt
  unfold word; omega

/-! ## Products -/

theorem exists_as (n : Nat) (a : Int → Int → Int) (first : Int) (count : Nat) (st : Seq u8) :
    ∃ out, Seq.len out = 16 * count ∧ is_as n a first count st out := by
  refine ⟨ofWords (8 * count) fun e => dot n (fun j => a (first + e / 8) j) fun j => word st (e % 8 * n + j),
    by rw [len_ofWords]; omega, fun r k h => ?_⟩
  rw [word_ofWords _ (by omega) (by omega), show (8 * r + k) / 8 = r by omega, show (8 * r + k) % 8 = k by omega]

/-- The row and the column of a place. -/
theorem unplace (tiled : Bool) {n : Nat} (hn : valid_n n) : ∃ row col : Int → Int, ∀ k j : Int,
    0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < n → 0 ≤ place tiled n k j ∧ place tiled n k j < (8 * n : Nat) ∧
      row (place tiled n k j) = k ∧ col (place tiled n k j) = j := by
  cases tiled
  · refine ⟨(· / n), (· % n), fun k j h => ?_⟩
    rcases hn with rfl | rfl | rfl <;> simp only [place, Bool.false_eq_true, if_false] <;> omega
  · refine ⟨(· / 8 % 8), fun e => 8 * (e / 64) + e % 8, fun k j h => ?_⟩
    rcases hn with rfl | rfl | rfl <;> simp only [place, if_true] <;> omega

theorem exists_placed (tiled : Bool) {n : Nat} (hn : valid_n n) (f : Int → Int → Int) :
    ∃ out, Seq.len out = 16 * n ∧ ∀ k j : Int, 0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < n →
      word out (place tiled n k j) = f k j % 65536 := by
  obtain ⟨row, col, h⟩ := unplace tiled hn
  refine ⟨ofWords (8 * n) fun e => f (row e) (col e), by rw [len_ofWords]; omega, fun k j hk => ?_⟩
  obtain ⟨a, b, c, d⟩ := h k j hk
  rw [word_ofWords _ a b, c, d]

theorem exists_tile (n : Nat) (a : Int → Int → Int) (first : Int) (s : Seq u8) :
    ∃ out, Seq.len out = 128 ∧ is_sa_tile n a first s out := by
  refine ⟨ofWords 64 fun e => dot n (fun i => word s (e / 8 * n + i)) fun i => a i (first + e % 8),
    len_ofWords .., fun k t h => ?_⟩
  rw [word_ofWords _ (by omega) (by omega), show (8 * k + t) / 8 = k by omega, show (8 * k + t) % 8 = t by omega]

/-- A table fixes the matrix that it holds. -/
theorem operand_unique {layout : Layout} {table s s' : Seq u8} {n : Nat} (hn : valid_n n)
    (l : (Seq.len s : Int) = 16 * n) (l' : (Seq.len s' : Int) = 16 * n) (m : all_small s) (m' : all_small s')
    (h : holds_operand layout table s n) (h' : holds_operand layout table s' n) {k i : Int}
    (hk : 0 ≤ k ∧ k < 8 ∧ 0 ≤ i ∧ i < n) : word s (k * n + i) = word s' (k * n + i) := by
  cases layout
  · exact (h k i hk).symm.trans (h' k i hk)
  · have a := (h.1 k i hk).symm.trans (h'.1 k i hk)
    have b := m (k * n + i) (by rcases hn with rfl | rfl | rfl <;> omega)
    have c := m' (k * n + i) (by rcases hn with rfl | rfl | rfl <;> omega)
    have := word_range s (k * n + i)
    have := word_range s' (k * n + i)
    unfold small at b c
    omega

/-! ## The table of the aarch64 products -/

theorem len_index_term (rk : Seq u8) (c : Bool) (i : Int) : Seq.len (index_term rk c i) = 16 := by
  simp only [index_term, add_round_key, Seq.len_new]

theorem exists_table (layout : Layout) (s rk : Seq u8) {n : Nat} (hn : valid_n n) (c : Bool) :
    ∃ table, Seq.len table = 32 * n + 256 ∧ holds_operand layout table s n ∧ holds_terms layout table rk c n := by
  have h4 : n % 4 = 0 := by rcases hn with rfl | rfl | rfl <;> rfl
  cases layout
  · refine ⟨Seq.new (32 * n + 256) fun t => if t % 32 < 16 then Seq.index (index_term rk c (t / 32)) (t % 32)
      else Seq.index s (2 * ((t % 32 - 16) / 2 * n + t / 32) + t % 2), Seq.len_new .., fun k i h => ?_, fun i h => ?_⟩
    · rw [word, word, Seq.index_new _ _ (by omega) (by omega), Seq.index_new _ _ (by omega) (by omega),
        if_neg (by omega), if_neg (by omega), show (2 * (16 * i + 8 + k) % 32 - 16) / 2 = k by omega,
        show ((2 * (16 * i + 8 + k) + 1) % 32 - 16) / 2 = k by omega, show 2 * (16 * i + 8 + k) / 32 = i by omega,
        show (2 * (16 * i + 8 + k) + 1) / 32 = i by omega, show 2 * (16 * i + 8 + k) % 2 = 0 by omega,
        show (2 * (16 * i + 8 + k) + 1) % 2 = 1 by omega, Int.add_zero]
    · have hl := Seq.len_subrange (Seq.new (32 * n + 256) fun t => if t % 32 < 16 then
        Seq.index (index_term rk c (t / 32)) (t % 32) else
        Seq.index s (2 * ((t % 32 - 16) / 2 * n + t / 32) + t % 2)) (32 * i) (32 * i + 16) (by omega) (by omega)
        (by rw [Seq.len_new]; omega)
      dsimp only
      refine Seq.ext (by rw [len_index_term]; omega) fun t a b => ?_
      rw [Seq.index_subrange _ (by omega) (by omega) (by rw [Seq.len_new]; omega) a (by omega),
        Seq.index_new _ _ (by omega) (by omega), if_pos (by omega), show (t + 32 * i) / 32 = i by omega,
        show (t + 32 * i) % 32 = t by omega]
  · let sums := ofWords 8 fun k => 128 * sum n fun i => word s (k * n + i)
    let f : Int → u8 := fun t => if 32 * n ≤ t then Seq.index sums (t - (32 * n + 240)) else
      if t % 128 < 64 then Seq.index (index_term rk c (4 * (t / 128) + t % 128 / 16)) (t % 16)
      else Seq.index s (2 * ((t % 128 - 64) / 4 * n + (4 * (t / 128) + t % 4)))
    refine ⟨Seq.new (32 * n + 256) f, Seq.len_new .., ⟨fun k i h => ?_, fun k h => ?_⟩, fun i h => ?_⟩
    · rw [Seq.index_new _ _ (by omega) (by omega)]
      simp only [f]
      rw [if_neg (by omega), if_neg (by omega), show ((128 * (i / 4) + 64 + 4 * k + i % 4) % 128 - 64) / 4 = k by omega,
        show 4 * ((128 * (i / 4) + 64 + 4 * k + i % 4) / 128) + (128 * (i / 4) + 64 + 4 * k + i % 4) % 4 = i by omega,
        word]
      have := (Seq.index s (2 * (k * n + i))).isLt
      omega
    · rw [← word_ofWords (len := 8) (fun k => 128 * sum n fun i => word s (k * n + i)) h.1 h.2, word, word,
        Seq.index_new _ _ (by omega) (by omega), Seq.index_new _ _ (by omega) (by omega)]
      simp only [f]
      rw [if_pos (by omega), if_pos (by omega)]
      rw [show 2 * ((16 * n + 120 : Nat) + k) - (32 * n + 240) = 2 * k by omega,
        show 2 * ((16 * n + 120 : Nat) + k) + 1 - (32 * n + 240) = 2 * k + 1 by omega]
    · have hl := Seq.len_subrange (Seq.new (32 * n + 256) f) (128 * (i / 4) + 16 * (i % 4))
        (128 * (i / 4) + 16 * (i % 4) + 16) (by omega) (by omega) (by rw [Seq.len_new]; omega)
      dsimp only
      refine Seq.ext (by rw [len_index_term]; omega) fun t a b => ?_
      rw [Seq.index_subrange _ (by omega) (by omega) (by rw [Seq.len_new]; omega) a (by omega),
        Seq.index_new _ _ (by omega) (by omega)]
      simp only [f]
      rw [if_neg (by omega), if_pos (by omega)]
      congr 2 <;> omega

/-! ## Keccak -/

theorem len_keccak_p (s : Seq u64) : Seq.len (keccak_p s) = 25 := Seq.len_new ..

theorem len_iter_p {s : Seq u64} (h : Seq.len s = 25) (k : Nat) : Seq.len (iter_p s k) = 25 := by
  rw [iter_p]; split
  · exact h
  · exact len_keccak_p _

theorem len_absorb_blocks (s : Seq u64) (p : Seq u8) (r : Nat) (h : Seq.len s = 25) :
    Seq.len (absorb_blocks s p r) = 25 := by
  fun_induction absorb_blocks s p r with
  | case1 => exact h
  | case2 _ _ _ ih => exact ih (len_keccak_p _)

theorem len_squeeze (s : Seq u64) (r outlen : Nat) : Seq.len (squeeze s r outlen) = outlen := by
  fun_induction squeeze s r outlen with
  | case1 => exact Seq.len_new ..
  | case2 s outlen h ih =>
    have := asNat_cast ((outlen : Int) - r) (by omega)
    rw [Seq.len_add, ih, state_bytes, Seq.len_new]; omega

theorem len_group {a : Seq u64} {k : Int} (h0 : 0 ≤ k) (h : 25 * k + 25 ≤ Seq.len a) :
    Seq.len (group a k) = 25 := by
  have := Seq.len_subrange a (25 * k) (25 * k + 25) (by omega) (by omega) h
  have e : group a k = Seq.subrange a (25 * k) (25 * k + 25) := rfl
  rw [e]; omega

/-- Rows of `len` entries, one every `stride`. -/
theorem exists_rows {α : Type} [Inhabited α] (count stride len : Nat) (hl : len ≤ stride) (f : Int → Seq α)
    (hf : ∀ r, Seq.len (f r) = len) : ∃ out : Seq α, Seq.len out = count * stride ∧
      ∀ r : Int, 0 ≤ r ∧ r < count → Seq.subrange out (r * stride) (r * stride + len) = f r := by
  refine ⟨Seq.new (count * stride) fun t => Seq.index (f (t / stride)) (t % stride), Seq.len_new .., fun r h => ?_⟩
  have a : 0 ≤ r * stride := Int.mul_nonneg h.1 (by omega)
  have b : r * stride + stride ≤ (count * stride : Nat) := by push_cast; nlinarith [h.2]
  have hs := Seq.len_subrange (Seq.new (count * stride) fun t => Seq.index (f (t / stride)) (t % stride))
    (r * stride) (r * stride + len) a (by omega) (by rw [Seq.len_new]; omega)
  refine Seq.ext (by rw [hf]; omega) fun t c d => ?_
  rw [Seq.index_subrange _ a (by omega) (by rw [Seq.len_new]; omega) c (by omega),
    Seq.index_new _ _ (by omega) (by omega), Int.add_mul_ediv_right _ _ (by omega), Int.add_mul_emod_self_right,
    Int.ediv_eq_zero_of_lt c (by omega), Int.emod_eq_of_lt c (by omega), Int.zero_add]

theorem exists_groups (count : Nat) (f : Int → Seq u64) (hf : ∀ r, Seq.len (f r) = 25) :
    ∃ out, Seq.len out = 25 * count ∧ ∀ u : Int, 0 ≤ u ∧ u < count → group out u = f u := by
  obtain ⟨out, a, b⟩ := exists_rows count 25 25 le_rfl f hf
  refine ⟨out, by omega, fun u h => ?_⟩
  have e : group out u = Seq.subrange out (25 * u) (25 * u + 25) := rfl
  rw [e, Int.mul_comm]; exact b u h

theorem exists_permuted (a : Seq u64) (h : Seq.len a % 25 = 0) : ∃ b, Seq.len b = Seq.len a ∧ permuted a b := by
  obtain ⟨b, l, g⟩ := exists_groups (Seq.len a / 25) (fun u => keccak_p (group a u)) fun _ => len_keccak_p _
  exact ⟨b, by omega, by omega, g⟩

end FrodoAsm.Verus.Kem.Witness

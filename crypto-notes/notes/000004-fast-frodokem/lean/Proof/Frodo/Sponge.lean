import Proof.Frodo.Words

/-!
# The sponge as a loop over lanes

A routine keeps the state as lanes and moves whole lanes. `absorb_words` is the state after a number
of blocks, by a recursion on the last block, and equals `absorb_blocks` (`absorb_blocks_eq_words`).
`squeezed_of_lanes` gives `squeezed` from the lanes that were stored. A row of the matrix from
SHAKE128 is squeezed from `row_state` (`shake128_row_input`).
-/

namespace FrodoAsm.Frodo

open Keccak

/-! ## Entries of lists -/

theorem nth_map_range {α : Type} [OfNat α 0] (f : Nat → α) {n i : Nat} (hi : i < n) :
    nth i ((List.range n).map f) = f i := by
  simp [nth, hi]

theorem nth_append_left {α : Type} [OfNat α 0] (l m : List α) {i : Nat} (hi : i < l.length) :
    nth i (l ++ m) = nth i l := by
  simp only [nth, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem nth_append_right {α : Type} [OfNat α 0] (l m : List α) {i : Nat} (hi : l.length ≤ i) :
    nth i (l ++ m) = nth (i - l.length) m := by
  simp only [nth, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

theorem nth_drop {α : Type} [OfNat α 0] (l : List α) (k i : Nat) :
    nth i (l.drop k) = nth (k + i) l := by
  simp only [nth, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem nth_take {α : Type} [OfNat α 0] (l : List α) {k i : Nat} (hi : i < k) :
    nth i (l.take k) = nth i l := by
  simp only [nth, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

theorem ext_nth {α : Type} [OfNat α 0] {l m : List α} (hlen : l.length = m.length)
    (h : ∀ i, i < l.length → nth i l = nth i m) : l = m := by
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have hi := h i h1
  simpa only [nth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some] using hi

theorem lanes_congr {f g : Nat → BitVec 64} (h : ∀ l, l < 25 → f l = g l) : lanes f = lanes g :=
  List.map_congr_left fun l hl => h l (List.mem_range.mp hl)

theorem lanes_nth {s : List (BitVec 64)} (hs : s.length = 25) : (lanes fun l => nth l s) = s :=
  ext_nth (by rw [length_lanes, hs]) fun i hi => nth_lanes _ (by rwa [length_lanes] at hi)

theorem length_keccak_f (s : List (BitVec 64)) : (keccak_f s).length = 25 :=
  keccak_f_eq s ▸ length_keccak_round _ _

/-! ## Bits of words of bytes -/

/-- A bit of a byte placed at byte `c` of a lane. -/
theorem getLsbD_byte_at (x : BitVec 8) (c : Nat) {z : Nat} (hz : z < 64) :
    (x.setWidth 64 <<< (8 * c)).getLsbD z = (decide (z / 8 = c) && x.getLsbD (z % 8)) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h : z / 8 = c
  · have h1 : ¬ z < 8 * c := by omega
    have h2 : z - 8 * c = z % 8 := by omega
    have h3 : z % 8 < 64 := by omega
    simp only [h, h1, h2, h3, hz, decide_true, decide_false, Bool.not_false, Bool.true_and]
  · by_cases h1 : z < 8 * c
    · simp only [h, h1, decide_true, decide_false, Bool.not_true, Bool.false_and, Bool.and_false]
    · rw [BitVec.getLsbD_of_ge x (z - 8 * c) (by omega)]
      simp only [h, decide_false, Bool.false_and, Bool.and_false]

/-- A bit of the word of eight bytes of a list. -/
theorem getLsbD_le64_at (b : List (BitVec 8)) (i : Nat) {z : Nat} (hz : z < 64) :
    (le64_at b i).getLsbD z = (nth (i + z / 8) b).getLsbD (z % 8) := by
  have h0 := getLsbD_byte_at (nth i b) 0 hz
  rw [Nat.mul_zero, BitVec.shiftLeft_zero] at h0
  simp only [le64_at, BitVec.getLsbD_or]
  rw [h0, getLsbD_byte_at _ 1 hz, getLsbD_byte_at _ 2 hz, getLsbD_byte_at _ 3 hz,
    getLsbD_byte_at _ 4 hz, getLsbD_byte_at _ 5 hz, getLsbD_byte_at _ 6 hz, getLsbD_byte_at _ 7 hz]
  have hc : z / 8 = 0 ∨ z / 8 = 1 ∨ z / 8 = 2 ∨ z / 8 = 3 ∨ z / 8 = 4 ∨ z / 8 = 5 ∨ z / 8 = 6 ∨
      z / 8 = 7 := by omega
  rcases hc with h | h | h | h | h | h | h | h <;> rw [h] <;> simp

/-- A bit of the word of eight bytes of a list, at any index. -/
theorem getLsbD_le64_at' (b : List (BitVec 8)) (i z : Nat) :
    (le64_at b i).getLsbD z = (decide (z < 64) && (nth (i + z / 8) b).getLsbD (z % 8)) := by
  by_cases hz : z < 64
  · rw [getLsbD_le64_at b i hz, decide_eq_true hz, Bool.true_and]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false hz, Bool.false_and]

/-- A bit of an entry of an array of 16-bit words. -/
theorem getLsbD_w16 (m : List (BitVec 8)) (i : Nat) {z : Nat} (hz : z < 16) :
    (w16 m i).getLsbD z = (nth (2 * i + z / 8) m).getLsbD (z % 8) := by
  rw [w16, BitVec.getLsbD_append]
  by_cases h : z < 8
  · rw [ite_eq_left h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.add_zero]
  · have h1 : z / 8 = 1 := by omega
    have h2 : z % 8 = z - 8 := by omega
    rw [ite_eq_right h, h1, h2]

/-- A byte of the state is a field of a lane. -/
theorem getLsbD_state_byte (s : List (BitVec 64)) (j : Nat) {z : Nat} (hz : z < 8) :
    (state_byte s j).getLsbD z = (nth (j / 8) s).getLsbD (8 * (j % 8) + z) := by
  have hff : ∀ z, z < 8 → (0xff : BitVec 64).getLsbD z = true := by decide
  rw [state_byte, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    hff z hz, decide_eq_true hz, Bool.true_and, Bool.and_true]

/-! ## Squeezing -/

theorem iter_p_keccak_f (s : List (BitVec 64)) (k : Nat) :
    iter_p (keccak_f s) k = iter_p s (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_p, ih, ← iter_p]

/-- Byte `t` of `squeeze` is a byte of the state after `t / r` permutations. -/
theorem nth_squeeze {r : Nat} (hr : 0 < r) (outlen : Nat) :
    ∀ (s : List (BitVec 64)) (t : Nat), t < outlen →
      nth t (squeeze s r outlen) = state_byte (iter_p s (t / r)) (t % r) := by
  induction outlen using Nat.strongRecOn with
  | ind outlen ih =>
    intro s t ht
    have hlen : (state_bytes s r).length = r := by simp [state_bytes]
    rw [squeeze_eq]
    by_cases htr : t < r
    · -- A byte of the first block.
      rw [Nat.div_eq_of_lt htr, Nat.mod_eq_of_lt htr, iter_p]
      split
      · exact nth_map_range _ ht
      · rw [nth_append_left _ _ (by omega)]
        exact nth_map_range _ htr
    · -- A byte of a later block.
      have hle : r ≤ t := by omega
      rw [ite_eq_right (by omega), nth_append_right _ _ (by omega), hlen,
        ih (outlen - r) (by omega) _ _ (by omega), iter_p_keccak_f, ← Nat.div_eq_sub_div hr hle,
        ← Nat.mod_eq_sub_mod hle]

/-- `squeezed` from the lanes of its blocks: `out` has `nb` blocks of `rw` lanes, and lane `l` of
block `k` is lane `l` of the state after `k + 1` permutations. -/
theorem squeezed_of_lanes {s : List (BitVec 64)} {out : List (BitVec 8)} {rw nb : Nat}
    (hlen : out.length = 8 * rw * nb)
    (h : ∀ k l, k < nb → l < rw → le64_at out (8 * (rw * k + l)) = nth l (iter_p s (k + 1))) :
    out = squeezed s (8 * rw) (8 * rw * nb) := by
  refine ext_nth (by simp [squeezed, hlen]) fun t ht => ?_
  rw [hlen] at ht
  have hr : 0 < 8 * rw := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.zero_mul] at ht
    exact Nat.not_lt_zero t ht
  have hk : t / (8 * rw) < nb := Nat.div_lt_of_lt_mul ht
  have hm : t % (8 * rw) < 8 * rw := Nat.mod_lt t hr
  have hdm : 8 * (rw * (t / (8 * rw))) + t % (8 * rw) = t := by
    rw [← Nat.mul_assoc]
    exact Nat.div_add_mod t (8 * rw)
  rw [squeezed, nth_map_range _ ht]
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [getLsbD_state_byte _ _ hz, ← h _ _ hk (by omega), getLsbD_le64_at _ _ (by omega)]
  congr 1
  · congr 1
    omega
  · omega

/-! ## Absorbing -/

/-- The state with the words `f 0` to `f (rw - 1)` added to its first `rw` lanes. -/
def xor_words (rw : Nat) (s : List (BitVec 64)) (f : Nat → BitVec 64) : List (BitVec 64) :=
  lanes fun l => if l < rw then nth l s ^^^ f l else nth l s

/-- The state after `k` blocks of `rw` words of `f`, each added and then permuted. -/
def absorb_words (rw : Nat) (s : List (BitVec 64)) (f : Nat → BitVec 64) : Nat → List (BitVec 64)
  | 0 => s
  | k + 1 => keccak_f (xor_words rw (absorb_words rw s f k) fun l => f (rw * k + l))

/-- The state depends on the words of the blocks alone. -/
theorem absorb_words_congr {rw : Nat} {s : List (BitVec 64)} {f g : Nat → BitVec 64} {k : Nat}
    (h : ∀ t, t < rw * k → f t = g t) : absorb_words rw s f k = absorb_words rw s g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ] at h
    rw [absorb_words, absorb_words, ih fun t ht => h t (by omega)]
    refine congrArg keccak_f (lanes_congr fun l _ => ?_)
    split
    · exact congrArg _ (h (rw * k + l) (by omega))
    · rfl

/-- The last of `k + 1` steps. -/
theorem absorb_steps_succ (r k : Nat) : ∀ (s : List (BitVec 64)) (p : List (BitVec 8)),
    absorb_steps r (k + 1) s p =
      keccak_f (xor_block (absorb_steps r k s p) ((p.drop (r * k)).take r)) := by
  induction k with
  | zero =>
    intro s p
    rfl
  | succ k ih =>
    intro s p
    rw [absorb_steps, ih, List.drop_drop, ← absorb_steps, Nat.mul_succ, Nat.add_comm r]

/-- The steps of `absorb_blocks` over the words of the input. -/
theorem absorb_steps_eq_words (rw : Nat) (s : List (BitVec 64)) (p : List (BitVec 8)) (k : Nat)
    (hk : 8 * (rw * k) ≤ p.length) :
    absorb_steps (8 * rw) k s p = absorb_words rw s (fun t => le64_at p (8 * t)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ] at hk
    rw [absorb_steps_succ, absorb_words, ih (by omega), Nat.mul_assoc]
    refine congrArg keccak_f (lanes_congr fun l _ => ?_)
    have hlen : ((p.drop (8 * (rw * k))).take (8 * rw)).length = 8 * rw := by
      rw [List.length_take, List.length_drop]
      omega
    rw [hlen]
    by_cases hl : l < rw
    · rw [ite_eq_left hl, ite_eq_left (by omega)]
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro z hz
      rw [getLsbD_le64_at _ _ hz, getLsbD_le64_at _ _ hz, nth_take _ (by omega), nth_drop]
      congr 2
      omega
    · rw [ite_eq_right hl, ite_eq_right (by omega)]

/-- `absorb_blocks` of `nb` whole blocks of `rw` words. -/
theorem absorb_blocks_eq_words {rw nb : Nat} (hrw : 0 < rw) (s : List (BitVec 64))
    {p : List (BitVec 8)} (hp : p.length = 8 * rw * nb) :
    absorb_blocks s p (8 * rw) = absorb_words rw s (fun t => le64_at p (8 * t)) nb := by
  rw [absorb_blocks, hp, Nat.mul_div_cancel_left nb (by omega)]
  exact absorb_steps_eq_words rw s p nb (by rw [hp, Nat.mul_assoc]; exact Nat.le_refl _)

/-! ## A row of the matrix from SHAKE128 -/

/-- The padded input of row `i` as a state, from the two words `s0` and `s1` of the seed. -/
def row_state (s0 s1 : BitVec 64) (i : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 i ||| s0 <<< 16, s0 >>> 48 ||| s1 <<< 16, s1 >>> 48 ||| 0x1f0000, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8000000000000000, 0, 0, 0, 0]

/-- A word of eight bytes of the second of two lists. -/
theorem le64_at_append_right (l m : List (BitVec 8)) {i k : Nat} (h : i = l.length + k) :
    le64_at (l ++ m) i = le64_at m k := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [getLsbD_le64_at _ _ hz, getLsbD_le64_at _ _ hz, nth_append_right _ _ (by omega)]
  congr 2
  omega

/-- The last 144 bytes of the padded input of a row. -/
def row_tail : List (BitVec 8) := List.replicate 143 0 ++ [0x80]

/-- The padding of an input of 18 bytes. -/
theorem pad_row {m : List (BitVec 8)} (hm : m.length = 18) :
    pad m 168 0x1f = m ++ ([0x1f, 0, 0, 0, 0, 0] ++ row_tail) := by
  rw [pad, hm]
  exact congrArg (m ++ ·) (by decide +kernel)

/-- The lanes from the fourth on of the padded input of a row. -/
theorem row_tail_lanes : ∀ l, l < 22 →
    (if 8 * (l + 3) + 8 ≤ 2 + 16 + (6 + 144) then (0 : BitVec 64) ^^^ le64_at row_tail (8 * l)
      else 0) =
      nth l [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8000000000000000, 0, 0, 0, 0] := by
  decide +kernel

/-- The padded input of a row, added to the state of zeros. -/
theorem xor_block_row {seed : List (BitVec 8)} (hs : seed.length = 16) {i : Nat} (hi : i < 65536) :
    xor_block zero_lanes
        (pad ([BitVec.ofNat 8 (i % 256), BitVec.ofNat 8 (i / 256)] ++ seed) 168 0x1f) =
      row_state (le64_at seed 0) (le64_at seed 8) i := by
  have hlo : BitVec.ofNat 64 i = (BitVec.ofNat 8 (i % 256)).setWidth 64 |||
      (BitVec.ofNat 8 (i / 256)).setWidth 64 <<< 8 := by
    apply BitVec.eq_of_toNat_eq
    have h1 : i % 256 % 2 ^ 8 % 2 ^ 64 < 2 ^ 8 := by omega
    have h2 : (i / 256 % 2 ^ 8 % 2 ^ 64) <<< 8 % 2 ^ 64 = (i / 256) <<< 8 := by
      simp only [Nat.shiftLeft_eq]
      omega
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [h2, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h1, Nat.shiftLeft_eq]
    omega
  rw [row_state, hlo]
  generalize BitVec.ofNat 8 (i % 256) = x
  generalize BitVec.ofNat 8 (i / 256) = y
  match seed, hs with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
    generalize hseed : [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] = seed
    have e0 : le64_at [x, y, b0, b1, b2, b3, b4, b5] 0 =
        x.setWidth 64 ||| y.setWidth 64 <<< 8 ||| le64_at seed 0 <<< 16 := by
      apply BitVec.eq_of_getLsbD_eq
      subst hseed
      simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and,
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, getLsbD_le64_at']
      simp [nth]
    have e1 : le64_at [b6, b7, b8, b9, b10, b11, b12, b13] 0 =
        le64_at seed 0 >>> 48 ||| le64_at seed 8 <<< 16 := by
      apply BitVec.eq_of_getLsbD_eq
      subst hseed
      simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and,
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, getLsbD_le64_at']
      simp [nth]
    have e2 : le64_at [b14, b15, 0x1f, 0, 0, 0, 0, 0] 0 = le64_at seed 8 >>> 48 ||| 0x1f0000 := by
      rw [show (0x1f0000 : BitVec 64) = (0x1f : BitVec 8).setWidth 64 <<< 16 by decide +kernel]
      generalize (0x1f : BitVec 8) = z
      apply BitVec.eq_of_getLsbD_eq
      subst hseed
      simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and,
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_ushiftRight, getLsbD_le64_at']
      simp [nth]
    rw [← e0, ← e1, ← e2, pad_row (by rw [← hseed]; rfl), ← hseed]
    refine ext_nth (length_lanes _) fun l hl => ?_
    rw [xor_block, length_lanes] at hl
    rw [xor_block, nth_lanes _ hl, zero_lanes, nth_lanes _ hl, List.length_append,
      List.length_append, List.length_append, show row_tail.length = 144 by decide +kernel]
    match l, hl with
    | 0, _ => exact BitVec.zero_xor
    | 1, _ => exact BitVec.zero_xor
    | 2, _ => exact BitVec.zero_xor
    | l + 3, hl =>
      rw [← List.append_assoc, le64_at_append_right _ _ (k := 8 * l) (by simp; omega)]
      exact row_tail_lanes l (by omega)

theorem length_squeeze (r outlen : Nat) :
    ∀ s : List (BitVec 64), (squeeze s r outlen).length = outlen := by
  induction outlen using Nat.strongRecOn with
  | ind outlen ih =>
    intro s
    rw [squeeze_eq]
    split
    · simp [state_bytes]
    · rw [List.length_append, ih (outlen - r) (by omega)]
      simp only [state_bytes, List.length_map, List.length_range]
      omega

/-! ## The sponge is that of note 000014 -/

section
open Standards Standards.Fips202

private theorem pad_eq (m : Bytes) {r : Nat} (hr : 0 < r) (d : Byte) :
    pad m r d = Agree.Keccak.pad r d m := by
  have := Nat.mod_lt m.length hr
  simp only [pad, Agree.Keccak.pad]
  congr 1
  split
  next h => simp [h]
  next h =>
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    simp only [List.length_map, List.length_range] at hi
    cases i with
    | zero => simp [show ¬ 0 = r - m.length % r - 1 by omega]
    | succ i => simp [List.getElem_append]; split <;> split <;> first | omega | rfl

private theorem absorb_eq (r k : Nat) (s p) : absorb_steps r k s p =
    (List.range k).foldl (fun s i => keccak_f (xor_block s ((p.drop (r * i)).take r))) s := by
  induction k generalizing s p with
  | zero => rfl
  | succ k ih =>
    simp [absorb_steps, ih, List.range_succ_eq_map, List.foldl_map, Nat.mul_succ, Nat.add_comm]

/-- At a rate of whole lanes, with the suffix of SHAKE. -/
theorem sponge_eq {r : Nat} (hr : 0 < r ∧ r < 200) (h8 : 8 ∣ r) (m : List (BitVec 8)) (n : Nat) :
    sponge m r 0x1f n = (bytesOfBitsLsb (SPONGE (KECCAK_p 1600 24) pad10s1 (8 * r)
      (bitsOfBytesLsb m ++ [1, 1, 1, 1]) (8 * n))).toList := by
  have it (k s) : iter_p s k = Nat.repeat keccak_f k s := by
    induction k <;> simp_all [iter_p, Nat.repeat]
  have sq (s) : squeeze s r n =
      (List.range n).map fun i => state_byte (Nat.repeat keccak_f (i / r) s) (i % r) :=
    ext_nth (by simp [length_squeeze]) fun t ht => by
      rw [length_squeeze] at ht
      rw [nth_squeeze hr.1 _ _ _ ht, nth_map_range _ ht, it]
  rw [sponge, sq, absorb_blocks, absorb_eq, pad_eq m hr.1]
  refine Agree.Keccak.take_eq _ _ fun i hi j hj => ?_
  have := Nat.mod_lt i hr.1
  have zero : string zero_lanes = zeros 1600 := by
    ext i h
    rw [string, Vector.getElem_ofFn, zero_lanes, nth_lanes _ (show i / 64 < 25 by omega)]; simp
  rw [← (Agree.Keccak.sponge_eq hr id string (fun _ => True)
    (f := keccak_f) (add := xor_block) (zero := zero_lanes) ⟨trivial, zero⟩
    (fun s _ => ⟨trivial, string_keccak_f s⟩) (fun s _ X hX => ⟨trivial, fun i hi => ?_⟩)
    (d := 0x1f) (t := [1, 1, 1, 1]) (by decide +kernel) m _ (List.map_id _) i).2 n hi j hj]
  · have ff : ∀ j (h : j < 8), (0xff#8)[j] = true := by decide
    simp [string, state_byte, hj, ff j hj, show (8 * (i % r) + j) / 64 = i % r / 8 by omega,
      show (8 * (i % r) + j) % 64 = 8 * (i % r % 8) + j by omega]
  · simp only [string, Vector.getElem_ofFn, xor_block, List.map_id]
    rw [nth_lanes _ (by omega)]
    split
    · rw [BitVec.getLsbD_xor, getLsbD_le64_at _ _ (by omega),
        show 8 * (i / 64) + i % 64 / 8 = i / 8 by omega, show i % 64 % 8 = i % 8 by omega]
    · simp [List.getElem?_eq_none (show X.length ≤ i / 8 by omega)]

theorem shake128_eq (m : List (BitVec 8)) (n : Nat) : shake128 m n = sponge m 168 0x1f n := by
  rw [shake128, sponge_eq (by decide) (by decide)]
  rfl

end

/-- A row of the matrix from SHAKE128 is squeezed from the padded input of the row. -/
theorem shake128_row_input {seed : List (BitVec 8)} (hs : seed.length = 16) {i : Nat}
    (hi : i < 65536) (len : Nat) :
    shake128 (row_input seed i) len =
      squeezed (row_state (le64_at seed 0) (le64_at seed 8) i) 168 len := by
  have hlen : (pad (row_input seed i) 168 0x1f).length = 168 := by
    simp [pad, row_input, hs]
  rw [shake128_eq, sponge, absorb_blocks, hlen]
  show squeeze (keccak_f (xor_block zero_lanes (List.take 168 _))) 168 len = _
  rw [List.take_of_length_le (Nat.le_of_eq hlen), row_input, xor_block_row hs hi]
  refine ext_nth (by simp [length_squeeze, squeezed]) fun t ht => ?_
  rw [length_squeeze] at ht
  rw [nth_squeeze (by decide) _ _ _ ht, iter_p_keccak_f, squeezed, nth_map_range _ ht]

end FrodoAsm.Frodo

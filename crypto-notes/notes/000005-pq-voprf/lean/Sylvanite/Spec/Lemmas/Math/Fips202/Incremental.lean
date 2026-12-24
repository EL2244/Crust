import Sylvanite.Spec.Lemmas.Math.Fips202.Agree
/-!
# The sponge, byte by byte

Consequences of the definitions of `Lanes.lean`, for programs that absorb a message and squeeze the output in pieces:
`xorByte`, which xors a byte into a state, facts on `xorBlock`, `blocks` and `absorb`, the bytes of `bytesOfState`,
the lengths of `xorByte` and `slice`, and the states `mid` and `iter`. Nothing here is part of the specification.
-/
namespace Sylvanite.Fips202

/-- Byte `i` of a state xored with `x`. -/
def xorByte (s : List (BitVec 64)) (i : Nat) (x : BitVec 8) : List (BitVec 64) :=
  s.set (i / 8) (s.getD (i / 8) 0#64 ^^^ (x.setWidth 64 <<< (8 * (i % 8))))

theorem xorBlock_nil (s : List (BitVec 64)) : xorBlock s [] = s := by
  induction s with
  | nil => rfl
  | cons w r ih => simp [xorBlock, laneOfBytes, ih]

theorem blocks_take (rate n : Nat) (p q : List (BitVec 8)) (h : rate * n ≤ p.length) :
    blocks rate n (p ++ q) = blocks rate n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ] at h
    rw [blocks, blocks, List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      ih _ (by rw [List.length_drop]; omega)]

theorem blocks_add (rate a b : Nat) (p : List (BitVec 8)) :
    blocks rate (a + b) p = blocks rate a p ++ blocks rate b (p.drop (rate * a)) := by
  induction a generalizing p with
  | zero => simp [blocks]
  | succ a ih =>
    rw [Nat.succ_add, blocks, blocks, ih, List.drop_drop, Nat.mul_succ, Nat.add_comm rate, List.cons_append]

/-- Absorbing whole blocks one after the other. -/
theorem absorb_append {rate : Nat} (hr : 0 < rate) (s : List (BitVec 64)) (p q : List (BitVec 8)) (hp : rate ∣ p.length) :
    absorb rate s (p ++ q) = absorb rate (absorb rate s p) q := by
  obtain ⟨k, hk⟩ := hp
  have h1 : (p ++ q).length / rate = k + q.length / rate := by
    rw [List.length_append, hk, Nat.add_comm, Nat.add_mul_div_left _ _ hr, Nat.add_comm]
  have h2 : p.length / rate = k := by rw [hk, Nat.mul_div_cancel_left _ hr]
  unfold absorb
  rw [h1, h2, blocks_add, List.foldl_append, blocks_take _ _ _ _ (by omega), ← hk, List.drop_left' rfl]

theorem absorb_one {rate : Nat} (hr : 0 < rate) (s : List (BitVec 64)) (b : List (BitVec 8)) (hb : b.length = rate) :
    absorb rate s b = absorbBlock s b := by
  unfold absorb
  rw [hb, Nat.div_self hr]
  simp [blocks, ← hb]

theorem length_xorByte (s : List (BitVec 64)) (i : Nat) (x : BitVec 8) : (xorByte s i x).length = s.length := by
  simp [xorByte]

theorem getD_set {α : Type} (l : List α) (i j : Nat) (x d : α) :
    (l.set i x).getD j d = if i = j ∧ i < l.length then x else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases h2 : i < l.length
    · simp [h2]
    · simp [h2]
  · simp [h]

/-- Bit `z` of lane `k` after xoring the byte `x` in at position `i`: the old bit, flipped by bit `z % 8` of `x` when `8
* k + z / 8 = i`. -/
theorem getD_xorByte (s : List (BitVec 64)) (i : Nat) (x : BitVec 8) (hi : i < 8 * s.length) (k z : Nat) (hz : z < 64) :
    ((xorByte s i x).getD k 0#64).getLsbD z =
      ((s.getD k 0#64).getLsbD z ^^ (decide (8 * k + z / 8 = i) && x.getLsbD (z % 8))) := by
  unfold xorByte
  rw [getD_set]
  by_cases h : i / 8 = k
  · rw [if_pos ⟨h, by omega⟩, BitVec.getLsbD_xor, h, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    congr 1
    by_cases h2 : 8 * k + z / 8 = i
    · have e : z - 8 * (i % 8) = z % 8 := by omega
      have e2 : ¬ z < 8 * (i % 8) := by omega
      rw [e]; simp [hz, h2, e2]; omega
    · by_cases h3 : z < 8 * (i % 8)
      · simp [h2, h3]
      · rw [BitVec.getLsbD_of_ge x _ (by omega)]; simp [h2]
  · rw [if_neg (fun hh => h hh.1)]
    have : ¬ 8 * k + z / 8 = i := by omega
    simp [this]

/-- The block `b ++ [x]` is `b` and then the byte `x`. -/
theorem xorBlock_snoc (s : List (BitVec 64)) (b : List (BitVec 8)) (x : BitVec 8) (hb : b.length < 8 * s.length) :
    xorBlock s (b ++ [x]) = xorByte (xorBlock s b) b.length x := by
  apply ext_getD 0#64
  · rw [length_xorByte, length_xorBlock, length_xorBlock]
  · intro k hk
    rw [length_xorBlock] at hk
    apply BitVec.eq_of_getLsbD_eq
    intro z hz
    rw [getD_xorByte _ _ _ (by rw [length_xorBlock]; exact hb) _ _ hz, getD_xorBlock _ _ _ hk, getD_xorBlock _ _ _ hk,
      BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      getLsbD_laneOfBytes _ _ hz (by rw [List.length_take]; omega), getLsbD_laneOfBytes _ _ hz (by rw [List.length_take]; omega),
      getD_take, if_pos (by omega), getD_drop, getD_take, if_pos (by omega), getD_drop]
    rw [Bool.xor_assoc]
    congr 1
    by_cases h : 8 * k + z / 8 < b.length
    · rw [getD_append_lt _ h]
      simp [show ¬ 8 * k + z / 8 = b.length by omega]
    · rw [getD_append_ge _ (by omega), getD_of_ge (l := b) _ (by omega)]
      by_cases h2 : 8 * k + z / 8 = b.length
      · simp [h2]
      · rw [getD_of_ge _ (by simp; omega)]; simp [h2]

theorem xorByte_zero (s : List (BitVec 64)) (i : Nat) (hi : i < 8 * s.length) : xorByte s i 0#8 = s := by
  apply ext_getD 0#64 (length_xorByte ..)
  intro k hk
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [getD_xorByte _ _ _ hi _ _ hz]; simp

theorem xorBlock_zeros (s : List (BitVec 64)) (b : List (BitVec 8)) (n : Nat) (hb : b.length + n ≤ 8 * s.length) :
    xorBlock s (b ++ List.replicate n 0#8) = xorBlock s b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', ← List.append_assoc,
      xorBlock_snoc _ _ _ (by rw [List.length_append, List.length_replicate]; omega), ih (by omega),
      xorByte_zero _ _ (by rw [length_xorBlock, List.length_append, List.length_replicate]; omega)]

theorem xorByte_or (s : List (BitVec 64)) (i : Nat) (x y : BitVec 8) (hi : i < 8 * s.length) (h : x &&& y = 0#8) :
    xorByte s i (x ||| y) = xorByte (xorByte s i x) i y := by
  apply ext_getD 0#64
  · rw [length_xorByte, length_xorByte, length_xorByte]
  intro k hk
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [getD_xorByte _ _ _ hi _ _ hz, getD_xorByte _ _ _ (by rw [length_xorByte]; exact hi) _ _ hz, getD_xorByte _ _ _ hi _ _ hz]
  have hb : (x.getLsbD (z % 8) && y.getLsbD (z % 8)) = false := by
    rw [← BitVec.getLsbD_and, h]; simp
  rw [BitVec.getLsbD_or]
  by_cases hd : decide (8 * k + z / 8 = i) = true
  · rw [hd]
    revert hb
    cases x.getLsbD (z % 8) <;> cases y.getLsbD (z % 8) <;> simp
  · simp only [Bool.not_eq_true] at hd
    rw [hd]; simp

/-- Byte `j` of a state, as programs read it. -/
theorem getD_bytesOfState (s : List (BitVec 64)) (j : Nat) :
    (bytesOfState s).getD j 0#8 = (s.getD (j / 8) 0#64 >>> (8 * (j % 8))).setWidth 8 := by
  unfold bytesOfState
  rw [getD_flatMap _ 8 (by omega) length_bytesOfLane 0#8 0#64 (by
      intro j; unfold bytesOfLane; rw [getD_map_range]; split <;> simp)]
  unfold bytesOfLane
  rw [getD_map_range, if_pos (by omega)]

theorem length_slice {rate : Nat} (hr0 : 0 < rate) (hr : rate ≤ 200) (suffix : BitVec 8) (m : List (BitVec 8)) (i n : Nat) :
    (slice rate suffix m i n).length = n := by
  unfold slice
  rw [List.length_drop, length_sponge hr0 hr]; omega

/-- The state when the message so far is `m`. -/
def mid (rate : Nat) (m : List (BitVec 8)) : List (BitVec 64) :=
  let n := rate * (m.length / rate)
  xorBlock (absorb rate zeroState (m.take n)) (m.drop n)

/-- `n` permutations. -/
def iter : Nat → List (BitVec 64) → List (BitVec 64)
  | 0, s => s
  | n + 1, s => iter n (keccakF s)

end Sylvanite.Fips202


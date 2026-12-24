import Sylvanite.Spec.Lemmas.Math.Fips202.Incremental
/-!
# The sponge, byte by byte

Consequences of the definitions of `Lanes.lean`, for programs that absorb a message and squeeze the
output in pieces. Nothing here is part of the specification.

* `mid rate m`: the state when the message so far is `m`, full blocks absorbed, the rest xored in.
  `mid_nil`, `mid_snoc`, `mid_block`.
* `absorbed_eq`: the end of the message.
* `getD_sponge`: byte `i` of the output.
* `shake256_eq`: SHAKE256 is the sponge on lanes.
-/
namespace Sylvanite.Fips202

theorem mid_nil (rate : Nat) : mid rate [] = zeroState := by
  unfold mid absorb
  simp [blocks, xorBlock_nil]

/-- A block more, behind whole blocks. -/
theorem mid_block {rate : Nat} (hr : 0 < rate) (m b : List (BitVec 8)) (hm : rate ∣ m.length) (hb : b.length = rate) :
    mid rate (m ++ b) = absorbBlock (mid rate m) b := by
  obtain ⟨k, hk⟩ := hm
  have h2 : m.length / rate = k := by rw [hk, Nat.mul_div_cancel_left _ hr]
  have h1 : (m ++ b).length / rate = k + 1 := by
    rw [List.length_append, hk, hb, ← Nat.mul_succ, Nat.mul_div_cancel_left _ hr]
  unfold mid
  simp only []
  rw [h1, h2, List.take_of_length_le (by rw [List.length_append, hk, hb, Nat.mul_succ]; exact Nat.le_refl _),
    List.drop_of_length_le (by rw [List.length_append, hk, hb, Nat.mul_succ]; exact Nat.le_refl _),
    xorBlock_nil, ← hk, List.take_length, List.drop_length, xorBlock_nil,
    absorb_append hr _ _ _ ⟨k, hk⟩, absorb_one hr _ _ hb]

theorem length_mid {rate : Nat} (hr : rate ≤ 200) (m : List (BitVec 8)) : (mid rate m).length = 25 := by
  unfold mid
  simp only []
  rw [length_xorBlock, length_absorb hr _ _ rfl]

/-- A byte more. -/
theorem mid_snoc {rate : Nat} (hr0 : 0 < rate) (hr : rate ≤ 200) (m : List (BitVec 8)) (x : BitVec 8) :
    mid rate (m ++ [x]) =
      if m.length % rate + 1 = rate then keccakF (xorByte (mid rate m) (m.length % rate) x)
      else xorByte (mid rate m) (m.length % rate) x := by
  have hd := Nat.div_add_mod m.length rate
  have hm := Nat.mod_lt m.length hr0
  have hl : (m.drop (rate * (m.length / rate))).length = m.length % rate := by rw [List.length_drop]; omega
  have ha : (absorb rate zeroState (m.take (rate * (m.length / rate)))).length = 25 := length_absorb hr _ _ rfl
  have key : xorBlock (absorb rate zeroState (m.take (rate * (m.length / rate)))) (m.drop (rate * (m.length / rate)) ++ [x]) =
      xorByte (mid rate m) (m.length % rate) x := by
    rw [xorBlock_snoc _ _ _ (by rw [ha, hl]; omega), hl]; rfl
  by_cases h : m.length % rate + 1 = rate
  · rw [if_pos h, ← key]
    have e : (m ++ [x]).length = rate * (m.length / rate + 1) := by
      rw [List.length_append, List.length_singleton, Nat.mul_succ]; omega
    have e2 : (m ++ [x]).length / rate = m.length / rate + 1 := by rw [e, Nat.mul_div_cancel_left _ hr0]
    have e3 : m ++ [x] = m.take (rate * (m.length / rate)) ++ (m.drop (rate * (m.length / rate)) ++ [x]) := by
      rw [← List.append_assoc, List.take_append_drop]
    conv => lhs; unfold mid
    simp only []
    rw [e2, ← e, List.take_length, List.drop_length, xorBlock_nil, e3,
      absorb_append hr0 _ _ _ ⟨m.length / rate, by rw [List.length_take]; omega⟩,
      absorb_one hr0 _ _ (by rw [List.length_append, hl]; exact h)]
    rfl
  · rw [if_neg h, ← key]
    have e2 : (m ++ [x]).length / rate = m.length / rate := by
      rw [List.length_append, List.length_singleton]
      apply Nat.div_eq_of_lt_le <;> rw [Nat.mul_comm] <;> (try rw [Nat.mul_succ]) <;> omega
    conv => lhs; unfold mid
    simp only []
    rw [e2, List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]

/-- The padding: the suffix at the position, 0x80 into the last byte of the block, and the permutation. -/
theorem absorbed_eq {rate : Nat} (hr0 : 0 < rate) (hr : rate ≤ 200) (suffix : BitVec 8) (hs : suffix &&& 0x80#8 = 0#8)
    (m : List (BitVec 8)) :
    absorbed rate suffix m =
      keccakF (xorByte (xorByte (mid rate m) (m.length % rate) suffix) (rate - 1) 0x80#8) := by
  have hd := Nat.div_add_mod m.length rate
  have hm := Nat.mod_lt m.length hr0
  have hl : (m.drop (rate * (m.length / rate))).length = m.length % rate := by rw [List.length_drop]; omega
  have ha : (absorb rate zeroState (m.take (rate * (m.length / rate)))).length = 25 := length_absorb hr _ _ rfl
  have hA : ∀ t, t.length = rate - m.length % rate →
      absorb rate zeroState (m ++ t) = keccakF (xorBlock (absorb rate zeroState (m.take (rate * (m.length / rate))))
        (m.drop (rate * (m.length / rate)) ++ t)) := by
    intro t ht
    have e3 : m ++ t = m.take (rate * (m.length / rate)) ++ (m.drop (rate * (m.length / rate)) ++ t) := by
      rw [← List.append_assoc, List.take_append_drop]
    rw [e3, absorb_append hr0 _ _ _ ⟨m.length / rate, by rw [List.length_take]; omega⟩,
      absorb_one hr0 _ _ (by rw [List.length_append, hl, ht]; omega)]
    rfl
  unfold absorbed pad
  simp only []
  split
  · next h1 =>
    rw [hA _ (by simpa using h1.symm)]
    rw [xorBlock_snoc _ _ _ (by rw [ha, hl]; omega), hl, xorByte_or _ _ _ _ (by rw [length_xorBlock, ha]; omega) hs]
    have : rate - 1 = m.length % rate := by omega
    rw [this]; rfl
  · next h1 =>
    rw [List.append_assoc, List.append_assoc, hA _ (by simp; omega), ← List.append_assoc, ← List.append_assoc,
      xorBlock_snoc _ _ _ (by simp only [List.length_append, List.length_replicate, List.length_singleton, ha, hl]; omega),
      xorBlock_zeros _ _ _ (by simp only [List.length_append, List.length_singleton, ha, hl]; omega),
      xorBlock_snoc _ _ _ (by rw [ha, hl]; omega), hl]
    have : (m.drop (rate * (m.length / rate)) ++ [suffix] ++ List.replicate (rate - m.length % rate - 2) 0#8).length = rate - 1 := by
      simp only [List.length_append, List.length_replicate, List.length_singleton, hl]; omega
    rw [this]; rfl

theorem iter_succ (n : Nat) (s : List (BitVec 64)) : iter (n + 1) s = keccakF (iter n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [iter, ih, iter]

theorem getD_squeeze {rate : Nat} (hr0 : 0 < rate) (hr : rate ≤ 200) (n i : Nat) (hi : i < rate * n)
    (s : List (BitVec 64)) (hs : s.length = 25) :
    (squeeze rate n s).getD i 0#8 = (bytesOfState (iter (i / rate) s)).getD (i % rate) 0#8 := by
  induction n generalizing i s with
  | zero => exact absurd hi (by omega)
  | succ n ih =>
    have hl : ((bytesOfState s).take rate).length = rate := by
      rw [List.length_take, length_bytesOfState, hs]; omega
    rw [squeeze]
    by_cases h : i < rate
    · rw [getD_append_lt _ (by rw [hl]; exact h), getD_take, if_pos h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
    · have h : rate ≤ i := by omega
      rw [Nat.mul_succ] at hi
      rw [getD_append_ge _ (by rw [hl]; exact h), hl, ih (i - rate) (by omega) _ (keccakF_length hs),
        Nat.div_eq_sub_div hr0 h, ← Nat.mod_eq_sub_mod h]
      rfl

/-- Byte `i` of the output: byte `i mod rate` of the state after `i / rate` more permutations. -/
theorem getD_sponge {rate : Nat} (hr0 : 0 < rate) (hr : rate ≤ 200) (suffix : BitVec 8) (m : List (BitVec 8)) (n i : Nat) (hi : i < n) :
    (sponge rate suffix m n).getD i 0#8 =
      (bytesOfState (iter (i / rate) (absorbed rate suffix m))).getD (i % rate) 0#8 := by
  unfold sponge
  rw [getD_take, if_pos hi, getD_squeeze hr0 hr _ _ _ _ (length_absorbed hr suffix m)]
  have h3 := Nat.div_add_mod (n + rate - 1) rate
  have h4 := Nat.mod_lt (n + rate - 1) hr0
  omega

/-- Byte `j` of the `n` bytes that follow the first `i`. -/
theorem getD_slice {rate : Nat} (hr0 : 0 < rate) (hr : rate ≤ 200) (suffix : BitVec 8) (m : List (BitVec 8)) (i n j : Nat) (hj : j < n) :
    (slice rate suffix m i n).getD j 0#8 =
      (bytesOfState (iter ((i + j) / rate) (absorbed rate suffix m))).getD ((i + j) % rate) 0#8 := by
  unfold slice
  rw [getD_drop, getD_sponge hr0 hr _ _ _ _ (by omega)]

/-- The output for fewer bytes is a prefix of the output for more (appendix A.2). -/
theorem take_sponge {rate : Nat} (hr0 : 0 < rate) (hr : rate ≤ 200) (suffix : BitVec 8) (m : List (BitVec 8)) (n k : Nat) :
    (sponge rate suffix m (n + k)).take n = sponge rate suffix m n := by
  apply ext_getD 0#8
  · rw [List.length_take, length_sponge hr0 hr, length_sponge hr0 hr]; omega
  · intro i hi
    rw [List.length_take, length_sponge hr0 hr] at hi
    rw [getD_take, if_pos (by omega), getD_sponge hr0 hr _ _ _ _ (by omega), getD_sponge hr0 hr _ _ _ _ (by omega)]

theorem shake256_eq (m : List (BitVec 8)) (n : Nat) : shake256 m n = sponge 136 0x1f#8 m n := by
  have cut (k p) : blocks 136 k p = (List.range k).map fun i => (p.drop (136 * i)).take 136 := by
    induction k generalizing p with
    | zero => rfl
    | succ k ih => simp [blocks, ih, List.range_succ_eq_map, Nat.mul_succ, Nat.add_comm]
  have rep (k s) : iter k s = Nat.repeat keccakF k s := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iter_succ, ih]; rfl
  have hp : (pad 136 0x1f#8 m).map id = Agree.Keccak.pad 136 0x1f#8 m := by
    simp only [pad, Agree.Keccak.pad, List.map_id]; split <;> simp
  rw [shake256, ← Agree.Keccak.take_eq fun i => (sponge 136 0x1f#8 m n).getD i 0#8]
  · exact ext_getD 0#8 (by simp [length_sponge]) fun i hi => by rw [getD_map_range, if_pos (by simpa using hi)]
  intro i hi j hj
  have := (Agree.Keccak.sponge_eq (r := 136) (by omega) id (Agree.Keccak.string <| cube ·) (·.length = 25)
    (f := keccakF) (add := xorBlock) (zero := zeroState)
    ⟨rfl, Vector.ext fun i _ => by rw [getElem_cube, zeroState, getD_replicate]; simp [Standards.bit_zero]⟩ (fun _ => keccakF_eq)
    (fun s hs X _ => ⟨(length_xorBlock ..).trans hs, fun i hi => by
      rw [getElem_cube, getElem_cube, getD_xorBlock _ _ _ (by omega), BitVec.getLsbD_xor,
        getLsbD_laneOfBytes _ _ (by omega) (by rw [List.length_take]; omega), getD_take, if_pos (by omega), getD_drop,
        List.map_id, show 8 * (i / 64) + i % 64 / 8 = i / 8 by omega, show i % 64 % 8 = i % 8 by omega]; rfl⟩)
    (t := [true, true, true, true]) (by decide) m _ hp i).2 n hi j hj
  unfold Standards.Fips202.SHAKE256 Standards.Fips202.KECCAK
  refine .trans ?_ this
  rw [getElem_cube, getD_sponge (by omega) (by omega) _ _ _ _ hi, getD_bytesOfState, rep, absorbed, absorb, cut,
    List.foldl_map, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, decide_eq_true hj, Bool.true_and,
    show (8 * (i % 136) + j) / 64 = i % 136 / 8 by omega, show (8 * (i % 136) + j) % 64 = 8 * (i % 136 % 8) + j by omega]
  rfl

/-! ## For programs that xor whole lanes, and that permute late -/

theorem mid_of_dvd {rate : Nat} (hr : 0 < rate) (P : List (BitVec 8)) (h : rate ∣ P.length) :
    mid rate P = absorb rate zeroState P := by
  obtain ⟨k, hk⟩ := h
  have h2 : P.length / rate = k := by rw [hk, Nat.mul_div_cancel_left _ hr]
  unfold mid
  simp only []
  rw [h2, ← hk, List.take_length, List.drop_length, xorBlock_nil]

/-- Less than a block behind whole blocks. -/
theorem mid_rest {rate : Nat} (hr : 0 < rate) (P b : List (BitVec 8)) (h : rate ∣ P.length) (hb : b.length < rate) :
    mid rate (P ++ b) = xorBlock (mid rate P) b := by
  obtain ⟨k, hk⟩ := id h
  have h2 : (P ++ b).length / rate = k := by
    rw [List.length_append, hk, Nat.mul_add_div hr, Nat.div_eq_of_lt hb, Nat.add_zero]
  rw [mid_of_dvd hr P h]
  unfold mid
  simp only []
  rw [h2, ← hk, List.take_left' rfl, List.drop_left' rfl]

end Sylvanite.Fips202

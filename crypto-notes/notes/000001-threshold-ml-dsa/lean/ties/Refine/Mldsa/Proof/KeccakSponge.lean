import Refine.Mldsa.Abs
import Rust.Std.Spec
/-!
# The sponge byte by byte, and the code's words as a state

The code keeps the state as 25 words and its place in the block. These lemmas say how the state after an input grows by
one byte, by a run of bytes within a block and by the padding, and how bytes of the output are read from it.
-/
namespace Refine.Mldsa.Sponge
open Aeneas Aeneas.Std Fips204 Fips204.Keccak Rust mldsa

/-! ## States -/
theorem lane_ext {A B : State} (h : ∀ l < 25, lane A l = lane B l) : A = B :=
  Vector.ext fun l hl => by simpa [lane, hl] using h l hl
theorem lane_set (A : State) (i l : ℕ) (v : Lane) :
    lane (A.setIfInBounds i v) l = if i = l ∧ l < 25 then v else lane A l := by
  unfold lane
  rw [Vector.getElem?_setIfInBounds]
  by_cases h : i = l
  · subst h; by_cases h' : i < 25 <;> simp [h']
  · simp [h]
theorem lane_st (s : Array U64 25#usize) (l : ℕ) (h : l < 25) : lane (st s) l = (s.val[l]!).bv := by simp [lane, st, h]
theorem lane_of {s : Array U64 25#usize} {i : ℕ} {x : U64} {h : i < s.val.length} (hx : x = s.val[i]) :
    x.bv = lane (st s) i := by
  rw [hx, lane_st s i (by simpa using h), getElem!_pos s.val i h]
theorem st_set (s : Array U64 25#usize) (i : Usize) (v : U64) : st (s.set i v) = (st s).setIfInBounds i.val v.bv := by
  refine lane_ext fun l hl => ?_
  rw [lane_set, lane_st _ _ hl, lane_st _ _ hl, Array.set_val_eq]
  by_cases h : i.val = l
  · subst h; rw [if_pos ⟨rfl, hl⟩, getElem!_pos _ _ (by simpa using hl)]; simp
  · rw [if_neg (fun x => h x.1)]; simp [List.getElem!_eq_getElem?_getD, h]
theorem st_zero : st (Array.repeat 25#usize 0#u64) = Vector.replicate 25 0 := by decide

/-! ## Arithmetic of places -/
theorem add_div (r L k : ℕ) (hr : 0 < r) : (L + k) / r = (L % r + k) / r + L / r := by
  conv_lhs => rw [← Nat.mod_add_div L r]
  rw [show L % r + r * (L / r) + k = (L % r + k) + r * (L / r) by ring, Nat.add_mul_div_left _ _ hr]
theorem add_mod (r L k : ℕ) : (L + k) % r = (L % r + k) % r := by
  rw [Nat.add_mod, Nat.add_mod (L % r) k r, Nat.mod_mod]
theorem within (r L k : ℕ) (hr : 0 < r) (h : L % r + k < r) : (L + k) / r = L / r ∧ (L + k) % r = L % r + k := by
  rw [add_div r L k hr, add_mod, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; simp
theorem at_end (r L k : ℕ) (hr : 0 < r) (h : L % r + k = r) : (L + k) / r = L / r + 1 ∧ (L + k) % r = 0 := by
  rw [add_div r L k hr, add_mod, h, Nat.div_self hr, Nat.mod_self]; omega
theorem mul_add_div' (r k x : ℕ) (h : x < r) : (r * k + x) / r = k ∧ (r * k + x) % r = x := by
  have hr : 0 < r := by omega
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]; simp

/-! ## Absorbing -/
theorem xorByte_zero (A : State) (i : ℕ) : xorByte A i 0 = A := lane_ext fun l hl => by
  rw [xorByte, lane_set]; split_ifs with h
  · rw [h.1]; simp
  · rfl
/-- The bytes w xored into A from place p on. -/
def xorAt (A : State) (p : ℕ) (w : Bytes) : State := (w.zipIdx p).foldl (fun A x => xorByte A x.2 x.1) A
theorem xorAt_nil (A : State) (p : ℕ) : xorAt A p [] = A := rfl
theorem xorAt_snoc (A : State) (p : ℕ) (w : Bytes) (b : Fin 256) :
    xorAt A p (w ++ [b]) = xorByte (xorAt A p w) (p + w.length) b := by
  simp [xorAt, List.zipIdx_append]
theorem xorAt_one (A : State) (p : ℕ) (b : Fin 256) : xorAt A p [b] = xorByte A p b := rfl
theorem xorAt_zeros (A : State) (p k : ℕ) : xorAt A p (List.replicate k 0) = A := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ', xorAt_snoc, xorByte_zero, ih]
theorem xorBlock_nil (A : State) : xorBlock A [] = A := rfl
theorem xorBlock_snoc (A : State) (P : Bytes) (b : Fin 256) : xorBlock A (P ++ [b]) = xorByte (xorBlock A P) P.length b := by
  simp [xorBlock, List.zipIdx_append]
theorem xorByte_twice (A : State) (i : ℕ) (a b c : Fin 256)
    (h : BitVec.ofNat 64 c = BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b) : xorByte (xorByte A i a) i b = xorByte A i c :=
  lane_ext fun l hl => by
    simp only [xorByte, lane_set, h]
    split_ifs with h1 h2 <;> simp_all [BitVec.xor_assoc, BitVec.shiftLeft_xor_distrib]

variable {r : ℕ}
/-- The state after the bytes M, before the padding: the whole blocks are absorbed and the rest is xored in. -/
def taken (r n : ℕ) (M : Bytes) : State := xorBlock (absorbP r n M) (M.drop (r * (M.length / r)))
theorem taken_nil (n : ℕ) : taken r n [] = Vector.replicate 25 0 := by simp [taken, absorbP, xorBlock]
/-- The first k blocks of P absorbed with the permutation f. -/
def blocks (r : ℕ) (f : State → State) (P : Bytes) (k : ℕ) : State :=
  (List.range k).foldl (fun A i => f (xorBlock A (part P (r * i) r))) (Vector.replicate 25 0)
theorem blocks_succ (f : State → State) (P : Bytes) (k : ℕ) :
    blocks r f P (k + 1) = f (xorBlock (blocks r f P k) (part P (r * k) r)) := by
  simp only [blocks, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
theorem blocks_congr (f : State → State) (P Q : Bytes) (k : ℕ) (h : r * k ≤ P.length) :
    blocks r f (P ++ Q) k = blocks r f P k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ] at h
    rw [blocks_succ, blocks_succ, ih (by omega), part, part, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
theorem absorbP_eq (n : ℕ) (P : Bytes) : absorbP r n P = blocks r (keccakP n) P (P.length / r) := rfl
theorem taken_snoc (hr : 0 < r) (n : ℕ) (M : Bytes) (b : Fin 256) : taken r n (M ++ [b]) =
    if M.length % r + 1 = r then keccakP n (xorByte (taken r n M) (M.length % r) b)
    else xorByte (taken r n M) (M.length % r) b := by
  have hm := Nat.mod_add_div M.length r
  have hlt := Nat.mod_lt M.length hr
  have hle : r * (M.length / r) ≤ M.length := Nat.mul_div_le _ _
  have hd : (M.drop (r * (M.length / r))).length = M.length % r := by rw [List.length_drop]; omega
  have hx : xorByte (taken r n M) (M.length % r) b = xorBlock (absorbP r n M) ((M ++ [b]).drop (r * (M.length / r))) := by
    rw [List.drop_append_of_le_length hle, xorBlock_snoc, hd, taken]
  have hl : (M ++ [b]).length = M.length + 1 := by simp
  rw [hx, taken, absorbP_eq, absorbP_eq, hl]
  split_ifs with h
  · obtain ⟨e1, -⟩ := at_end r M.length 1 hr h
    rw [e1, List.drop_eq_nil_of_le (by rw [hl, Nat.mul_succ]; omega), xorBlock_nil,
      blocks_succ, blocks_congr _ _ _ _ hle, part, List.take_of_length_le (by rw [List.length_drop, hl]; omega)]
  · obtain ⟨e1, -⟩ := within r M.length 1 hr (by omega)
    rw [e1, blocks_congr _ _ _ _ hle]
theorem taken_run (hr : 0 < r) (n : ℕ) (M w : Bytes) (h : M.length % r + w.length < r) :
    taken r n (M ++ w) = xorAt (taken r n M) (M.length % r) w := by
  induction w using List.reverseRecOn with
  | nil => rw [List.append_nil, xorAt_nil]
  | append_singleton w b ih =>
    simp only [List.length_append, List.length_singleton] at h
    have e : (M ++ w).length % r = M.length % r + w.length := by
      rw [List.length_append]; exact (within r _ _ hr (by omega)).2
    rw [← List.append_assoc, taken_snoc hr, if_neg (by omega), ih (by omega), xorAt_snoc, e]
theorem taken_run_end (hr : 0 < r) (n : ℕ) (M w : Bytes) (h : M.length % r + w.length = r) :
    taken r n (M ++ w) = keccakP n (xorAt (taken r n M) (M.length % r) w) := by
  induction w using List.reverseRecOn with
  | nil => have := Nat.mod_lt M.length hr; simp at h; omega
  | append_singleton w b _ =>
    simp only [List.length_append, List.length_singleton] at h
    have e : (M ++ w).length % r = M.length % r + w.length := by
      rw [List.length_append]; exact (within r _ _ hr (by omega)).2
    rw [← List.append_assoc, taken_snoc hr, if_pos (by omega), taken_run hr _ _ _ (by omega), xorAt_snoc, e]
theorem taken_whole (n : ℕ) (M : Bytes) (h : M.length % r = 0) : taken r n M = absorbP r n M := by
  have hm := Nat.mod_add_div M.length r
  rw [taken, List.drop_eq_nil_of_le (by omega), xorBlock_nil]
theorem taken_zeros (hr : 0 < r) (n : ℕ) (M : Bytes) :
    taken r n (M ++ List.replicate ((r - M.length % r) % r) 0) =
      if M.length % r = 0 then taken r n M else keccakP n (taken r n M) := by
  have hlt := Nat.mod_lt M.length hr
  split_ifs with h
  · rw [h, Nat.sub_zero, Nat.mod_self, List.replicate_zero, List.append_nil]
  · rw [Nat.mod_eq_of_lt (by omega), taken_run_end hr _ _ _ (by simp; omega), xorAt_zeros]
theorem ofNat_add_0x80 (d : Fin 256) (hd : d.val < 128) :
    BitVec.ofNat 64 (d + 0x80 : Fin 256) = BitVec.ofNat 64 d ^^^ BitVec.ofNat 64 (0x80 : Fin 256) := by
  revert d; decide +kernel
theorem absorbP_pad (hr : 0 < r) (n : ℕ) (d : Fin 256) (hd : d.val < 128) (M : Bytes) :
    absorbP r n (pad r d M) = keccakP n (xorByte (xorByte (taken r n M) (M.length % r) d) (r - 1) 0x80) := by
  have hlt := Nat.mod_lt M.length hr
  simp only [pad]
  split_ifs with h
  · have e : M.length % r + 1 = r := by omega
    rw [← taken_whole _ _ (by rw [List.length_append, List.length_singleton]; exact (at_end r _ _ hr e).2),
      taken_snoc hr, if_pos e, show r - 1 = M.length % r by omega, xorByte_twice _ _ _ _ _ (ofNat_add_0x80 d hd)]
  · have e : M ++ (d :: List.replicate (r - M.length % r - 2) 0 ++ [0x80]) =
        ((M ++ [d]) ++ List.replicate (r - M.length % r - 2) 0) ++ [0x80] := by simp
    have l1 : (M ++ [d]).length % r = M.length % r + 1 := by
      rw [List.length_append, List.length_singleton]; exact (within r _ _ hr (by omega)).2
    have l : ((M ++ [d]) ++ List.replicate (r - M.length % r - 2) 0).length % r = r - 1 := by
      rw [List.length_append, List.length_replicate, (within r _ _ hr (by omega)).2, l1]; omega
    rw [e, ← taken_whole _ _ (by rw [List.length_append, List.length_singleton]; exact (at_end r _ _ hr (by omega)).2),
      taken_snoc hr, if_pos (by omega), l, taken_run hr _ _ _ (by rw [l1]; simp; omega), xorAt_zeros,
      taken_snoc hr, if_neg (by omega)]

/-! ## Squeezing -/
theorem readByte_cast (A : State) (p : ℕ) (x : U64) (y : U8) (hx : x.bv = lane A (p / 8) >>> (8 * (p % 8)))
    (hy : y.val = x.val % 256) : byte y = readByte A p := by
  apply Fin.ext; rw [byte_val, hy, readByte, ← hx]; rfl
theorem Gives.read {s : keccak.Stream} {f i} (h : Gives s f i) (m : ℕ) (hm : s.pos.val + m < s.rate.val) :
    f (i + m) = readByte (st s.state) (s.pos.val + m) := by
  obtain ⟨-, -, -, Z, k, hf, hs, hi⟩ := h
  obtain ⟨e1, e2⟩ := mul_add_div' s.rate.val k (s.pos.val + m) hm
  rw [hf, hs, hi, Nat.add_assoc, e1, e2]

/-! ## Words of eight bytes -/
theorem xorAt_word_aux (A : State) (l : ℕ) (w : Bytes) (h : w.length ≤ 8) : ∃ v : Lane,
    xorAt A (8 * l) w = A.setIfInBounds l (lane A l ^^^ v) ∧
      ∀ j < 64, v.getLsbD j = (w.getD (j / 8) 0).val.testBit (j % 8) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨0, lane_ext fun i hi => by rw [xorAt_nil, lane_set]; split_ifs with e <;> simp [e], fun j _ => by simp⟩
  | append_singleton w b ih =>
    simp only [List.length_append, List.length_singleton] at h
    obtain ⟨v, h1, h2⟩ := ih (by omega)
    refine ⟨v ^^^ BitVec.ofNat 64 b <<< (8 * w.length), lane_ext fun i hi => ?_, fun j hj => ?_⟩
    · rw [xorAt_snoc, h1, xorByte, show (8 * l + w.length) / 8 = l by omega,
        show (8 * l + w.length) % 8 = w.length by omega]
      simp only [lane_set]
      split_ifs with e1 e2 <;> simp_all [BitVec.xor_assoc]
    · rw [BitVec.getLsbD_xor, h2 j hj, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
      rcases lt_trichotomy (j / 8) w.length with c | c | c
      · rw [List.getD_append _ _ _ _ c]; simp [show j < 8 * w.length by omega]
      · rw [List.getD_eq_default _ _ c.ge, List.getD_append_right _ _ _ _ c.ge, c, Nat.sub_self,
          show j - 8 * w.length = j % 8 by omega]
        simp [hj, show ¬ j < 8 * w.length by omega, show j % 8 < 64 by omega]
      · rw [List.getD_eq_default _ _ c.le, List.getD_eq_default _ _ (by simp; omega),
          Nat.testBit_lt_two_pow (x := b.val) (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (n := 2) (i := 8) (by omega) (by omega)))]
        simp
/-- Eight bytes xored in at a place that is a multiple of 8 change one word. -/
theorem xorAt_word (A : State) (p : ℕ) (w : Bytes) (hw : w.length = 8) (hp : p % 8 = 0) (u : Lane)
    (hu : ∀ j < 64, u.getLsbD j = (w.getD (j / 8) 0).val.testBit (j % 8)) :
    xorAt A p w = A.setIfInBounds (p / 8) (lane A (p / 8) ^^^ u) := by
  obtain ⟨v, h1, h2⟩ := xorAt_word_aux A (p / 8) w (by omega)
  rw [show 8 * (p / 8) = p by omega] at h1
  rw [h1, show v = u from BitVec.eq_of_getLsbD_eq fun j hj => by rw [h2 j hj, hu j hj]]

/-! ## Bytes of a word that the code reads -/
theorem cast_bit (x : U8) (m : ℕ) : (UScalar.cast .U64 x).bv.getLsbD m = x.val.testBit m := by
  rw [UScalar.cast_bv_eq, BitVec.getLsbD_setWidth]
  show (decide (m < 64) && x.bv.getLsbD m) = _
  rw [← BitVec.testBit_toNat]
  show (decide (m < 64) && x.val.testBit m) = x.val.testBit m
  by_cases hm : m < 64
  · simp [hm]
  · have : x.val < 2 ^ m := lt_of_lt_of_le (by scalar_tac) (Nat.pow_le_pow_right (n := 2) (i := 8) (by omega) (by omega))
    simp [hm, Nat.testBit_lt_two_pow this]
/-- One more byte of a word that the code reads, least significant first. -/
theorem load_step (u c v : BitVec 64) (x : U8) (w : List U8) (k : ℕ) (hk : k < w.length) (hx : x = w[k])
    (hc : c = (UScalar.cast .U64 x).bv <<< (8 * k)) (hv : v = u ||| c)
    (hu : ∀ j < 64, u.getLsbD j = (((bytes w).take k).getD (j / 8) 0).val.testBit (j % 8)) :
    ∀ j < 64, v.getLsbD j = (((bytes w).take (k + 1)).getD (j / 8) 0).val.testBit (j % 8) := by
  intro j hj
  have hl : ((bytes w).take k).length = k := by simp; omega
  rw [hv, BitVec.getLsbD_or, hu j hj, hc, BitVec.getLsbD_shiftLeft, cast_bit, List.take_add_one,
    List.getElem?_eq_getElem (by simpa using hk), Option.toList_some]
  rcases lt_trichotomy (j / 8) k with h | h | h
  · rw [List.getD_append _ _ _ _ (by omega)]; simp [show j < 8 * k by omega]
  · rw [List.getD_eq_default _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hl, h, Nat.sub_self,
      show j - 8 * k = j % 8 by omega]
    simp [hj, show ¬ j < 8 * k by omega, hx, bytes]
  · have hb : x.val < 2 ^ (j - 8 * k) :=
      lt_of_lt_of_le (by scalar_tac) (Nat.pow_le_pow_right (n := 2) (i := 8) (by omega) (by omega))
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega), Nat.testBit_lt_two_pow hb]
    simp
theorem part_getD (x : Bytes) (i k j : ℕ) (hj : j < k) : (part x i k).getD j 0 = x.getD (i + j) 0 := by
  simp only [part, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, if_pos hj]
theorem xorAt_byte (data : Slice U8) (b : Usize) (hlt : b.val < data.val.length) (i8 : U8) (h8 : i8 = data.val[b.val]) :
    [byte i8] = part (bytes data.val) b.val 1 := by
  simp [h8, part, bytes, List.take_one, List.getElem?_eq_getElem hlt]

/-! ## The code's sponge -/
theorem took_run {x y : keccak.Xof} {r n d M} (h : Took x r n d M) (w : Bytes)
    (hs : st y.state = xorAt (st x.state) x.pos.val w) (h1 : y.rate = x.rate) (h2 : y.rounds = x.rounds)
    (h3 : y.suffix = x.suffix) (hp : y.pos.val = x.pos.val + w.length) (hn : y.pos.val < r) : Took y r n d (M ++ w) := by
  obtain ⟨hr, hn24, hd, e1, e2, e3, e4, e5⟩ := h
  refine ⟨hr, hn24, hd, h1 ▸ e1, h2 ▸ e2, h3 ▸ e3, ?_, ?_⟩
  · rw [List.length_append, (within r _ _ hr.1 (by omega)).2]; omega
  · show _ = taken r n (M ++ w)
    rw [taken_run hr.1 _ _ _ (by omega), hs, e4, show st x.state = taken r n M from e5]
theorem took_run_end {x y : keccak.Xof} {r n d M} (h : Took x r n d M) (w : Bytes)
    (hs : st y.state = keccakP n (xorAt (st x.state) x.pos.val w)) (h1 : y.rate = x.rate) (h2 : y.rounds = x.rounds)
    (h3 : y.suffix = x.suffix) (hp : y.pos.val = 0) (hn : x.pos.val + w.length = r) : Took y r n d (M ++ w) := by
  obtain ⟨hr, hn24, hd, e1, e2, e3, e4, e5⟩ := h
  refine ⟨hr, hn24, hd, h1 ▸ e1, h2 ▸ e2, h3 ▸ e3, ?_, ?_⟩
  · rw [List.length_append, (at_end r _ _ hr.1 (by omega)).2]; omega
  · show _ = taken r n (M ++ w)
    rw [taken_run_end hr.1 _ _ _ (by omega), hs, e4, show st x.state = taken r n M from e5]
theorem Gives.move {s t : keccak.Stream} {f i} (h : Gives s f i) (m : ℕ) (hs : t.state = s.state) (h1 : t.rate = s.rate)
    (h2 : t.rounds = s.rounds) (hp : t.pos.val = s.pos.val + m) (hm : t.pos.val ≤ t.rate.val) : Gives t f (i + m) := by
  obtain ⟨hr, hn, -, Z, k, hf, e1, e2⟩ := h
  exact ⟨h1 ▸ hr, h2 ▸ hn, hm, Z, k, by rw [h1, h2]; exact hf, by rw [hs, h2]; exact e1, by rw [h1]; omega⟩
theorem Gives.next {s t : keccak.Stream} {f i} (h : Gives s f i) (hp : s.pos = s.rate)
    (hs : st t.state = keccakP s.rounds.val (st s.state)) (h1 : t.rate = s.rate) (h2 : t.rounds = s.rounds)
    (h0 : t.pos.val = 0) : Gives t f i := by
  obtain ⟨hr, hn, -, Z, k, hf, e1, e2⟩ := h
  refine ⟨h1 ▸ hr, h2 ▸ hn, by omega, Z, k + 1, by rw [h1, h2]; exact hf, ?_, ?_⟩
  · rw [hs, e1, h2, Function.iterate_succ_apply']
  · rw [e2, h1, h0, hp, Nat.mul_succ, Nat.add_zero]
end Refine.Mldsa.Sponge

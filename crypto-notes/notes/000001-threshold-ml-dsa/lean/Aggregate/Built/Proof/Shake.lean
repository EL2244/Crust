import Aggregate.Circuit.Proof.Shake.Bytes
import Fips204.Proof.Base
open Aggregate.Circuit Aggregate.Circuit.Rounds.Zerocheck

/-! # The two definitions of SHAKE256 agree -/

namespace Aggregate.Built.Hash
open Fips204 Fips204.Keccak Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Shake

/-- The state by its bits. -/
def bitsOf (A : State) : St := fun x y z => (lane A (x.val + 5 * y.val)).getLsbD z.val

theorem lane_cells (f : ℕ → ℕ → Lane) (x y : Fin 5) : lane (cells f) (x.val + 5 * y.val) = f x y := by
  have hx := x.2; have hy := y.2
  have h : x.val + 5 * y.val < 25 := by omega
  simp only [lane, cells, Vector.getElem?_eq_getElem h, Vector.getElem_ofFn, Option.getD_some]
  congr 1 <;> omega

theorem cell_eq (A : State) (a b : ℕ) (x y : Fin 5) (hx : a % 5 = x) (hy : b % 5 = y) (z : Fin 64) :
    (cell A a b).getLsbD z = bitsOf A x y z := by
  rw [cell, hx, hy, bitsOf]

theorem rotate (w : Lane) (r : ℕ) (o : Fin 64) (h : r = o.val) (z : Fin 64) :
    (w.rotateLeft r).getLsbD z = w.getLsbD (z - o).val := by
  subst h
  have hz := z.2; have ho := o.2
  rw [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt ho, Fin.sub_def]
  by_cases c : z.val < o.val
  · simp only [c, if_true]; congr 1; omega
  · simp only [c, if_false, hz, decide_true, Bool.true_and]; congr 1; omega

theorem parity_eq (A : State) (a : ℕ) (x : Fin 5) (hx : a % 5 = x) (z : Fin 64) :
    (parity A a).getLsbD z = colPar (bitsOf A) x z := by
  simp only [parity, BitVec.getLsbD_xor, colPar, Bool.xor_assoc]
  rw [cell_eq A a 0 x 0 hx rfl, cell_eq A a 1 x 1 hx rfl, cell_eq A a 2 x 2 hx rfl, cell_eq A a 3 x 3 hx rfl,
    cell_eq A a 4 x 4 hx rfl]

theorem theta_eq (A : State) : bitsOf (Keccak.theta A) = Zerocheck.theta (bitsOf A) := by
  funext x y z
  rw [bitsOf, Keccak.theta, lane_cells, BitVec.getLsbD_xor, BitVec.getLsbD_xor, rotate _ 1 1 rfl,
    cell_eq A x y x y (Nat.mod_eq_of_lt x.2) (Nat.mod_eq_of_lt y.2),
    parity_eq A (x + 4) (x - 1) (by fin_cases x <;> rfl), parity_eq A (x + 1) (x + 1) (by fin_cases x <;> rfl),
    Zerocheck.theta]

theorem offsets : ∀ x y : Fin 5, offset x y = (rhoOff y x).val := by decide +kernel

theorem rho_eq (A : State) : bitsOf (Keccak.rho A) = Zerocheck.rho (bitsOf A) := by
  funext x y z
  rw [bitsOf, Keccak.rho, lane_cells, rotate _ _ _ (offsets x y),
    cell_eq A x y x y (Nat.mod_eq_of_lt x.2) (Nat.mod_eq_of_lt y.2), Zerocheck.rho]

theorem pi_eq (A : State) : bitsOf (pi A) = piStep (bitsOf A) := by
  funext x y z
  rw [bitsOf, pi, lane_cells, cell_eq A _ x (x + 3 * y) x (by fin_cases x <;> fin_cases y <;> rfl) (Nat.mod_eq_of_lt x.2),
    piStep]

theorem chi_eq (A : State) : bitsOf (chi A) = chiStep (bitsOf A) := by
  funext x y z
  have hy := Nat.mod_eq_of_lt y.2
  rw [bitsOf, chi, lane_cells, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    cell_eq A x y x y (Nat.mod_eq_of_lt x.2) hy, cell_eq A (x + 1) y (x + 1) y (by fin_cases x <;> rfl) hy,
    cell_eq A (x + 2) y (x + 2) y (by fin_cases x <;> rfl) hy]
  simp [chiStep]

theorem iota_eq (c : Lane) (A : State) : bitsOf (Keccak.iota c A) = Zerocheck.iota c (bitsOf A) := by
  funext x y z
  have hx := x.2; have hy := y.2
  have h : x.val + 5 * y.val < 25 := by omega
  simp only [bitsOf, Keccak.iota, lane, Vector.getElem?_eq_getElem h, Option.getD_some, Vector.getElem_set, Zerocheck.iota, rcBit]
  by_cases e : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := e
    simp
  · rw [if_neg (by intro h0; exact e ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩)]
    simp [e]

theorem constants : (List.range 24).map constant = RC := by decide +kernel

theorem keccakF_eq (A : State) : bitsOf (Keccak.keccakF A) = Zerocheck.keccakF (bitsOf A) := by
  rw [Keccak.keccakF, constants, Zerocheck.keccakF]
  generalize RC = l
  induction l generalizing A with
  | nil => rfl
  | cons c l ih => rw [List.foldl_cons, List.foldl_cons, ih, Keccak.round, iota_eq, chi_eq, pi_eq, rho_eq, theta_eq]; rfl

theorem xorByte_bit (A : State) (i : ℕ) (b : Fin 256) (l : ℕ) (hl : l < 25) (z : Fin 64) :
    (lane (xorByte A i b) l).getLsbD z =
      ((lane A l).getLsbD z ^^ (decide (i = 8 * l + z.val / 8) && b.val.testBit (z.val % 8))) := by
  have hz := z.2
  simp only [xorByte, lane, Vector.getElem?_eq_getElem hl, Option.getD_some, Vector.getElem_setIfInBounds]
  split_ifs with e
  · subst e
    simp only [Vector.getElem?_eq_getElem hl, Option.getD_some, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, hz, decide_true, Bool.true_and]
    congr 1
    by_cases c : i = 8 * (i / 8) + z.val / 8
    · rw [show z.val - 8 * (i % 8) = z.val % 8 by omega]
      simp [show ¬ z.val < 8 * (i % 8) by omega, show z.val % 8 < 64 by omega, ← c]
    · rw [decide_eq_false c, Bool.false_and]
      by_cases d : z.val < 8 * (i % 8)
      · simp [d]
      · have : b.val.testBit (z.val - 8 * (i % 8)) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le b.2 (by
            rw [show (256 : ℕ) = 2 ^ 8 from rfl]; exact Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [this]
  · rw [decide_eq_false (by omega)]; simp

theorem xorFrom_bit (P : Bytes) (k : ℕ) (A : State) (l : ℕ) (hl : l < 25) (z : Fin 64) :
    (lane ((P.zipIdx k).foldl (fun A x => xorByte A x.2 x.1) A) l).getLsbD z =
      ((lane A l).getLsbD z ^^ (decide (k ≤ 8 * l + z.val / 8) &&
        (P.getD (8 * l + z.val / 8 - k) 0).val.testBit (z.val % 8))) := by
  induction P generalizing k A with
  | nil => simp
  | cons b P ih =>
    rw [List.zipIdx_cons, List.foldl_cons, ih, xorByte_bit A k b l hl, Bool.xor_assoc]
    congr 1
    rcases lt_trichotomy k (8 * l + z.val / 8) with c | c | c
    · rw [show 8 * l + z.val / 8 - k = (8 * l + z.val / 8 - (k + 1)) + 1 by omega, List.getD_cons_succ]
      simp [c.ne, c.le, show k + 1 ≤ 8 * l + z.val / 8 from c]
    · rw [← c]; simp
    · simp [c.ne', show ¬ k ≤ 8 * l + z.val / 8 by omega, show ¬ k + 1 ≤ 8 * l + z.val / 8 by omega]

theorem pad_eq (m : Bytes) : pad 136 0x1F m = padBytes m := by
  have hr : m.length % 136 < 136 := Nat.mod_lt _ (by norm_num)
  have hl : (pad 136 0x1F m).length = 136 * nBlocks m := by
    simp only [pad, nBlocks]
    split_ifs <;> simp <;> omega
  refine list_ext_getD 0 (by rw [hl, padBytes_length]) fun p h1 => ?_
  rw [hl] at h1
  have e : (padBytes m).getD p 0 = Fin.ofNat 256 (padByte m p) := by
    simp only [padBytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h1, Option.map_some,
      Option.getD_some]
  rw [e, padByte, pad]
  unfold nBlocks at *
  by_cases c : p < m.length
  · rw [List.getD_append _ _ _ _ c, if_pos c, if_neg (by omega)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by omega), if_neg c]
    by_cases n1 : 136 - m.length % 136 = 1
    · rw [if_pos n1, if_pos (by omega), if_pos (by omega), show p - m.length = 0 by omega]
      rfl
    · rw [if_neg n1]
      by_cases e : p = m.length
      · rw [if_pos e, if_neg (by omega), show p - m.length = 0 by omega]
        rfl
      · rw [if_neg e, show p - m.length = (p - m.length - 1) + 1 by omega, List.cons_append, List.getD_cons_succ]
        by_cases f : p + 1 = 136 * (m.length / 136 + 1)
        · rw [if_pos f, List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate,
            show p - m.length - 1 - (136 - m.length % 136 - 2) = 0 by omega]
          rfl
        · rw [if_neg f, List.getD_append _ _ _ _ (by simp; omega), List.getD_replicate _ (by omega)]
          rfl

theorem absorb_bits (m : Bytes) : bitsOf (Keccak.absorb 136 (pad 136 0x1F m)) = absorbLanes (padLanes m) := by
  rw [pad_eq, Keccak.absorb, padBytes_length, Nat.mul_div_cancel_left _ (by norm_num), absorbLanes, padLanes, List.foldl_map]
  have z0 : bitsOf (Vector.replicate 25 0) = zeroSt := by
    funext x y z
    have hx := x.2; have hy := y.2
    simp [bitsOf, lane, zeroSt, show x.val + 5 * y.val < 25 by omega]
  rw [← z0]
  generalize (Vector.replicate 25 0 : State) = A
  generalize List.range (nBlocks m) = l
  induction l generalizing A with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, keccakF_eq, absorbBlock]
    congr 2
    funext x y z
    have hx := x.2; have hy := y.2; have hz := z.2
    rw [bitsOf, xorBlock, xorFrom_bit _ 0 A _ (by omega)]
    congr 1
    simp only [Nat.zero_le, decide_true, Bool.true_and, Nat.sub_zero, part]
    split_ifs with c
    · rw [laneOf_getLsbD _ _ _ hz, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        List.getD_eq_getElem?_getD]
      congr 4; omega
    · rw [List.getD_eq_default _ _ (by rw [List.length_take]; omega)]; simp

theorem out_eq (k : ℕ) (A : State) (i : ℕ) (hi : i < 136 * k) :
    (outBlocks k (bitsOf A)).getD i 0 = readByte (Keccak.keccakF^[i / 136] A) (i % 136) := by
  induction k generalizing A i with
  | zero => omega
  | succ k ih =>
    have hl : (Compact.lanesBytes (stLanes (bitsOf A)) 17).length = 136 := by
      have := outBlocks_length 1 (bitsOf A)
      simpa [outBlocks] using this
    rw [outBlocks]
    by_cases c : i < 136
    · rw [List.getD_append _ _ _ _ (by omega), Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c, Function.iterate_zero, id]
      refine Fin.ext (Nat.eq_of_testBit_eq fun j => ?_)
      by_cases hj : j < 8
      · have h1 := bytesToBits_getD (Compact.lanesBytes (stLanes (bitsOf A)) 17) (8 * i + j)
        have h2 := bytesToBits_lanesBytes_getD (stLanes (bitsOf A)) 17 (8 * i + j)
        rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega] at h1
        rw [← h1, h2, if_pos (by omega), stLanes_getLsbD _ _ _ (by omega) (by omega), bitsOf, readByte, Fin.val_ofNat,
          show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
          ← BitVec.getLsbD, BitVec.getLsbD_ushiftRight]
        congr 2 <;> simp only <;> omega
      · have big : ∀ b : Fin 256, b.val.testBit j = false := fun b =>
          Nat.testBit_lt_two_pow (lt_of_lt_of_le b.2 (by
            rw [show (256 : ℕ) = 2 ^ 8 from rfl]; exact Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [big, big]
    · rw [List.getD_append_right _ _ _ _ (by omega), hl, ← keccakF_eq, ih _ _ (by omega),
        show i / 136 = (i - 136) / 136 + 1 by omega, show i % 136 = (i - 136) % 136 by omega, Function.iterate_succ_apply]

/-- SHAKE256 on bit strings, at a string of whole bytes, is the function H of Fips204.real. -/
theorem shake_eq (m : Bytes) (n : ℕ) : Shake.shake256 (Circuit.bytesToBits m) n = real.h m n := by
  rw [shake256_bytes, shakeLanes, ← absorb_bits]
  have hk : n ≤ 136 * (n / 136 + 1) := by omega
  refine List.ext_getElem (by rw [List.length_take, outBlocks_length, h_length]; omega) fun i h1 h2 => ?_
  rw [h_length] at h2
  rw [List.getElem_take, ← List.getD_eq_getElem _ 0, out_eq _ _ _ (by omega)]
  simp only [Xof.h, List.getElem_ofFn, _root_.Fips204.real, Keccak.shake256, Keccak.sponge]

end Aggregate.Built.Hash

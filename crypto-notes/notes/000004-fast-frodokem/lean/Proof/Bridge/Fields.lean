import Isa.Run

/-! # Fields of words -/

namespace FrodoAsm.Bridge

open Isa Isa.Core

variable {a b k m n p i j : Nat}

theorem field_field (x : BitVec m) (h : j + p ≤ n) :
    (x.extractLsb' i n).extractLsb' j p = x.extractLsb' (i + j) p := by
  ext q hq
  simp [← BitVec.getLsbD_eq_getElem, hq, show j + q < n by omega, Nat.add_assoc]

theorem field_low (x : BitVec a) (y : BitVec b) (h : i + n ≤ b) :
    (x ++ y).extractLsb' i n = y.extractLsb' i n := by
  ext q hq
  simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, show i + q < b by omega]

theorem field_high (x : BitVec a) (y : BitVec b) (h : b ≤ i) :
    (x ++ y).extractLsb' i n = x.extractLsb' (i - b) n := by
  ext q hq
  simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, show ¬ i + q < b by omega,
    show i + q - b = i - b + q by omega]

theorem field_zx (x : BitVec m) (h : i + n ≤ k) :
    (x.setWidth k).extractLsb' i n = x.extractLsb' i n := by
  ext q hq
  simp [← BitVec.getLsbD_eq_getElem, hq, show i + q < k by omega]

theorem field_above (x : BitVec m) (h : m ≤ i) : x.extractLsb' i n = 0#n := by
  ext q hq
  simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_of_ge x (i + q) (by omega)]

theorem zx_field (x : BitVec m) (h : k ≤ n) : (x.extractLsb' i n).setWidth k = x.extractLsb' i k := by
  ext q hq
  simp [← BitVec.getLsbD_eq_getElem, hq, show q < n by omega]

theorem zx_eq_field (x : BitVec m) : x.setWidth k = x.extractLsb' 0 k := by
  ext q hq
  simp [← BitVec.getLsbD_eq_getElem, hq]

theorem zx_zx (x : BitVec m) (h : k ≤ n) : (x.setWidth n).setWidth k = x.setWidth k := by
  ext q hq
  simp [← BitVec.getLsbD_eq_getElem, hq, show q < n by omega]

theorem ext_eq (x : W) (lo len : Nat) : x.ext lo len = (x.extractLsb' lo len).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [W.ext]

end FrodoAsm.Bridge

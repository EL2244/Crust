import Proof.Bridge.Fields
import Proof.Model.X86.WideOps

/-! # Elements of vectors, and operations on elements in words of 64 bits -/

namespace FrodoAsm.Bridge

open Isa FrodoAsm.X86

/-! ## Elements of the functions of lanes of the working model -/

section
variable {w v N M q : Nat} (f : BitVec w → BitVec w → BitVec w) (g : BitVec w → BitVec v) (x y : BitVec N)

theorem el_both2 (hN : 2 * w ≤ N) (h : q < 2) : (both2 f x y).extractLsb' (w * q) w =
    f (x.extractLsb' (w * q) w) (y.extractLsb' (w * q) w) := by
  simpa [both2] using bits_at_of_lanes 2 (fun j => f (bits_at x (w * j) w) (bits_at y (w * j) w)) hN q h

theorem el_both4 (hN : 4 * w ≤ N) (h : q < 4) : (both4 f x y).extractLsb' (w * q) w =
    f (x.extractLsb' (w * q) w) (y.extractLsb' (w * q) w) := by
  simpa [both4] using bits_at_of_lanes 4 (fun j => f (bits_at x (w * j) w) (bits_at y (w * j) w)) hN q h

theorem el_both8 (hN : 8 * w ≤ N) (h : q < 8) : (both8 f x y).extractLsb' (w * q) w =
    f (x.extractLsb' (w * q) w) (y.extractLsb' (w * q) w) := by
  simpa [both8] using bits_at_of_lanes 8 (fun j => f (bits_at x (w * j) w) (bits_at y (w * j) w)) hN q h

theorem el_each2 (hM : 2 * v ≤ M) (h : q < 2) :
    (each2 g x : BitVec M).extractLsb' (v * q) v = g (x.extractLsb' (w * q) w) := by
  simpa [each2] using bits_at_of_lanes 2 (fun j => g (bits_at x (w * j) w)) hM q h

theorem el_each4 (hM : 4 * v ≤ M) (h : q < 4) :
    (each4 g x : BitVec M).extractLsb' (v * q) v = g (x.extractLsb' (w * q) w) := by
  simpa [each4] using bits_at_of_lanes 4 (fun j => g (bits_at x (w * j) w)) hM q h

theorem el_each8 (hM : 8 * v ≤ M) (h : q < 8) :
    (each8 g x : BitVec M).extractLsb' (v * q) v = g (x.extractLsb' (w * q) w) := by
  simpa [each8] using bits_at_of_lanes 8 (fun j => g (bits_at x (w * j) w)) hM q h

theorem el_each16 (hM : 16 * v ≤ M) (h : q < 16) :
    (each16 g x : BitVec M).extractLsb' (v * q) v = g (x.extractLsb' (w * q) w) := by
  simpa [each16] using bits_at_of_lanes 16 (fun j => g (bits_at x (w * j) w)) hM q h

end

theorem zlane_eq (x : BitVec 512) (l : Nat) : zlane x l = x.extractLsb' (128 * l) 128 :=
  BitVec.setWidth_eq _

/-- A field inside one lane of a word made of lanes. -/
theorem field_lanes {v M k p w : Nat} (f : Nat → BitVec v) (hw : p % v + w ≤ v) (hk : p / v < k)
    (hM : p + w ≤ M) :
    (of_lanes k f : BitVec M).extractLsb' p w = (f (p / v)).extractLsb' (p % v) w := by
  simpa using bits_at_of_lanes_inside (r := w) k f p w hw hk hM

theorem field_replicate {m n i k : Nat} (x : BitVec m) (h : i % m + k ≤ m) (hn : i + k ≤ n) :
    (replicate_to x : BitVec n).extractLsb' i k = x.extractLsb' (i % m) k := by
  apply BitVec.eq_of_getLsbD_eq
  intro q hq
  simp only [BitVec.getLsbD_extractLsb', getLsbD_replicate_to, show i + q < n by omega,
    decide_true, Bool.true_and]
  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem field_insert {m n p l i k : Nat} (x : BitVec n) (y : BitVec m) (hn : i + k ≤ n)
    (h : i + k ≤ p ∨ p + l ≤ i ∨ p ≤ i ∧ i + k ≤ p + l) :
    (put_bits x p l y : BitVec n).extractLsb' i k =
      if p ≤ i ∧ i < p + l then y.extractLsb' (i - p) k else x.extractLsb' i k := by
  apply BitVec.eq_of_getLsbD_eq
  intro q hq
  simp only [getLsbD_put_bits, apply_ite (BitVec.getLsbD · q), BitVec.getLsbD_extractLsb', hq,
    show i + q < n by omega, decide_true, Bool.true_and]
  repeat' split
  all_goals first | omega | rfl | (congr 1; omega)

theorem lane_lanes128 (f : BitVec 128 → BitVec 128 → BitVec 128) {n l : Nat} (x y : BitVec n)
    (hn : n = 128 ∨ n = 256 ∨ n = 512) (h : 128 * l < n) :
    (lanes128 f x y).extractLsb' (128 * l) 128 =
      f (x.extractLsb' (128 * l) 128) (y.extractLsb' (128 * l) 128) := by
  rcases hn with rfl | rfl | rfl
  · obtain rfl : l = 0 := by omega
    simp [lanes128]
  · exact el_both2 f x y (by decide) (by omega)
  · exact el_both4 f x y (by decide) (by omega)

/-- An element of a vector is an element of one of its lanes of 128 bits. -/
theorem el_of_lane {n w k : Nat} (x : BitVec n) (hk : 128 = w * k) (q : Nat) :
    x.extractLsb' (w * q) w = (x.extractLsb' (128 * (q / k)) 128).extractLsb' (w * (q % k)) w := by
  have hpos : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  have : w * (q % k) + w ≤ w * k := Nat.mul_succ w _ ▸ Nat.mul_le_mul_left w (Nat.mod_lt q hpos)
  rw [field_field _ (by omega), hk, Nat.mul_assoc, ← Nat.mul_add, Nat.div_add_mod]

/-! ## Lanes of the shared model from elements -/

section
open Isa.Core Isa.X86.Vec
variable {sym : Sym → W} {nx : W} {reg : Loc → W} {ld : Nat → W}

theorem getLsbD_orAll (l : List E) (k : Nat) : ((orAll l).eval sym nx reg ld).getLsbD k =
    l.any fun x => (x.eval sym nx reg ld).getLsbD k := by
  fun_induction orAll l with
  | case1 => simp [zero, E.c, E.eval, Src.eval]
  | case2 => simp
  | case3 e r _ ih => rw [List.any_cons, ← ih]; exact BitVec.getLsbD_or

theorem pack_eval {n w l : Nat} {f : Nat → E} {R : BitVec n} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (h : ∀ j < n / w, ((f j).eval sym nx reg ld).setWidth w = R.extractLsb' (w * j) w)
    (hl : l < n / 64) : (pack w f l).eval sym nx reg ld = R.extractLsb' (64 * l) 64 := by
  have e (x : E) (w s k) (hs : s < 64) (hk : k < 64) : (((x.ext 0 w).shl s).eval sym nx reg ld).getLsbD k =
      (decide (s ≤ k) && ((x.eval sym nx reg ld).setWidth w).getLsbD (k - s)) := by
    simp [-BitVec.getLsbD_eq_getElem, E.shl, E.ext, E.op1, E.op2, E.nat, E.eval, Src.eval, Op.eval,
      ext_eq, Nat.mod_eq_of_lt (show s < 18446744073709551616 by omega), hs, hk,
      show k - s < 64 by omega, ← decide_not]
  have main (hne : w ≠ 64)
      (fit : ∀ t, t < 64 / w → l * (64 / w) + t < n / w ∧ w * (l * (64 / w) + t) = 64 * l + t * w ∧ t * w < 64)
      (cover : ∀ k < 64, ∃ t, t < 64 / w ∧ t * w ≤ k ∧ k - t * w < w) :
      (pack w f l).eval sym nx reg ld = R.extractLsb' (64 * l) 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [pack, ite_eq_right hne, getLsbD_orAll, List.any_map, Bool.eq_iff_iff, List.any_eq_true]
    have b (t) (ht : t < 64 / w) : ((((f (l * (64 / w) + t)).ext 0 w).shl (t * w)).eval sym nx reg ld).getLsbD k =
        (decide (t * w ≤ k) && (decide (k - t * w < w) && R.getLsbD (64 * l + t * w + (k - t * w)))) := by
      rw [e _ _ _ _ (fit t ht).2.2 hk, h _ (fit t ht).1, (fit t ht).2.1, BitVec.getLsbD_extractLsb']
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hk, Bool.true_and]
    constructor
    · rintro ⟨t, ht, q⟩
      simp only [Function.comp, b t (List.mem_range.1 ht), Bool.and_eq_true, decide_eq_true_eq] at q
      rw [← q.2.2]; congr 1; omega
    · intro q
      obtain ⟨t, ht, a, c⟩ := cover k hk
      refine ⟨t, List.mem_range.2 ht, ?_⟩
      simp only [Function.comp, b t ht, a, c, decide_true, Bool.true_and]
      rw [← q]; congr 1; omega
  rcases hw with rfl | rfl | rfl | rfl
  · exact main (by decide) (fun t _ => by omega) fun k _ => ⟨k / 8, by omega⟩
  · exact main (by decide) (fun t _ => by omega) fun k _ => ⟨k / 16, by omega⟩
  · exact main (by decide) (fun t _ => by omega) fun k _ => ⟨k / 32, by omega⟩
  · exact (BitVec.setWidth_eq _).symm.trans (h l hl)

end

/-! ## Operations on elements -/

section
variable {w : Nat} (hw : w ≤ 64) (a b : BitVec w) (c : W)
include hw

theorem back : (a.setWidth 64).setWidth w = a := by rw [zx_zx _ hw, BitVec.setWidth_eq]

theorem add_el : (Op.eval .add (a.setWidth 64) (b.setWidth 64) c).setWidth w = a + b := by
  rw [Op.eval, BitVec.setWidth_add _ _ hw, back hw, back hw]

theorem mul_el : (Op.eval .mul (a.setWidth 64) (b.setWidth 64) c).setWidth w = a * b := by
  rw [Op.eval, BitVec.setWidth_mul _ _ hw, back hw, back hw]

theorem sub_el : (Op.eval .sub (a.setWidth 64) (b.setWidth 64) c).setWidth w = a - b := by
  rw [BitVec.eq_sub_iff_add_eq, ← back hw b, ← BitVec.setWidth_add _ _ hw, back hw, Op.eval,
    BitVec.sub_add_cancel, back hw]

theorem shl_el (k : W) : (Op.eval .shl (a.setWidth 64) k c).setWidth w = a <<< k.toNat := by
  rw [Op.eval]
  split
  · rw [BitVec.setWidth_shiftLeft_of_le hw, back hw]
  · rw [BitVec.shiftLeft_eq_zero (by omega)]; simp

theorem shr_el (k : W) : (Op.eval .shr (a.setWidth 64) k c).setWidth w = a >>> k.toNat := by
  rw [Op.eval]
  split
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h : k.toNat + i < 64 <;> simp [hi, h, show ¬ k.toNat + i < 64 → w ≤ k.toNat + i by omega]
  · rw [BitVec.ushiftRight_eq_zero (by omega)]; simp

theorem sext_el (d : W) : Op.eval (.sext w) (a.setWidth 64) c d = a.signExtend 64 := by
  have : (a.setWidth 64).toNat % 2 ^ w = a.toNat := by
    rw [← BitVec.toNat_setWidth, back hw]
  simp only [Op.eval, W.sval, this, BitVec.signExtend, BitVec.toInt_eq_toNat_cond]

theorem sar_el (k : W) : (Op.eval .sar (a.signExtend 64) k c).setWidth w = a.sshiftRight k.toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Op.eval, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend,
    BitVec.msb_signExtend, hi, decide_true, Bool.true_and]
  have m : a.getLsbD (w - 1) = a.msb := (BitVec.msb_eq_getLsbD_last a).symm
  grind

theorem gt_el (d : W) : (Op.eval .sub 0 (Op.eval .lts (b.signExtend 64) (a.signExtend 64) c) d).setWidth w =
    if a.toInt > b.toInt then BitVec.allOnes w else 0 := by
  simp only [Op.eval, BitVec.toInt_signExtend_of_le hw, W.ofBool, decide_eq_true_eq]
  split
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [show (0 - 1 : W) = BitVec.allOnes 64 by decide]
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, show i < 64 by omega, decide_true, Bool.and_self]
  · simp

end

theorem madd_el (a b : BitVec 32) :
    ((a.extractLsb' 0 16).signExtend 64 * (b.extractLsb' 0 16).signExtend 64 +
      (a.extractLsb' 16 16).signExtend 64 * (b.extractLsb' 16 16).signExtend 64).setWidth 32 = madd32 a b := by
  have s (u : BitVec 16) : (u.signExtend 64).setWidth 32 = u.signExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [-BitVec.getLsbD_eq_getElem, BitVec.getLsbD_signExtend, hi, show i < 64 by omega]
  simp only [BitVec.setWidth_add _ _ (show 32 ≤ 64 by decide),
    BitVec.setWidth_mul _ _ (show 32 ≤ 64 by decide), s, madd32, bits_at, BitVec.setWidth_eq]

theorem tern_bit (imm : BitVec 8) (x y z : W) (i : Nat) (hi : i < 64) :
    (Op.eval (.tern imm.toNat) x y z).getLsbD i =
      imm.getLsbD (4 * (x.getLsbD i).toNat + 2 * (y.getLsbD i).toNat + (z.getLsbD i).toNat) := by
  have t (k m) : (ternBit imm.toNat k m).getLsbD i = (imm.getLsbD k && m.getLsbD i) := by
    rw [ternBit, BitVec.testBit_toNat]; cases imm.getLsbD k <;> simp
  simp only [Op.eval, BitVec.getLsbD_or, t, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> simp [-BitVec.getLsbD_eq_getElem]

end FrodoAsm.Bridge

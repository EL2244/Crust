import Common.Standard
import Forms.MlDsaMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.Eqns
/-! # Closed forms of the rounding functions and encodings of FIPS 204 -/
namespace Common.Standard
open Standards Standards.Fips204 Agree.MlDsa

theorem modpm_eq (m : ℤ) (α : ℕ) [NeZero α] : m mod± α = modpm m α := by
  have := Int.emod_nonneg m (b := α) (by simpa using NeZero.ne α)
  simp only [modpm, modPM, val_mod]
  split_ifs <;> omega

theorem val_mod_q (r : Fq) : ((Fin.val r mod Fips204.q).val : ℤ) = r.val := by
  have := Fin.isLt r; simp only [val_mod, Fips204.q] at *; change _ = ((Fin.val r : ℕ) : ℤ); omega

theorem power2Round_eq (r : Fq) : Power2Round r = ((r.val - modpm r.val 8192) / 8192, modpm r.val 8192) := by
  simp only [Power2Round, val_mod_q, modpm_eq]; rfl

section
variable (P : ParameterSet) (h : P.γ₂ = (Common.q - 1) / 32)
include h

theorem decompose_eq (r : Fq) : Decompose r = let r0 := modpm r.val 523776
    if r.val - r0 = Common.q - 1 then (0, r0 - 1) else ((r.val - r0) / 523776, r0) := by
  simp only [Decompose, val_mod_q, modpm_eq, h]; rfl

theorem useHint_eq (b : Bool) (r : Fq) : (UseHint b r : ZMod 16) = let d := Decompose r
    if b then (if 0 < d.2 then (d.1 : ZMod 16) + 1 else d.1 - 1) else d.1 := by
  have e (x : ℤ) : (((x mod ((Fips204.q - 1) / (2 * γ₂))).val : ℤ) : ZMod 16) = x := by
    rw [val_mod, h, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]; exact ZMod.intCast_mod x 16
  simp only [UseHint]
  cases b
  · simp
  · by_cases c : 0 < (Decompose (P := P) r).2
    · rw [if_pos ⟨rfl, c⟩, e]; simp [c]
    · rw [if_neg fun x => c x.2, if_pos ⟨rfl, not_lt.1 c⟩, e]; simp [c]

omit h in
theorem highBits_eq (r : Fq) : HighBits r = UseHint false r := by simp [HighBits, UseHint]

theorem makeHint_eq (z r : Fq) :
    MakeHint z r = decide ((HighBits r : ZMod 16) ≠ (HighBits (r + z : Fq) : ZMod 16)) := by
  have a := HighBits_range (P := P) r; have b := HighBits_range (P := P) (r + z : Fq)
  rw [h] at a b
  change _ ∧ _ ≤ (15 : ℤ) at a b
  refine decide_eq_decide.2 (not_congr ⟨congrArg _, fun e => ?_⟩)
  have := (ZMod.intCast_eq_intCast_iff' _ _ 16).1 e
  change _ = HighBits (r + z : Fq)
  omega
end

theorem natOfBits_testBit (c x : ℕ) (hx : x < 2 ^ c) : natOfBitsLsb ((List.range c).map x.testBit) = x :=
  Nat.eq_of_testBit_eq fun i => by
    by_cases hi : i < c
    · simp [testBit_natOfBitsLsb, hi]
    · simp [testBit_natOfBitsLsb, hi, Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hi)))]

theorem getElem_bits (Y : Standards.Bytes) (k : ℕ) :
    (bitsOfBytesLsb Y)[k]?.getD false = (Y[k / 8]?.getD 0).toNat.testBit (k % 8) := by
  induction Y generalizing k with
  | nil => simp [bitsOfBytesLsb]
  | cons b Y ih =>
    rw [show bitsOfBytesLsb (b :: Y) = (bitsLsb b).toList ++ bitsOfBytesLsb Y from rfl, List.getElem?_append]
    split
    next c => simp at c; simp [c, show k / 8 = 0 by omega, show k % 8 = k by omega, BitVec.testBit_toNat]
    next c => simp at c; rw [ih]; simp [show k / 8 = (k - 8) / 8 + 1 by omega, show (k - 8) % 8 = k % 8 by omega]

/-- A string whose bits are those of values of `c` bits each lists the bytes of one number. -/
theorem pack_eq {n c : ℕ} (v : Fin n → ℕ) (hv : ∀ i, v i < 2 ^ c) (X : Standards.Bytes)
    (e : bitsOfBytesLsb X = (List.ofFn v).flatMap fun x => (List.range c).map x.testBit) :
    toBytes X = List.ofFn fun j : Fin (n * c / 8) => Fin.ofNat 256 ((∑ i, v i * 2 ^ (c * i)) / 256 ^ (j : ℕ)) := by
  have len {n} (v : Fin n → ℕ) : ((List.ofFn v).flatMap fun x => (List.range c).map x.testBit).length = c * n := by
    simp [List.length_flatMap, Function.comp_def, Nat.mul_comm]
  have sum {n} (v : Fin n → ℕ) (hv : ∀ i, v i < 2 ^ c) :
      natOfBitsLsb ((List.ofFn v).flatMap fun x => (List.range c).map x.testBit) = ∑ i, v i * 2 ^ (c * i) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.flatMap_append, natOfBitsLsb_append, len, ih _ fun i => hv _,
        Fin.sum_univ_castSucc, List.flatMap_singleton, natOfBits_testBit _ _ (hv _), Nat.mul_comm]; rfl
  have l := congrArg List.length e
  rw [len, length_bitsOfBytesLsb, Nat.mul_comm c] at l
  refine List.ext_getElem (by simp [toBytes]; omega) fun j hj _ => Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
  have hj : j < X.length := by simpa [toBytes] using hj
  simp only [toBytes, List.getElem_map, List.getElem_ofFn, Fin.val_ofNat, ← sum v hv, ← e]
  rw [show ∀ x : ℕ, x / 256 ^ j % 256 = x / 2 ^ (8 * j) % 2 ^ 8 from fun x => by rw [pow_mul]; rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, testBit_natOfBitsLsb,
    getElem_bits]
  by_cases hi : i < 8
  · simp [hi, hj, show (i + 8 * j) / 8 = j by omega, show (i + 8 * j) % 8 = i by omega]
  · rw [decide_eq_false hi, Bool.false_and]
    exact Nat.testBit_lt_two_pow (X[j].isLt.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hi)))

theorem ofFn_polys {S : Type} {n : ℕ} (v : Fin (n * 256) → S) :
    List.ofFn v = (List.finRange n).flatMap fun i => (polys v)[i].toList := by
  rw [List.ofFn_mul, List.flatMap_def, List.ofFn_eq_map]
  refine congrArg _ (List.map_congr_left fun i _ => List.ext_getElem (by rw [List.length_ofFn, Vector.length_toList]) fun j _ _ => ?_)
  simp only [polys, Fin.getElem_fin, Vector.getElem_ofFn, List.getElem_ofFn, Vector.getElem_toList]
  exact congrArg v (Fin.ext (by simp [finProdFinEquiv]; omega))

theorem packs_eq {n b : ℕ} (v : Fin (n * 256) → ℕ) (hv : ∀ i, v i < 2 ^ bitlen b)
    (w : ∀ i : Fin n, Within 0 b (polys fun c => (v c : ℤ))[i]) :
    toBytes (Vector.ofFn fun i => SimpleBitPack (polys fun c => (v c : ℤ))[i] b (w i)).flatten.toList =
      List.ofFn fun j : Fin (n * 256 * bitlen b / 8) =>
        Fin.ofNat 256 ((∑ i, v i * 2 ^ (bitlen b * i)) / 256 ^ (j : ℕ)) := by
  refine pack_eq v hv _ ?_
  rw [toList_flatten, bitsOfBytesLsb, List.flatMap_assoc, ofFn_polys, List.flatMap_assoc]
  refine List.flatMap_congr fun i _ => (bits_SimpleBitPack ..).trans ?_
  simp only [polys, Fin.getElem_fin, Vector.getElem_ofFn, Vector.toList_ofFn, List.ofFn_eq_map, List.flatMap_map,
    Int.toNat_natCast]

theorem pkEncode_eq (P : ParameterSet) (rho t1) : pkEncode P rho t1 = List.ofFn rho ++
    List.ofFn fun j : Fin (P.k * 256 * 10 / 8) => Fin.ofNat 256 ((∑ i, (t1 i).val * 2 ^ (10 * i.val)) / 256 ^ (j : ℕ)) := by
  rw [pkEncode, Seal.wrap_eq, Fips204.pkEncode, Vector.toList_cast, Vector.toList_append, toBytes, List.map_append]
  refine congrArg₂ HAppend.hAppend (by rw [Vector.toList_ofFn, List.map_ofFn]; rfl) ?_
  exact packs_eq (b := 1023) (fun c => (t1 c).val) (fun c => (t1 c).isLt) _

theorem w1Encode_eq (P : ParameterSet) (w1) (h : P.γ₂ = (Common.q - 1) / 32) : w1Encode P w1 h =
    List.ofFn fun j : Fin (P.k * 256 * 4 / 8) => Fin.ofNat 256 ((∑ i, (w1 i).val * 2 ^ (4 * i.val)) / 256 ^ (j : ℕ)) := by
  have four : bitlen ((Fips204.q - 1) / (2 * P.γ₂) - 1) = 4 := by rw [h]; decide +kernel
  rw [w1Encode, Seal.wrap_eq, Fips204.w1Encode, Vector.toList_cast]
  refine (packs_eq (fun c => (w1 c).val) (fun c => by rw [four]; exact (w1 c).val_lt) _).trans ?_
  rw [four]

end Common.Standard

-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.MakeB2`.
import Moulin.Proof.Signer.Whole.GadgetTry
import MoulinMajority.Adaptive.Static.Proof.Programs.BatchSemDefs
import MoulinMajority.Adaptive.Static.Proof.Programs.MakeVal
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {v : Dealt}

theorem testBit_numB (B : ℕ → ℕ → Bool) (i j n l : ℕ) (hl : l < n) : (numB B i j n).testBit l = B i (j + l) := by
  unfold numB
  rw [testBit_sum (fun l => (B i (j + l)).toNat) (fun l => Bool.toNat_le _) n l hl]
  cases B i (j + l) <;> rfl
theorem numB_lt (B : ℕ → ℕ → Bool) (i j n : ℕ) : numB B i j n < 2 ^ n := by
  unfold numB
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := Bool.toNat_le (B i (j + n))
    nlinarith [pow_pos (by norm_num : (0 : ℕ) < 2) n]
theorem less_B (x : Num Affine) {N k : ℕ} (hg : x.g ≤ 32) (hN : N < 4 ^ x.g) (hk : k < 4 ^ x.g)
    (hb : ∀ j < 2 * x.g, read v (x.bits j) = ((N.testBit j).toNat : Fp))
    (hp : ∀ i < x.g, read v (x.pairs i) = read v (x.bits (2 * i + 1)) * read v (x.bits (2 * i))) :
    ((roundV^[5] ((x.segments k).map (progEvalPair v))).headD 0).1 = if N < k then 1 else 0 := by
  rw [headD_lexLt _ (iterate_length 5 _ (by simp [Num.segments]; omega)), lexLt_iterate, segments_eval,
    ← lexLt_digits x.g N k hN hk]
  unfold Num.segments
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < x.g := by simpa using hi
  simp only
  rw [hp i hi', hb (2 * i) (by omega), hb (2 * i + 1) (by omega), onDigit_bits, onDigit_bits]
  congr 1 <;> split_ifs <;> rfl
theorem gn_val (B : ℕ → ℕ → Bool) (i : ℕ) (L : ℕ → Fp)
    (hL : ∀ u < 13, L u = if numB B i (46 * min u 11) 46 < th (Fin.ofNat 13 u) then 1 else 0) :
    ∑ u ∈ range 13, (2 : Fp) ^ (31 + min u 11) * L u + ∑ j ∈ range 124, (2 : Fp) ^ (j % 31) * ((B i (552 + j)).toNat : Fp) =
      ((coinB B i).gn : Fp) := by
  let L' : Fin 12 → Fin 13 → Fp := fun a k => if numB B i (46 * a.val) 46 % 2 ^ 46 < th k then 1 else 0
  have hw := Up.noise_weights L'
  have e1 : ∑ u ∈ range 13, (2 : Fp) ^ (31 + min u 11) * L u =
      ∑ k : Fin 13, (2 : Fp) ^ (31 + min k.val 11) • L' (.ofNat 12 (min k.val 11)) k := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hL k k.2, smul_eq_mul]
    have hm : (Fin.ofNat 12 (min k.val 11) : Fin 12).val = min k.val 11 :=
      Nat.mod_eq_of_lt (by have := min_le_right k.val 11; omega)
    have hk : (Fin.ofNat 13 k.val : Fin 13) = k := Fin.ext (Nat.mod_eq_of_lt k.2)
    simp only [L', hm, hk, Nat.mod_eq_of_lt (numB_lt B i (46 * min k.val 11) 46)]
  have e2 : ∑ j ∈ range 124, (2 : Fp) ^ (j % 31) * ((B i (552 + j)).toNat : Fp) =
      ∑ j : Fin 124, (2 : Fp) ^ (j.val % 31) * ((B i (552 + j.val)).toNat : Fp) := Finset.sum_range _
  rw [e1, e2, hw]
  unfold Coin.gn coinB
  push_cast
  rfl
end MoulinMajority.Adaptive.Prog

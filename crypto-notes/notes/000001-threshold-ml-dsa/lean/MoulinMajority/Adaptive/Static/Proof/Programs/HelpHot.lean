-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.HelpHot`.
import Moulin.Proof.Signer.Whole.GadgetHot
import MoulinMajority.Adaptive.Static.Proof.Programs.HelpHotJoin
import MoulinMajority.Adaptive.Static.Proof.Programs.LawBAgree
open Moulin Moulin.Proof.Nonce
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

def numOf (T : Finset (Fin 7)) : ℕ := ∑ i ∈ T, 2 ^ (i : ℕ)
theorem numOf_eq (T : Finset (Fin 7)) :
    numOf T = ∑ l ∈ range 7, 2 ^ l * (decide (∃ h : l < 7, (⟨l, h⟩ : Fin 7) ∈ T)).toNat := by
  unfold numOf
  rw [← Fin.sum_univ_eq_sum_range (fun l => 2 ^ l * (decide (∃ h : l < 7, (⟨l, h⟩ : Fin 7) ∈ T)).toNat) 7]
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ T)]
  rw [Finset.sum_eq_zero (s := univ.filter (· ∉ T)) fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi; simp [hi], add_zero]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_congr rfl fun i hi => by simp [hi]
theorem numOf_lt (T : Finset (Fin 7)) : numOf T < 128 := by
  rw [numOf_eq]; exact bitsum_lt _ 7
theorem testBit_numOf (T : Finset (Fin 7)) (k : ℕ) : (numOf T).testBit k = decide (∃ h : k < 7, (⟨k, h⟩ : Fin 7) ∈ T) := by
  by_cases hk : k < 7
  · exact (testBit_of_bitsum 7 _ _ (numOf_eq T).symm k hk).symm
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (numOf_lt T) (by
      calc 128 = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hk]
theorem bset_numOf (T : Finset (Fin 7)) : bset (numOf T) = T := by
  ext i; simp [bset, testBit_numOf]
theorem numOf_bset {s : ℕ} (hs : s < 128) : numOf (bset s) = s := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [testBit_numOf]
  by_cases hk : k < 7
  · simp [bset, hk]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (by
      calc 128 = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hk]
theorem pop_eq : ∀ (k x : ℕ), pop x k = ∑ i ∈ range k, (x.testBit i).toNat
  | 0, _ => rfl
  | k + 1, x => by
    rw [pop, pop_eq k (x / 2), sum_range_succ']
    simp only [Nat.testBit_succ, Nat.toNat_testBit, pow_zero, Nat.div_one]
    ring
theorem signed_bits (bb : Fin 7 → Fp) {j : ℕ} (hj : j < 128) :
    ∑ s ∈ range 128 with s &&& j = j, (-1 : Fp) ^ pop (s ^^^ j) 7 * prodB bb s =
      ∏ i, if i ∈ bset j then bb i else 1 - bb i := by
  rw [← Up.signed_sum (bset j) bb]
  have sub : ∀ s, s &&& j = j → bset j ⊆ bset s := fun s h i hi => by
    simp only [bset, mem_filter, mem_univ, true_and] at hi ⊢
    have := congrArg (fun n => n.testBit i) h
    simp only [Nat.testBit_land, hi, Bool.and_true] at this
    exact this
  refine Finset.sum_nbij' bset numOf (fun s hs => ?_) (fun T hT => ?_) (fun s hs => ?_) (fun T _ => bset_numOf T)
    (fun s hs => ?_)
  · simp only [mem_filter, mem_range, mem_univ, true_and] at hs ⊢
    exact sub s hs.2
  · simp only [mem_filter, mem_range, mem_univ, true_and] at hT ⊢
    refine ⟨numOf_lt T, Nat.eq_of_testBit_eq fun k => ?_⟩
    rw [Nat.testBit_land, testBit_numOf]
    by_cases hk : k < 7
    · by_cases hjk : j.testBit k
      · have : (⟨k, hk⟩ : Fin 7) ∈ T := hT (by simp [bset, hjk])
        simp [hk, this, hjk]
      · simp [hjk]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp
  · simp only [mem_filter, mem_range] at hs
    exact numOf_bset hs.1
  · simp only [mem_filter, mem_range] at hs
    rw [prodB, smul_eq_mul]
    congr 2
    have hsub := sub s hs.2
    have eset : bset s \ bset j = univ.filter fun i : Fin 7 => s.testBit i ∧ ¬ j.testBit i := by
      ext i; simp [bset]
    rw [pop_eq, ← Fin.sum_univ_eq_sum_range (fun i => ((s ^^^ j).testBit i).toNat) 7, eset, card_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.testBit_xor]
    by_cases hji : j.testBit i
    · have hsi : s.testBit i := by
        have := hsub (show i ∈ bset j by simp [bset, hji]); simpa [bset] using this
      simp [hji, hsi]
    · by_cases hsi : s.testBit i <;> simp [hji, hsi]
theorem prodB_pow (bb : Fin 7 → Fp) {i : ℕ} (hi : i < 7) : prodB bb (2 ^ i) = bb ⟨i, hi⟩ := by
  have e : bset (2 ^ i) = {⟨i, hi⟩} := by
    ext k; simp only [bset, mem_filter, mem_univ, true_and, mem_singleton, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · intro h; exact Fin.ext h.symm
    · intro h; rw [h]
  rw [prodB, e, prod_singleton]
theorem prodB_pair (bb : Fin 7 → Fp) (s : ℕ) (a c : Fin 7) (hac : a ≠ c) (e : bset s = {a, c}) :
    prodB bb s = bb a * bb c := by
  rw [prodB, e, prod_pair hac]
variable {v : Dealt}
theorem hot_bit (x : Num Affine) {N : ℕ} (hb : ∀ j < 44, read v (x.bits j) = ((N.testBit j).toNat : Fp)) {i : ℕ}
    (hi : i < 7) : read v (hotM x (2 ^ i)) = ((N.testBit (37 + i)).toNat : Fp) := by
  have h0 : 2 ^ i ≠ 0 := by positivity
  have hs : 2 ^ i ≠ 6 ∧ 2 ^ i ≠ 24 ∧ 2 ^ i ≠ 96 := by interval_cases i <;> norm_num
  simp only [hotM, if_neg h0, if_neg hs.1, if_neg hs.2.1, if_neg hs.2.2, Nat.log2_two_pow]
  exact hb _ (by omega)
theorem hot_val' (x : Num Affine) {N : ℕ} (hN : N < 2 ^ 44) (hg : x.g = 22)
    (hb : ∀ j < 44, read v (x.bits j) = ((N.testBit j).toNat : Fp))
    (hp : ∀ i < 22, read v (x.pairs i) = read v (x.bits (2 * i + 1)) * read v (x.bits (2 * i))) (j : ℕ) (hj : j < 120) :
    hotV (fun s => read v (hotM x s)) j = if N / 2 ^ 37 = j then 1 else 0 := by
  let bb : Fin 7 → Fp := fun i => ((N.testBit (37 + i)).toNat : Fp)
  have base : ∀ s, Q0 s → read v (hotM x s) = prodB bb s := by
    intro s hs
    simp only [Q0, List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show (1 : Affine) v = prodB bb 0
      rw [prodB, show bset 0 = ∅ by decide, prod_empty]; rfl
    · show read v (hotM x (2 ^ 0)) = prodB bb (2 ^ 0); rw [hot_bit x hb (by norm_num), prodB_pow bb (by norm_num)]
    · show read v (hotM x (2 ^ 1)) = prodB bb (2 ^ 1); rw [hot_bit x hb (by norm_num), prodB_pow bb (by norm_num)]
    · show read v (hotM x (2 ^ 2)) = prodB bb (2 ^ 2); rw [hot_bit x hb (by norm_num), prodB_pow bb (by norm_num)]
    · show read v (hotM x (2 ^ 3)) = prodB bb (2 ^ 3); rw [hot_bit x hb (by norm_num), prodB_pow bb (by norm_num)]
    · show read v (hotM x (2 ^ 4)) = prodB bb (2 ^ 4); rw [hot_bit x hb (by norm_num), prodB_pow bb (by norm_num)]
    · show read v (hotM x (2 ^ 5)) = prodB bb (2 ^ 5); rw [hot_bit x hb (by norm_num), prodB_pow bb (by norm_num)]
    · show read v (hotM x (2 ^ 6)) = prodB bb (2 ^ 6); rw [hot_bit x hb (by norm_num), prodB_pow bb (by norm_num)]
    · show read v (x.pairs 19) = prodB bb 6
      rw [hp 19 (by norm_num), hb _ (by norm_num), hb _ (by norm_num), prodB_pair bb 6 1 2 (by decide) (by decide)]
      show ((N.testBit 39).toNat : Fp) * ((N.testBit 38).toNat : Fp) = ((N.testBit 38).toNat : Fp) * ((N.testBit 39).toNat : Fp)
      ring
    · show read v (x.pairs 20) = prodB bb 24
      rw [hp 20 (by norm_num), hb _ (by norm_num), hb _ (by norm_num), prodB_pair bb 24 3 4 (by decide) (by decide)]
      show ((N.testBit 41).toNat : Fp) * ((N.testBit 40).toNat : Fp) = ((N.testBit 40).toNat : Fp) * ((N.testBit 41).toNat : Fp)
      ring
    · show read v (x.pairs 21) = prodB bb 96
      rw [hp 21 (by norm_num), hb _ (by norm_num), hb _ (by norm_num), prodB_pair bb 96 5 6 (by decide) (by decide)]
      show ((N.testBit 43).toNat : Fp) * ((N.testBit 42).toNat : Fp) = ((N.testBit 42).toNat : Fp) * ((N.testBit 43).toNat : Fp)
      ring
  have J1 := joinV_holds bb [(96, 24), (6, 1)] (fun s => read v (hotM x s)) Q0 stage1 base
  have J2 : ∀ s < 128, joinV [(120, 7)] (joinV [(96, 24), (6, 1)] fun s => read v (hotM x s)) s = prodB bb s :=
    fun s hs => joinV_holds bb _ _ Q1 stage2 (fun s h => J1 s h) s (covers s hs)
  unfold hotV
  rw [sum_congr rfl fun s hs => by rw [J2 s (by simp only [mem_filter, mem_range] at hs; exact hs.1)]]
  rw [signed_bits bb (by omega)]
  have hc := Up.cell_bits (n := N) (j := j) (by norm_num; omega) hj
  rw [← hc]
  refine prod_congr rfl fun i _ => ?_
  simp [bset, bb, Up.bitAt]
end MoulinMajority.Adaptive.Prog

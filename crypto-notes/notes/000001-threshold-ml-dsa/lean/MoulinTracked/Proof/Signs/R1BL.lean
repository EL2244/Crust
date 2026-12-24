import MoulinTracked.Proof.Signs.R1BA
import MoulinTracked.Proof.Signs.R1E

open MeasureTheory Finset Polynomial
open scoped BigOperators Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs.R1

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

lemma kind_BIG (n : ℕ) (hn : n < 670400) :
    BIG.kindN n = if n < 422512 then 0 else if n < 445897 then 1 else 2 := by
  have hd : BIG.type2 * BIG.plane - BIG.dropped = 446906 := by decide
  have hp : BIG.plane = 37249 := by decide
  have hdr : BIG.dropped = 82 := by decide
  have ht0 : BIG.type0 = 11 := rfl
  have ht2 : BIG.type2 = 12 := by decide
  have hc0 : BIG.c0 = 12773 := rfl
  have hc1 : BIG.c1 = 23385 := rfl
  have hc2 : BIG.c2 = 1009 := rfl
  unfold Prof.kindN Prof.dirOf
  rw [hd, hp, hdr]
  by_cases h1 : n < 446906
  · rw [if_pos h1]
    unfold Prof.kind
    rw [ht0, ht2, hp, hc0, hc1, hc2]
    dsimp only
    split_ifs <;> omega
  · rw [if_neg h1]
    unfold Prof.kind
    rw [ht0, ht2, hp, hc0, hc1, hc2]
    dsimp only
    split_ifs <;> omega

lemma sum_kind_BIG (f : ℕ → ℝ) :
    ∑ a : Fin BIG.H, f (BIG.kindN a) = 422512 * f 0 + 23385 * f 1 + 224503 * f 2 := by
  have hH : BIG.H = 670400 := rfl
  rw [Fin.sum_univ_eq_sum_range (fun n => f (BIG.kindN n)) BIG.H, hH]
  have hc : ∀ n ∈ range 670400, f (BIG.kindN n) =
      if n < 422512 then f 0 else if n < 445897 then f 1 else f 2 := fun n hn => by
    rw [kind_BIG n (mem_range.1 hn)]; split_ifs <;> rfl
  rw [sum_congr rfl hc, range_eq_Ico,
    ← sum_Ico_consecutive _ (Nat.zero_le 422512) (by norm_num : 422512 ≤ 670400),
    ← sum_Ico_consecutive _ (by norm_num : 422512 ≤ 445897) (by norm_num : 445897 ≤ 670400)]
  have s1 : ∑ n ∈ Ico 0 422512, (if n < 422512 then f 0 else if n < 445897 then f 1 else f 2) =
      ∑ n ∈ Ico 0 422512, f 0 := sum_congr rfl fun n hn => by rw [if_pos (mem_Ico.1 hn).2]
  have s2 : ∑ n ∈ Ico 422512 445897, (if n < 422512 then f 0 else if n < 445897 then f 1 else f 2) =
      ∑ n ∈ Ico 422512 445897, f 1 := sum_congr rfl fun n hn => by
    rw [mem_Ico] at hn; rw [if_neg (by omega), if_pos hn.2]
  have s3 : ∑ n ∈ Ico 445897 670400, (if n < 422512 then f 0 else if n < 445897 then f 1 else f 2) =
      ∑ n ∈ Ico 445897 670400, f 2 := sum_congr rfl fun n hn => by
    rw [mem_Ico] at hn; rw [if_neg (by omega), if_neg (by omega)]
  rw [s1, s2, s3]
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
  push_cast
  ring

theorem lineC_eq_one {ι Pt : Type} [Fintype ι] [DecidableEq ι] (G : Lines ι Pt 97) (ρ : ℝ) (a : ι)
    (hlow : G.low = 4) (hh : G.h = 1) (hσ : G.σt = √11391608) {τ : ℕ} (hτ : τ ≤ 2)
    (hw : ∀ x : Fin 97, G.w a x = weightOf τ x) (k : ℕ) (hk : k ≤ 12) :
    lineC G ρ a k = ρ ^ k / √(k ! : ℝ) * (eHeq τ k : ℝ) := by
  have hwf : G.w a = fun x : Fin 97 => weightOf τ x := funext hw
  have hS : ∀ i ≤ 12, (∑ ω : LCoin 97, G.tl a ω ^ i) =
      ((mLow.getD i 0 : ℤ) : ℝ) * (((mH τ).getD i 0 : ℤ) : ℝ) / (2 ^ 97 * 1 ^ i) := fun i hi => by
    rw [tl_pow_sum G a hlow (by rw [hh]; norm_num) i, hh, hwf,
      S1_eq_momVec (n := 98) 12 _ lowList (by rfl) low_get i hi,
      S1_eq_momVec (n := 98) 12 _ (highList τ) (by rfl) (high_get τ hτ) i hi,
      mLow_eq]
    congr 3
    unfold mH
    interval_cases τ <;> simp [mH0_eq, mH1_eq, mH2_eq]
  have lsum : ∀ (n : ℕ) (f : ℕ → ℚ), ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  have hσi : ∀ i, i % 2 = 0 → G.σt ^ i = (2 : ℝ) ^ i * (2847902 : ℝ) ^ (i / 2) := fun i hi => by
    obtain ⟨m, rfl⟩ : ∃ m, i = 2 * m := ⟨i / 2, by omega⟩
    rw [hσ, pow_mul, Real.sq_sqrt (by norm_num), show 2 * m / 2 = m by omega, pow_mul, ← mul_pow]
    norm_num
  unfold lineC h
  simp only [He_sum]
  unfold eHeq
  rw [lsum]
  push_cast
  rw [show (∑ ω : LCoin 97, (∑ i ∈ range (k + 1), (hc k i : ℝ) * (G.tl a ω / G.σt) ^ i) / √(k ! : ℝ)) /
      2 ^ 99 = (∑ i ∈ range (k + 1), ∑ ω : LCoin 97, (hc k i : ℝ) * (G.tl a ω / G.σt) ^ i) / √(k ! : ℝ) /
      2 ^ 99 by rw [← sum_div, sum_comm]]
  conv_lhs => rw [sum_div, sum_div, mul_sum]
  conv_rhs => rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hik : i ≤ 12 := by simp at hi; omega
  have e1 : ∑ ω : LCoin 97, (hc k i : ℝ) * (G.tl a ω / G.σt) ^ i =
      (hc k i : ℝ) / G.σt ^ i * ∑ ω : LCoin 97, G.tl a ω ^ i := by
    rw [mul_sum]; refine sum_congr rfl fun ω _ => ?_; rw [div_pow]; ring
  rw [e1, hS i hik]
  have hk0 : (0 : ℝ) < √(k ! : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos k)
  by_cases hp : i % 2 = 0
  · rw [if_pos hp, hσi i hp]
    unfold Etq
    push_cast
    field_simp
    simp only [one_pow, mul_one]
  · rw [if_neg hp, mLow_odd i hik (by omega)]
    simp

lemma BIG_sig : BIG.lines.σt = √2847902 := by simp [Prof.lines, BIG]

theorem dbarBIG_avg (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 12) :
    dbarP pBIG k = (∑ a : Fin BIG.H, lineC BIG.lines (√(165 / 166)) a k) / 670400 := by
  have e : ∀ a : Fin BIG.H, lineC BIG.lines (√(165 / 166)) a k =
      (fun τ => √(165 / 166 : ℝ) ^ k / √(k ! : ℝ) * (eHeq τ k : ℝ)) (BIG.kindN a) := fun a =>
    lineC_eq BIG.lines _ a rfl (by simp [Prof.lines, BIG]) BIG_sig (BIG_kind a) (fun x => rfl) k hk
  rw [sum_congr rfl fun a _ => e a, sum_kind_BIG (fun τ => √(165 / 166 : ℝ) ^ k / √(k ! : ℝ) * (eHeq τ k : ℝ))]
  unfold dbarP avgP pBIG
  rw [if_neg (by omega)]
  push_cast
  ring

end MoulinTracked.Proof.Signs.R1

import MoulinTracked.Proof.Lines35.LibR1BA
import MoulinTracked.Proof.Lines35.LibR1E

open MeasureTheory Finset Polynomial
open scoped BigOperators Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.R1

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

lemma kind_PRO (n : ℕ) (hn : n < 675840) :
    PRO.kindN n = if n < 407345 then 0 else if n < 407345 then 1 else 2 := by
  have hd : PRO.type2 * PRO.plane - PRO.dropped = 424667 := by decide
  have hp : PRO.plane = 19321 := by decide
  have hdr : PRO.dropped = 395 := by decide
  have ht0 : PRO.type0 = 21 := rfl
  have ht2 : PRO.type2 = 22 := by decide
  have hc0 : PRO.c0 = 1604 := rfl
  have hc1 : PRO.c1 = 0 := rfl
  have hc2 : PRO.c2 = 17322 := rfl
  unfold Prof.kindN Prof.dirOf
  rw [hd, hp, hdr]
  by_cases h1 : n < 424667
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

lemma sum_kind_PRO (f : ℕ → ℝ) :
    ∑ a : Fin PRO.H, f (PRO.kindN a) = 407345 * f 0 + 0 * f 1 + 268495 * f 2 := by
  have hH : PRO.H = 675840 := rfl
  rw [Fin.sum_univ_eq_sum_range (fun n => f (PRO.kindN n)) PRO.H, hH]
  have hc : ∀ n ∈ range 675840, f (PRO.kindN n) =
      if n < 407345 then f 0 else if n < 407345 then f 1 else f 2 := fun n hn => by
    rw [kind_PRO n (mem_range.1 hn)]; split_ifs <;> rfl
  rw [sum_congr rfl hc, range_eq_Ico,
    ← sum_Ico_consecutive _ (Nat.zero_le 407345) (by norm_num : 407345 ≤ 675840),
    ← sum_Ico_consecutive _ (by norm_num : 407345 ≤ 407345) (by norm_num : 407345 ≤ 675840)]
  have s1 : ∑ n ∈ Ico 0 407345, (if n < 407345 then f 0 else if n < 407345 then f 1 else f 2) =
      ∑ n ∈ Ico 0 407345, f 0 := sum_congr rfl fun n hn => by rw [if_pos (mem_Ico.1 hn).2]
  have s2 : ∑ n ∈ Ico 407345 407345, (if n < 407345 then f 0 else if n < 407345 then f 1 else f 2) =
      ∑ n ∈ Ico 407345 407345, f 1 := sum_congr rfl fun n hn => by
    rw [mem_Ico] at hn; rw [if_neg (by omega), if_pos hn.2]
  have s3 : ∑ n ∈ Ico 407345 675840, (if n < 407345 then f 0 else if n < 407345 then f 1 else f 2) =
      ∑ n ∈ Ico 407345 675840, f 2 := sum_congr rfl fun n hn => by
    rw [mem_Ico] at hn; rw [if_neg (by omega), if_neg (by omega)]
  rw [s1, s2, s3]
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
  push_cast
  ring

lemma PRO_sig : PRO.lines.σt = √2575222 := by simp [Prof.lines, PRO]
theorem dbarPRO_avg (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 12) :
    dbarP pPRO k = (∑ a : Fin PRO.H, lineC PRO.lines (√(24 / 25)) a k) / 675840 := by
  have e : ∀ a : Fin PRO.H, lineC PRO.lines (√(24 / 25)) a k =
      (fun τ => √(24 / 25 : ℝ) ^ k / √(k ! : ℝ) * (eHeq τ k : ℝ)) (PRO.kindN a) := fun a =>
    lineC_eq PRO.lines _ a rfl (by simp [Prof.lines, PRO]) PRO_sig (PRO_kind a) (fun x => rfl) k hk
  rw [sum_congr rfl fun a _ => e a, sum_kind_PRO (fun τ => √(24 / 25 : ℝ) ^ k / √(k ! : ℝ) * (eHeq τ k : ℝ))]
  unfold dbarP avgP pPRO
  rw [if_neg (by omega)]
  push_cast
  ring

end MoulinTracked.Proof.Signs35.R1

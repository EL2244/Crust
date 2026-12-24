import Moulin.Model.Nonce
import Moulin.Statement.Field
open Moulin Moulin.Proof.Nonce
/-! # The one-hot map, bit by bit -/
namespace Refine.Moulin.Hot
open Finset Moulin.Proof
/-- The weight of set u in value s, once the bits below t are taken. -/
def weight (t s u : ℕ) : ℤ := if u &&& s = s ∧ u ^^^ s < 2 ^ t then (if pop (u ^^^ s) 7 % 2 = 0 then 1 else -1) else 0
theorem weight_zero : ∀ s < 128, ∀ u < 128, weight 0 s u = if u = s then 1 else 0 := by decide +kernel
def StepAt (t : ℕ) : Prop := ∀ s < 128, ∀ u < 128,
    weight (t + 1) s u = if s &&& 2 ^ t = 0 then weight t s u - weight t (s ||| 2 ^ t) u else weight t s u
theorem step0 : StepAt 0 := by unfold StepAt; decide +kernel
theorem step1 : StepAt 1 := by unfold StepAt; decide +kernel
theorem step2 : StepAt 2 := by unfold StepAt; decide +kernel
theorem step3 : StepAt 3 := by unfold StepAt; decide +kernel
theorem step4 : StepAt 4 := by unfold StepAt; decide +kernel
theorem step5 : StepAt 5 := by unfold StepAt; decide +kernel
theorem step6 : StepAt 6 := by unfold StepAt; decide +kernel
theorem weight_step (t : ℕ) (ht : t < 7) : StepAt t := by
  interval_cases t
  exacts [step0, step1, step2, step3, step4, step5, step6]
theorem bit_facts : ∀ t < 7, ∀ s < 128, s ||| 2 ^ t < 128 ∧ (s ||| 2 ^ t) &&& 2 ^ t ≠ 0 := by decide +kernel
theorem xor_lt : ∀ s < 128, ∀ u < 128, u ^^^ s < 2 ^ 7 := by decide +kernel
def hotStage (a : ℕ → Fp) (t s : ℕ) : Fp := ∑ u ∈ range 128, (weight t s u : Fp) * a u
theorem hot_zero (a : ℕ → Fp) {s : ℕ} (hs : s < 128) : hotStage a 0 s = a s := by
  rw [hotStage, sum_eq_single s (fun u hu h => by rw [weight_zero s hs u (mem_range.1 hu), if_neg h]; simp)
    (fun h => absurd (mem_range.2 hs) h), weight_zero s hs s hs]
  simp
theorem hot_step (a : ℕ → Fp) {t s : ℕ} (ht : t < 7) (hs : s < 128) : hotStage a (t + 1) s =
    if s &&& 2 ^ t = 0 then hotStage a t s - hotStage a t (s ||| 2 ^ t) else hotStage a t s := by
  unfold hotStage
  split
  · next h =>
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun u hu => by rw [weight_step t ht s hs u (mem_range.1 hu), if_pos h]; push_cast; ring
  · next h => exact sum_congr rfl fun u hu => by rw [weight_step t ht s hs u (mem_range.1 hu), if_neg h]
theorem hot_all (a : ℕ → Fp) {j : ℕ} (hj : j < 128) :
    hotStage a 7 j = ∑ s ∈ range 128 with s &&& j = j, (-1 : Fp) ^ pop (s ^^^ j) 7 * a s := by
  rw [hotStage, sum_filter]
  refine sum_congr rfl fun u hu => ?_
  simp only [weight, xor_lt j hj u (mem_range.1 hu), and_true]
  split
  · rcases Nat.even_or_odd (pop (u ^^^ j) 7) with h | h
    · rw [if_pos (Nat.even_iff.1 h), h.neg_one_pow]; simp
    · rw [if_neg (by have := Nat.odd_iff.1 h; omega), h.neg_one_pow]; simp
  · simp
end Refine.Moulin.Hot

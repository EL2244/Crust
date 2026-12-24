import Ogive.Proof.Rows.VectorsNoise
/-! # The lines with forced ties, by the kernel -/
noncomputable section
namespace Ogive.Ints
open Common Finset Fips204.Twin Lanes
open Fips204.Keccak (shake256)
open Rime (le)
open Rime.Lemmas.Sampler (Blk)
namespace Lines
/-- The strings of the words with forced ties, read from the number N. -/
def tstr (n idx hi N i x : ℕ) : Bool :=
  if x % 4 < n ∧ x < 32 then idx.testBit (x / 4) && decide (i < 64)
  else if x % 4 < n ∧ 36 ≤ x ∧ x < 180 then hi.testBit ((x - 36) / 4) && decide (i < 64) else strings 665 N i x
theorem full (b : Bool) (i : ℕ) : (le (fun _ : Fin 8 => if b then (255 : Fin 256) else 0)).testBit i = (b && decide (i < 64)) := by
  cases b
  · simp [le]
  · have : le (fun _ : Fin 8 => (255 : Fin 256)) = 2 ^ 64 - 1 := by decide +kernel
    simp only [if_true, this, Nat.testBit_two_pow_sub_one, Bool.true_and]
theorem tie_eq (n idx hi : ℕ) : string (tieWords n idx hi) = tstr n idx hi (hN [116, 105, 101] 40) := funext₂ fun i x => by
  have w : words (4 * 1) padTable = 665 := by decide +kernel
  have s := congrFun₂ (string_eq (w := words (4 * 1) padTable) (s := shake256 [116, 105, 101]) (N := hN [116, 105, 101] 40) fun i hi => shake_eq _ 40 i (by omega)) i x
  rw [tstr]
  split_ifs with c d
  · rw [string, dif_pos (by omega), ← full]; congr 2; funext j; simp only [tieWords, if_pos c]
  · rw [string, dif_pos (by omega), ← full]; congr 2; funext j; simp only [tieWords, if_neg c, if_pos d]
  · rw [← w, ← s, string, string]
    split_ifs with e
    · congr 2; funext j; simp only [tieWords, if_neg c, if_neg d]
    · rfl
def ThreeTies (T : Blk) (X : ℕ → ℕ → Bool) (g₁ g₂ : ℤ) : Prop := let v (i : ℕ) := value (4 * 1) T (X i) 0
  (∀ i < 64, ¬ Tied (4 * 1) T (X i) 3) ∧ v 0 + 2 ^ 14 * v 1 + 2 ^ 28 * v 2 + 2 ^ 42 * v 3 = g₁ ∧ v 4 + 2 ^ 14 * v 5 + 2 ^ 28 * v 6 + 2 ^ 42 * v 7 = g₂
instance (T X g₁ g₂) : Decidable (ThreeTies T X g₁ g₂) := by unfold ThreeTies Tied; infer_instance
def FourTies (T : Blk) (X : ℕ → Bool) : Prop := ∀ p < 4 * 1, Tied (4 * 1) T X p
instance (T X) : Decidable (FourTies T X) := by unfold FourTies Tied; infer_instance
theorem both : ThreeTies padTable (tstr 3 9 42323373892 (hN [116, 105, 101] 40)) 160155346389252513 (-191241943098180539) ∧
    FourTies padTable (tstr 4 12 65943519343 (hN [116, 105, 101] 40) 0) := by
  have h : withTable padTable (fun T => now (hN [116, 105, 101] 40) fun N =>
    decide (ThreeTies T (tstr 3 9 42323373892 N) 160155346389252513 (-191241943098180539) ∧ FourTies T (tstr 4 12 65943519343 N 0))) = true := by decide +kernel
  have := withTable_spec h
  rw [now_eq] at this
  exact of_decide_eq_true this
end Lines
open Lines

open Classical in
theorem tieVectors : TieVectors := by
  obtain ⟨g, f⟩ := both
  rw [← tie_eq] at g f
  refine ⟨?_, ?_⟩
  · have d : draw padTable 1 (tieWords 3 9 42323373892) =
        some fun k : Fin (1 * 256) => value (4 * 1) padTable (string (tieWords 3 9 42323373892) (k % 64)) (k / 64) := by
      refine if_neg fun ⟨i, hi, c⟩ => g.1 i hi ?_
      have := eq_of_subset_of_card_le (filter_subset _ (range (4 * 1))) (by simpa using c)
      exact (mem_filter.1 (this.ge (mem_range.2 (by omega)))).2
    rw [noise, d, ← g.2.1, ← g.2.2, show (0 : ℕ) = le (0 : Rime.B 8) by simp [le]]; rfl
  · rw [noise, draw, if_pos ⟨0, by omega, by rw [filter_true_of_mem fun p m => f p (mem_range.1 m)]; simp⟩]; rfl
end Ogive.Ints

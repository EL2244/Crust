import MoulinMajority.Counted.Proof.Programs.BackChain
import MoulinMajority.Counted.Proof.Programs.BackDithLaw
import MoulinMajority.Proof.ByteGa
open Common
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Back
open Classical Finset Shared.Games Shared.GamesMoulin MoulinMajority Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal

def height (n : ℕ) : ℕ := 320 + 64 * (n % 2)
def rung (k : ℕ) : ℕ := Moulin.Sampler.w (k + 1)
def wt (n k : ℕ) : ℕ := if k + 1 = len n then tip n else rung k
def shift (n : ℕ) : ℕ := 155 * ∑ j ∈ range (len n), wt n j
abbrev top : ℕ := 4755801206503243776
theorem chain_facts : ∀ n < 126, (chain n).length = len n ∧ 2 * shift n < top ∧ ∀ j < len n, (chain n).getD j 0 = wt n j := by
  decide +kernel
def aim (y : ℤ) (s : ℕ) : ℕ := if y + s < 0 then top else min (y + s).toNat top
def goal (d : Pair) (j i : ℕ) : ℤ := if j < 4 then nth d.1 (4 * i + j) else nth d.2 (4 * i + j - 4)
def sums (d : Pair) (a j i : ℕ) : ℕ := aim (goal d j i) (shift (2 * a + j / 4))
def Solved (d : Pair) (a : ℕ) : Prop := ∀ j < 8, ∀ i < height (2 * a + j / 4),
  0 < ways (wt (2 * a + j / 4)) (len (2 * a + j / 4)) (sums d a j i) 312
def dithLaw (d : Pair) (a : ℕ) : PMF (Fin 8 → Stream) :=
  if Solved d a then each 8 fun j => strLaw (wt (2 * a + j / 4)) (len (2 * a + j / 4)) (height (2 * a + j / 4)) (sums d a j)
  else each 8 fun _ => unif Stream

theorem wsum_range : ∀ (ws : List ℕ) (Y : ℕ → ℤ), Byte.wsum ws Y = ∑ j ∈ range ws.length, (ws.getD j 0 : ℤ) * Y j
  | [], _ => rfl
  | a :: ws, Y => by rw [Byte.wsum_cons, wsum_range ws, List.length_cons, sum_range_succ', add_comm]; rfl
theorem row_iff {n : ℕ} (h : n < 126) (t : Stream) (i : ℕ) (y : ℤ) :
    ∑ j ∈ range (len n), wt n j * lev (cls (word 16 t (i * len n + j))) = aim y (shift n) ↔
      Byte.wsum (chain n) (fun j => gaussAt t (i * (chain n).length + j)) = y := by
  obtain ⟨h1, h2, h4⟩ := chain_facts n h
  have a : ∑ j ∈ range (len n), wt n j * lev (cls (word 16 t (i * len n + j))) ≤ 2 * shift n := by
    rw [shift, ← mul_assoc, mul_sum]
    exact sum_le_sum fun j _ => (Nat.mul_le_mul_left _ (lev_le (cls_lt _))).trans (mul_comm _ _).le
  have b : Byte.wsum (chain n) (fun j => gaussAt t (i * (chain n).length + j)) =
      (∑ j ∈ range (len n), wt n j * lev (cls (word 16 t (i * len n + j))) : ℕ) - (shift n : ℤ) := by
    rw [wsum_range, h1, shift, mul_sum, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j hj => by rw [h4 j (mem_range.1 hj), gauss_lev]; push_cast; ring
  rw [b, aim]; unfold top at *; split_ifs <;> omega
theorem dith_iff {a : ℕ} (t : a < 63) (d : Pair) (s : Fin 8 → Stream) : ditherOf (thinRow (a + 1)) (nth s) = d ↔
    ∀ j : Fin 8, ∀ i < height (2 * a + j / 4), ∑ l ∈ range (len (2 * a + j / 4)), wt (2 * a + j / 4) l *
      lev (cls (word 16 (s j) (i * len (2 * a + j / 4) + l))) = sums d a j i := by
  have e1 (u : ℕ → Stream) (i : ℕ) : drawGa u (thinRow (a + 1)).d1 i =
      Byte.wsum (chain (2 * a)) fun j => gaussAt (u (i % 4)) (i / 4 * (chain (2 * a)).length + j) := by rw [(thin_parts a t).1]; rfl
  have e2 (u : ℕ → Stream) (i : ℕ) : drawGa u (thinRow (a + 1)).d2 i =
      Byte.wsum (chain (2 * a + 1)) fun j => gaussAt (u (i % 4)) (i / 4 * (chain (2 * a + 1)).length + j) := by rw [(thin_parts a t).2]; rfl
  simp only [sums, fun (j : Fin 8) => row_iff (show 2 * a + j / 4 < 126 by omega)]
  constructor
  · intro g j i hi
    unfold height at hi; unfold goal
    split_ifs with e
    · rw [Byte.nth_of_lt d.1 (show 4 * i + j < 5 * 256 by omega), show (j : ℕ) / 4 = 0 by omega, ← g]
      refine Eq.trans ?_ (e1 (nth s) (4 * i + j)).symm
      rw [show (4 * i + j) % 4 = j by omega, show (4 * i + j) / 4 = i by omega, Byte.nth_of_lt s j.isLt]; rfl
    · rw [Byte.nth_of_lt d.2 (show 4 * i + j - 4 < 6 * 256 by omega), show (j : ℕ) / 4 = 1 by omega, ← g]
      refine Eq.trans ?_ (e2 (after 4 (nth s)) (4 * i + j - 4)).symm
      rw [after, show 4 + (4 * i + j - 4) % 4 = j by omega, show (4 * i + j - 4) / 4 = i by omega, Byte.nth_of_lt s j.isLt]
  · intro h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have := h ⟨i % 4, by omega⟩ (i / 4) (by unfold height; omega)
      rw [goal, if_pos (by simp only; omega)] at this
      simp only [show (i : ℕ) % 4 / 4 = 0 by omega, Nat.div_add_mod, Byte.nth_of_lt _ i.isLt] at this
      refine (e1 (nth s) i).trans ?_
      rw [Byte.nth_of_lt s (show (i : ℕ) % 4 < 8 by omega)]; exact this
    · have := h ⟨4 + i % 4, by omega⟩ (i / 4) (by unfold height; simp only; omega)
      rw [goal, if_neg (by simp only; omega)] at this
      simp only [show (4 + (i : ℕ) % 4) / 4 = 1 by omega, show 4 * (i / 4) + (4 + (i : ℕ) % 4) - 4 = i by omega, Byte.nth_of_lt _ i.isLt] at this
      refine (e2 (after 4 (nth s)) i).trans ?_
      rw [after, Byte.nth_of_lt s (show 4 + (i : ℕ) % 4 < 8 by omega)]; exact this
def blocks (n : ℕ) : ℕ := height n / 4 * len n
theorem area : ∀ n ≤ 126, 16 * (height n * len n) = 64 * blocks n ∧ blocks n ≤ 1920 := by decide +kernel
theorem dith_law (y : ℕ × Bytes) {a : ℕ} (t : a < 63) (d : Pair) : Cell.law (.dither y (thinRow (a + 1)) d) = dithLaw d a := by
  rw [Cell.law, dithLaw]
  split_ifs with h
  · choose k hk using fun j : Fin 8 => flat_str (u := wt (2 * a + j / 4))
      (by have := area (2 * a + j / 4) (by omega); omega) fun i hi => (h j j.isLt i hi).ne'
    exact ((flat_each 8 _ _ k hk).congr fun s => (dith_iff t d s).symm).given
  · rw [given_none fun s e => h fun j hj i hi => Nat.pos_of_ne_zero (ways_ne
      (X := fun l => word 16 (s ⟨j, hj⟩) (i * len (2 * a + j / 4) + (len (2 * a + j / 4) - 1 - l))) ⟨fun l => (word_lt _ _).trans_le (by norm_num), by
        have := (dith_iff t d s).1 e ⟨j, hj⟩ i hi; rwa [← sum_range_reflect, sum_range] at this⟩), ← unif_pi]
end MoulinMajority.Counted.Programs.Back

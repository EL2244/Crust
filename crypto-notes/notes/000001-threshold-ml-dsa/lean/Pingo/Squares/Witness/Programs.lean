import Pingo.Squares.Main
import Pingo.Relation.Witness.Scene

/-! # The premises on the printed programs can be met, and the rule on lengths is needed -/
noncomputable section
namespace Pingo.Squares.Witness
open Finset Coin Relation Relation.Witness
open scoped RealInnerProductSpace

/-- Vectors whose entries are all 1 or -1. -/
def ones : Vectors := ⟨fun t i => if (t.val + i.val) % 3 = 0 then -2 ^ 28 else 2 ^ 28⟩

/-- Evenly spaced values, pairs on one circle, and the `κ` of the scene of the relation. -/
def words : Words := ⟨fun j => if j = 129 then 2 ^ 192 else j.val * 127 * 2 ^ 178, fun j => 2 ^ 103 + j.val, fun j => -2 ^ 103 + j.val,
  3000000000, 2 ^ 127, 1, 2 ^ 70 - 1, 2 ^ 79, kappa, fun l => l.val⟩

theorem ones_square (t : Fin 257) : ones.square t = (257 - t.val : ℕ) * 2 ^ 56 := by
  have : ∀ i, ones.part t i ^ 2 = if i ∈ Ici t then 2 ^ 56 else 0 := fun i => by
    simp only [Vectors.part, ones, mem_Ici]; split_ifs <;> norm_num
  simp only [Vectors.square, this, sum_ite_mem_eq, sum_const, Fin.card_Ici, nsmul_eq_mul]

/-- **The premises are met**, at the row 5 of 5 with an admissible challenge. -/
theorem programs_met (o : Score) : Tuned row ∧ ones.Long ∧ ¬ones.Void ∧ words.Kept ∧
    ∑ k, words.kc ⟨c, ones.matrix, 3100000000, o⟩ k ^ 2 ≤ row.Bt ^ 2 ∧ Known words.sums words.sums :=
  ⟨row_tuned, fun t => by rw [ones_square]; omega, by simp only [Vectors.Void, ones_square]; decide +kernel,
    ⟨⟨Fin.monotone_iff_le_succ.2 (by decide +kernel), by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩, kc_sq.le.trans (by norm_num [row]), fun _ => .inl rfl⟩

/-- The vector `(3, 4)` at the last two places, and long multiples of unit vectors elsewhere. -/
def short : Vectors := ⟨fun t i => if t = 255 then (if i = 255 then 3 else 4) else if i = t then 9 * 2 ^ 28 else 0⟩

/-- **The rule on lengths is needed.** All vectors but one meet the rule and the rotation is not void. Its matrix is far from it. -/
theorem needs_long : (∀ t : Fin 257, t ≠ 255 → (257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * short.square t) ∧ ¬short.Void ∧
    ¬Near close short.matrix short.turn := by
  have p : ∀ t i, t ≠ 255 → short.part t i = if i = t then 9 * 2 ^ 28 else 0 := fun t i ht => by
    simp only [Vectors.part, short, if_neg ht]; split_ifs with h1 h2 h3 <;> first | rfl | exact absurd h3.ge h1
  have q : ∀ t, short.square t = if t = 255 then 25 else 81 * 2 ^ 56 := fun t => by
    split_ifs with ht
    · rw [ht]; decide +kernel
    · simp [Vectors.square, p _ _ ht]
  have s : ∀ i, short.sign i = 1 := fun i => if_pos (by simp only [short]; split_ifs <;> norm_num)
  refine ⟨fun t ht => by rw [q, if_neg ht]; omega, by simp only [Vectors.Void, q]; decide +kernel, fun h => ?_⟩
  have m : ∀ t i, t ≠ 255 → i ≠ t → short.mirror t i = 0 := fun t i ht hi => by
    rw [Vectors.mirror, p _ _ ht, if_neg hi, if_neg hi, add_zero]
  have m' : ∀ i, short.mirror 255 i = if i = 255 then 8 else if i = 256 then 4 else 0 := fun i => by
    rw [Vectors.mirror, q, s]; revert i; decide +kernel
  have split : List.finRange 257 = (List.finRange 257).take 255 ++ [255, 256] := by decide +kernel
  have low : ∀ t ∈ (List.finRange 257).take 255, t < 255 := by decide +kernel
  generalize (List.finRange 257).take 255 = l at split low
  have col : short.columns (l ++ [255, 256]) 255 = fun i => if i = 256 then 2 ^ 40 else 0 := by
    clear split
    induction l with
    | nil =>
      funext i
      show short.reflect 255 (fun i => if i = 255 then -short.sign 255 * 2 ^ 40 else 0) i = _
      simp only [Vectors.reflect, Vectors.eighth, m', s]
      revert i; decide +kernel
    | cons t l ih =>
      have ht := low t List.mem_cons_self
      show (if t ≤ 255 then short.reflect t (short.columns (l ++ [255, 256]) 255) else _) = _
      rw [if_pos ht.le, ih fun u hu => low u (List.mem_cons_of_mem _ hu)]
      funext i
      have : short.eighth t 256 = 0 := by rw [Vectors.eighth, m t 256 ht.ne (ht.trans (by decide)).ne']; rfl
      simp [Vectors.reflect, this]
  have turn : short.along short.mirror (l ++ [255, 256]) (EuclideanSpace.single 255 1) =
      WithLp.toLp 2 fun i => if i = 255 then 3 / 5 else if i = 256 then 4 / 5 else 0 := by
    clear split col
    induction l with
    | nil =>
      have a : ∀ t, ⟪real (short.mirror t), short.signs (EuclideanSpace.single 255 1)⟫ = -short.mirror t 255 := fun t => by
        rw [inner_eq, sum_eq_single 255 (fun i _ hi => by simp [Vectors.signs_apply, hi]) (by simp)]
        simp [Vectors.signs_apply, real, s]
      have b : ∑ i, short.mirror 255 i ^ 2 = 80 := by simp only [m']; decide +kernel
      rw [List.nil_append, Vectors.along_cons, Vectors.along_cons, show short.along short.mirror [] = short.signs from rfl,
        show house (real (short.mirror 256)) (short.signs (EuclideanSpace.single 255 1)) = short.signs (EuclideanSpace.single 255 1) by
          rw [house, a, m 256 255 (by decide) (by decide)]; simp, house, a, norm_real_sq, b]
      ext i
      simp only [PiLp.sub_apply, PiLp.smul_apply, Vectors.signs_apply, real, m', s, EuclideanSpace.single_apply, smul_eq_mul]
      split_ifs <;> norm_num
    | cons t l ih =>
      have ht := low t List.mem_cons_self
      rw [List.cons_append, Vectors.along_cons, ih fun u hu => low u (List.mem_cons_of_mem _ hu), house, inner_eq,
        sum_eq_zero fun i _ => ?_]
      · simp
      · by_cases hi : i = t
        · simp [hi, ht.ne, (ht.trans (show (255 : Fin 257) < 256 by decide)).ne]
        · simp [real, m t i ht.ne hi]
  have h1 := (PiLp.norm_apply_le _ 256).trans (h (EuclideanSpace.single 255 1))
  rw [Vectors.turn_eq, split, turn] at h1
  simp only [PiLp.sub_apply, EuclideanSpace.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true,
    Vectors.matrix, Vectors.column_eq, split, col] at h1
  norm_num [close, show (256 : Fin 257) ≠ 255 by decide] at h1

end Pingo.Squares.Witness

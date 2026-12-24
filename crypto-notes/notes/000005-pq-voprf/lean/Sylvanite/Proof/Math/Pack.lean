import Sylvanite.Spec.Lemmas.Math.Pack
import Mathlib.Tactic
import Mathlib.Data.ZMod.ValMinAbs
import Sylvanite.Spec.Pack
/-!
Lemmas on packing and compression: the digits of `digitsN`, the round trip of bytes through words, and the range of
`decompress`, with worked examples of `pack`, `unpack`, `compress` and `decompress`.
-/
namespace Sylvanite
open Nat

theorem getElem_digitsN (b n x i) (h : i < (digitsN b n x).length) :
    (digitsN b n x)[i] = x / b ^ i % b := by simp [digitsN]

@[simp] theorem length_wordsToBytes (w) : (wordsToBytes w).length = 8 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [wordsToBytes, List.flatMap_cons, List.length_append, length_digitsN] at *; simp [ih]; omega

theorem wordsToBytes_of_bytesToWords {b w : List ℕ} (hb : ∀ y ∈ b, y < 256)
    (h : bytesToWords b = some w) : wordsToBytes w = b := by
  simp only [bytesToWords] at h
  split_ifs at h with c
  obtain rfl := Option.some.inj h
  obtain ⟨n, hn⟩ : ∃ n, b.length = 8 * n := ⟨b.length / 8, by omega⟩
  rw [hn, Nat.mul_div_cancel_left _ (by omega)]
  clear h c
  induction n generalizing b with
  | zero => simp at hn; simp [hn, wordsToBytes]
  | succ n ih =>
    have h1 := ih (b := b.drop 8) (fun y hy => hb y (List.mem_of_mem_drop hy)) (by simp; omega)
    have h2 := digitsN_ofDigits (b := 256) (l := b.take 8) fun y hy => hb y (List.mem_of_mem_take hy)
    rw [List.length_take, min_eq_left (by omega)] at h2
    simp only [wordsToBytes, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatMap_cons,
      List.drop_drop, Function.comp_def, mul_zero, List.drop_zero] at *
    rw [h2]
    simp only [Nat.succ_eq_add_one, mul_add, mul_one, add_comm (8 * _) 8]
    rw [h1, List.take_append_drop]

theorem decompress_lt {q d y} (hq : 2 ^ d < 2 * q) (hy : y < 2 ^ d) : decompress q d y < q := by
  rw [decompress, Nat.div_lt_iff_lt_mul (by positivity), pow_succ]
  nlinarith

example : pack 45 [1, 2 ^ 44 + 3] = [1 + 3 * 2 ^ 45, 2 ^ 25] ∧
    unpack 45 2 (2 ^ 45) [1 + 3 * 2 ^ 45, 2 ^ 25] = some [1, 2 ^ 44 + 3] ∧
    unpack 45 2 (2 ^ 45) [1, 2 ^ 26] = none := by decide +kernel
example : compress 3329 10 3328 = 0 ∧ compress 3329 1 833 = 1 ∧ decompress 3329 1 1 = 1665 := by
  decide +kernel

end Sylvanite

import Glaze.Centred.Game.Statement.Argument
/-! # The values of a grown tree, level by level -/
namespace Refine.Glaze
open _root_.Glaze.Game
variable {δ : Type} (N : δ → δ → δ)

/-- The tree over the first 2^d leaves, and the value at place a of level j. -/
def grown : ℕ → (ℕ → δ) → HashTree δ
  | 0, x => .leaf (x 0)
  | d + 1, x => .fork (N (grown d x).top (grown d fun i => x (2 ^ d + i)).top) (grown d x) (grown d fun i => x (2 ^ d + i))
def lev (x : ℕ → δ) : ℕ → ℕ → δ
  | 0, a => x a
  | j + 1, a => N (lev x j (2 * a)) (lev x j (2 * a + 1))
theorem lev_shift (x : ℕ → δ) (j c a : ℕ) : lev N (fun i => x (2 ^ j * c + i)) j a = lev N x j (c + a) := by
  induction j generalizing c a with
  | zero => simp [lev]
  | succ j ih =>
    rw [lev, lev, show 2 ^ (j + 1) * c = 2 ^ j * (2 * c) by ring, ih, ih]
    congr 2 <;> ring
theorem grown_top (d : ℕ) (x : ℕ → δ) : (grown N d x).top = lev N x d 0 := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    show N _ _ = N _ _
    rw [ih, ih, ← lev_shift N x d 1 0, Nat.mul_one]
theorem grown_length (d : ℕ) (x : ℕ → δ) (p : ℕ) : ((grown N d x).path d p).length = d := by
  induction d generalizing x p with
  | zero => rfl
  | succ d ih => rw [grown, HashTree.path]; split <;> simp [ih]
theorem xor_add {e a : ℕ} : (2 * e + a) ^^^ 1 = 2 * e + (a ^^^ 1) := by
  rcases Nat.even_or_odd a with h | h
  · rw [Nat.xor_one_of_even h, Nat.xor_one_of_even (by simp [Nat.even_add, h])]; omega
  · have := h.pos
    rw [Nat.xor_one_of_odd h, Nat.xor_one_of_odd (by rcases h with ⟨k, rfl⟩; exact ⟨e + k, by ring⟩)]; omega
theorem grown_path (d : ℕ) (x : ℕ → δ) (p : ℕ) (hp : p < 2 ^ d) :
    ((grown N d x).path d p).reverse = (List.range d).map fun j => lev N x j (p / 2 ^ j ^^^ 1) := by
  induction d generalizing x p with
  | zero => rfl
  | succ d ih =>
    rw [grown, HashTree.path, List.range_succ, List.map_append, List.map_singleton]
    split
    · rename_i c
      rw [List.reverse_cons, ih x p c, grown_top, Nat.div_eq_of_lt c, show 0 ^^^ 1 = 1 + 0 from rfl, ← lev_shift N x d 1 0, Nat.mul_one]
    · rename_i c
      have two : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have e : p / 2 ^ d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [List.reverse_cons, ih _ (p - 2 ^ d) (by omega), grown_top, e]
      congr 1
      refine List.map_congr_left fun j hj => ?_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (List.mem_range.1 hj)
      have s : 2 ^ (j + k + 1) = 2 ^ j * (2 * 2 ^ k) := by ring
      rw [s, lev_shift, ← xor_add]
      congr 2
      rw [← Nat.mul_add_div (by positivity)]; congr 1; omega


end Refine.Glaze

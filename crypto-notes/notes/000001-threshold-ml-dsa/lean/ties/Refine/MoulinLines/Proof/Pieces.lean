import Refine.MoulinLines.Proof.Roots
/-! # The correlation with the character, piece by piece -/
noncomputable section
namespace Refine.MoulinLines
open Finset
open _root_.Moulin (P Fp)

/-- The first j values of f, with piece s of c values in the first half of stretch s of 2c places. -/
def placed (c j : ℕ) (f : ℕ → Fp) (k : ℕ) : Fp :=
  if k % (2 * c) < c ∧ c * (k / (2 * c)) + k % (2 * c) < j then f (c * (k / (2 * c)) + k % (2 * c)) else 0
/-- The map T on each of the first b stretches of L places. -/
def stretches (L b : ℕ) (T : (ℕ → Fp) → ℕ → Fp) (g : ℕ → Fp) (k : ℕ) : Fp :=
  if k < L * b then T (fun y => g (L * (k / L) + y)) (k % L) else g k

theorem split_at {L y : ℕ} (s : ℕ) (hy : y < L) : (L * s + y) / L = s ∧ (L * s + y) % L = y :=
  ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy]⟩
theorem placed_at {c y : ℕ} (j s : ℕ) (f : ℕ → Fp) (hy : y < 2 * c) :
    placed c j f (2 * c * s + y) = if y < c ∧ c * s + y < j then f (c * s + y) else 0 := by
  rw [placed, (split_at s hy).1, (split_at s hy).2]
theorem placed_step {c : ℕ} (hc : 0 < c) (j : ℕ) (f : ℕ → Fp) (k : ℕ) :
    (if k = 2 * c * (j / c) + j % c then f j else placed c j f k) = placed c (j + 1) f k := by
  have hj := Nat.mod_lt j hc
  have ej := Nat.div_add_mod j c
  split
  · next e => rw [e, placed_at _ _ _ (by omega), ej, if_pos ⟨hj, by omega⟩]
  · next e =>
    refine if_congr (and_congr_right fun h => ⟨by omega, fun h' => lt_of_le_of_ne (by omega) fun e' => e ?_⟩) rfl rfl
    rw [← e', (split_at _ h).1, (split_at _ h).2, Nat.div_add_mod]
theorem stretches_at {L b s y : ℕ} (T : (ℕ → Fp) → ℕ → Fp) (g : ℕ → Fp) (hs : s < b) (hy : y < L) :
    stretches L b T g (L * s + y) = T (fun y => g (L * s + y)) y := by
  have := Nat.mul_le_mul_left L hs
  rw [stretches, if_pos (by rw [Nat.mul_succ] at this; omega), (split_at s hy).1, (split_at s hy).2]
theorem stretches_step {L : ℕ} (b : ℕ) (T : (ℕ → Fp) → ℕ → Fp) (g : ℕ → Fp) (k : ℕ) :
    (if L * b ≤ k ∧ k < L * b + L then T (fun y => g (L * b + y)) (k - L * b) else stretches L b T g k) =
      stretches L (b + 1) T g k := by
  split
  · next h =>
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h.1
    rw [stretches_at T g (Nat.lt_succ_self b) (by omega), Nat.add_sub_cancel_left]
  · exact if_congr (by rw [Nat.mul_succ]; omega) rfl rfl

theorem sum_pieces (c m : ℕ) (G : ℕ → Fp) : ∑ s ∈ range m, ∑ y ∈ range c, G (c * s + y) = ∑ j ∈ range (c * m), G j := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]
theorem sum_below {a b : ℕ} (h : a ≤ b) (G : ℕ → Fp) : ∑ j ∈ range b, (if j < a then G j else 0) = ∑ j ∈ range a, G j := by
  rw [← sum_filter]
  exact sum_congr (by ext j; simp only [mem_filter, mem_range]; omega) fun _ _ => rfl
theorem pieces_hold (H n : ℕ) : H - 1 ≤ 2 ^ n * piecesOf H n ∧ 2 ^ n * piecesOf H n ≤ H - 1 + 2 ^ n := by
  have h1 := Nat.div_add_mod (H - 1 + 2 ^ n - 1) (2 ^ n)
  have h2 := Nat.mod_lt (H - 1 + 2 ^ n - 1) (Nat.two_pow_pos n)
  unfold piecesOf; omega
theorem piece_lt {H n i : ℕ} (hi : i < H - 1) : i / 2 ^ n < piecesOf H n :=
  Nat.div_lt_of_lt_mul (hi.trans_le (pieces_hold H n).1)

/-- Window e times a piece, at a place where no index wraps. -/
theorem window_piece {H n r : ℕ} (hn : n + 1 ≤ 17) (e : ℕ) (b : ℕ → Fp) (hr : r < 2 ^ n) :
    gather (n + 1) (fun u => windowAt H n e u * spread (n + 1) (fun y => if y < 2 ^ n then b y else 0) u) (2 ^ n - 1 + r) =
      ∑ y ∈ range (2 ^ n), chi (H - 1) (y - r + (e - piecesOf H n + 1) * 2 ^ n) * b y := by
  have two : (2 : Fp) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by decide)
  have hL : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
  have e1 := convolve hn (fun x => chi (H - 1) (2 ^ n - 1 - x + (e - piecesOf H n + 1) * 2 ^ n))
    (fun y => if y < 2 ^ n then b y else 0) (w := 2 ^ n - 1 + r) (by omega)
  simp only [gather, windowAt, mul_assoc] at e1 ⊢
  rw [← mul_sum, e1, inv_mul_cancel_left₀ two]
  simp only [mul_ite, mul_zero]
  rw [sum_below (by omega)]
  refine sum_congr rfl fun y hy => ?_
  have hy := mem_range.1 hy
  rw [show 2 ^ n - 1 + r + 2 ^ (n + 1) - y = 2 ^ (n + 1) + (2 ^ n - 1 + r - y) by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)]
  congr 2; push_cast; ring

/-- The slots after the products with the windows. -/
def products (H n : ℕ) (F : ℕ → Fp) (i : ℕ) : Fp := ∑ s ∈ range (piecesOf H n),
  windowAt H n (piecesOf H n - 1 - i / 2 ^ (n + 1) + s) (i % 2 ^ (n + 1)) * F (2 ^ (n + 1) * s + i % 2 ^ (n + 1))

theorem correlated {H n i : ℕ} (hn : n + 1 ≤ 17) (f : ℕ → Fp) (hi : i < H - 1) :
    stretches (2 ^ (n + 1)) (piecesOf H n) (gather (n + 1))
      (products H n (stretches (2 ^ (n + 1)) (piecesOf H n) (spread (n + 1)) (placed (2 ^ n) (H - 1) f)))
      (2 ^ (n + 1) * (i / 2 ^ n) + 2 ^ n - 1 + i % 2 ^ n) = ∑ j ∈ range (H - 1), chi (H - 1) (j - i) * f j := by
  have hL : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
  have hr := Nat.mod_lt i (Nat.two_pow_pos n)
  have ht := piece_lt (n := n) hi
  have ei : (i : ℤ) = 2 ^ n * (i / 2 ^ n : ℕ) + (i % 2 ^ n : ℕ) := by exact_mod_cast (Nat.div_add_mod i (2 ^ n)).symm
  rw [ei]
  generalize i / 2 ^ n = t at *
  generalize i % 2 ^ n = r at *
  rw [show 2 ^ (n + 1) * t + 2 ^ n - 1 + r = 2 ^ (n + 1) * t + (2 ^ n - 1 + r) by omega, stretches_at _ _ ht (by omega)]
  have e : ∀ u ∈ range (2 ^ (n + 1)), products H n (stretches (2 ^ (n + 1)) (piecesOf H n) (spread (n + 1))
      (placed (2 ^ n) (H - 1) f)) (2 ^ (n + 1) * t + u) =
      ∑ s ∈ range (piecesOf H n), windowAt H n (piecesOf H n - 1 - t + s) u * spread (n + 1)
        (fun y => if y < 2 ^ n then if 2 ^ n * s + y < H - 1 then f (2 ^ n * s + y) else 0 else 0) u := fun u hu => by
    have hu := mem_range.1 hu
    rw [products, (split_at t hu).1, (split_at t hu).2]
    refine sum_congr rfl fun s hs => ?_
    rw [stretches_at _ _ (mem_range.1 hs) hu]
    refine congrArg _ (sum_congr rfl fun y hy => ?_)
    beta_reduce
    rw [← ite_and, ← placed_at _ _ _ (hL ▸ mem_range.1 hy), hL]
  rw [gather, sum_congr rfl fun u hu => by rw [e u hu, sum_mul], sum_comm, ← sum_below (pieces_hold H n).1, ← sum_pieces]
  refine sum_congr rfl fun s _ => (window_piece hn _ _ hr).trans (sum_congr rfl fun y _ => ?_)
  rw [mul_ite, mul_zero, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  congr 3; push_cast; ring
end Refine.MoulinLines

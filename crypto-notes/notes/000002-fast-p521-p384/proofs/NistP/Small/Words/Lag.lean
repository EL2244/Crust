import NistP.Small.Words.Inverse
/-! # INVERT with updates in limbs of 30 bits that lag by one group (statement of the parts) -/
namespace NistP.Small.Lag
open Isa NistP.Inversion NistP.Small.Inv

/-- Limb i of number j (f, g, d, e): a signed half of a word. -/
def limb (x : List W) (j i : ℕ) : ℤ := W.sval (x.getD (2 * i + j / 2) 0 >>> (32 * (j % 2))) 32
def val (x : List W) (j : ℕ) : ℤ := Cert.Inv.num 30 (limb x j) 0 18
/-- n limbs are in use. -/
def Rest (n : ℕ) (x : List W) (j : ℕ) : Prop := ∀ i < 18, n ≤ i → limb x j i = 0
def Loose (n : ℕ) (x : List W) : Prop := ∀ j < 4, (∀ i, i + 1 < n → -2 ^ 30 ≤ limb x j i ∧ limb x j i < 2 ^ 31) ∧ |limb x j (n - 1)| ≤ 2 ^ 20 ∧ Rest n x j
def Tight (n : ℕ) (x : List W) (j : ℕ) : Prop := (∀ i, i + 1 < n → 0 ≤ limb x j i ∧ limb x j i < 2 ^ 30) ∧ Rest n x j
/-- The low halves of the words are the entries. -/
def Halves (a : List W) (T : Mat) : Prop := a.map (W.sval · 32) = [T.u, T.v, T.q, T.r]

theorem val_top {n x j} (hn : n = 14 ∨ n = 18) (h : Rest n x j) : val x j = Cert.Inv.num 30 (limb x j) 0 (n - 1) + limb x j (n - 1) * 2 ^ (30 * (n - 1)) := by
  rcases hn with rfl | rfl
  · simp only [val, Cert.Inv.num.eq_2 30 _ 0 17, Cert.Inv.num.eq_2 30 _ 0 16, Cert.Inv.num.eq_2 30 _ 0 15, Cert.Inv.num.eq_2 30 _ 0 14, Cert.Inv.num.eq_2 30 _ 0 13, Nat.zero_add,
      h 14 (by omega) le_rfl, h 15 (by omega) (by omega), h 16 (by omega) (by omega), h 17 (by omega) (by omega), zero_mul, add_zero]
  · simp only [val, Cert.Inv.num.eq_2 30 _ 0 17, Nat.zero_add]

/-- What certificates have to show.  start: nine words to 36; update: u, v, q, r and 36 words to 36; last: u and 36 words to 36; leave: 36 words to nine. -/
structure Long (n m c : ℕ) (start update last leave : List W → List W) : Prop where
  len : (∀ x, (start x).length = 36) ∧ (∀ x, (update x).length = 36) ∧ (∀ x, (last x).length = 36) ∧ ∀ x, (leave x).length = 9
  start : ∀ a, a.length = 9 → number a < m → Loose n (start a) ∧ val (start a) 0 = m ∧ val (start a) 1 = number a ∧ val (start a) 2 = 0 ∧ val (start a) 3 = c ∧
    ∀ j < 2, ∀ i < 2, 0 ≤ limb (start a) j i ∧ limb (start a) j i < 2 ^ 30
  update : ∀ (T : Mat) t x, Halves t T → x.length = 36 → T.RowsLe (2 ^ 30) → Loose n x → let y := update (t ++ x)
    (∀ j < 4, Tight n y j) ∧ ∃ a b j k : ℤ, (0 ≤ a ∧ a < 2 ^ 30) ∧ (0 ≤ b ∧ b < 2 ^ 30) ∧ (0 ≤ j ∧ j < 2 ^ 30) ∧ (0 ≤ k ∧ k < 2 ^ 30) ∧
      2 ^ 30 * val y 0 + a = T.u * val x 0 + T.v * val x 1 ∧ 2 ^ 30 * val y 1 + b = T.q * val x 0 + T.r * val x 1 ∧
      2 ^ 30 * val y 2 = T.u * val x 2 + T.v * val x 3 + j * m ∧ 2 ^ 30 * val y 3 = T.q * val x 2 + T.r * val x 3 + k * m
  last : ∀ (u : ℤ) x, x.length = 36 → |u| ≤ 2 ^ 30 → Loose n x → let y := last (word u :: x)
    Tight n y 2 ∧ ∃ j : ℤ, 2 ^ 29 ≤ j ∧ j < 2 ^ 29 + 2 ^ 30 ∧ 2 ^ 30 * val y 2 = u * val x 2 + j * m
  leave : ∀ x, x.length = 36 → Tight n x 2 → 0 ≤ val x 2 → number (leave x) = val x 2

end NistP.Small.Lag

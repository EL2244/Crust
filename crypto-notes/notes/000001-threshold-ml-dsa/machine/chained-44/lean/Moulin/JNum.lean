import Moulin.Stmt
import Model.RO.Stmt2
import Model.PG.Seed
/-! The factor and the small terms. -/
namespace Threshold.Moulin
open E2E.RO
set_option exponentiation.threshold 3000

theorem pow_mul_le {x : Rat} (hx : 0 ≤ x) (m : Nat) : (1 + x) ^ m * (1 - m * x) ≤ 1 := by
  induction m with
  | zero => simp; decide +kernel
  | succ m ih =>
    have p : (0 : Rat) ≤ (1 + x) ^ m := Rat.pow_nonneg (by grind)
    have q : (0 : Rat) ≤ (1 + x) ^ m * ((m + 1) * (x * x)) :=
      Rat.mul_nonneg p (Rat.mul_nonneg (Rat.add_nonneg Rat.natCast_nonneg (by decide)) (Rat.mul_nonneg hx hx))
    rw [Rat.pow_succ, Rat.natCast_add]
    grind
theorem factor_le {m : Nat} (hm : m ≤ 2 ^ 120 + 2 ^ 100) : (1 + 1 / 2 ^ 125 : Rat) ^ m ≤ 21 / 20 := by
  have a := pow_mul_le (x := 1 / 2 ^ 125) (by decide +kernel) m
  have p : (0 : Rat) ≤ (1 + 1 / 2 ^ 125) ^ m := Rat.pow_nonneg (by decide +kernel)
  have b : (m : Rat) ≤ ((2 ^ 120 + 2 ^ 100 : Nat) : Rat) := Rat.natCast_le_natCast.2 hm
  have c : (20 / 21 : Rat) ≤ 1 - m * (1 / 2 ^ 125) := by
    have : ((2 ^ 120 + 2 ^ 100 : Nat) : Rat) * (1 / 2 ^ 125) ≤ 1 / 21 := by decide +kernel
    have := Rat.mul_le_mul_of_nonneg_right b (show (0 : Rat) ≤ 1 / 2 ^ 125 by decide +kernel)
    grind
  have := Rat.mul_le_mul_of_nonneg_left c p
  generalize (1 + 1 / 2 ^ 125 : Rat) ^ m = F at *
  grind

theorem small_le {γ : Rat} (hγ : 0 ≤ γ) {N a x n c : Nat} (hN : N ≤ a) (hx : x ≤ a) (hn : 65536 * n ≤ a) :
    n * (1 / 2 ^ 249) + (δDraw γ c (255 * n) N + δBox γ (256 * (2 * n)) (2 ^ 15 * (2 * n)) N) + (N : Rat) ^ 2 / 2 ^ 512 +
      (1 / 2 ^ 279 + x / 2 ^ 400) ≤ delta γ a n c := by
  have z : ∀ k : Nat, (0 : Rat) ≤ k := fun _ => Rat.natCast_nonneg
  have h1 : (N : Rat) ≤ a := Rat.natCast_le_natCast.2 hN
  have h2 : (x : Rat) ≤ a := Rat.natCast_le_natCast.2 hx
  have h3 : 65536 * (n : Rat) ≤ a := by have := Rat.natCast_le_natCast.2 hn; rwa [Rat.natCast_mul] at this
  have s1 : (N : Rat) * N ≤ a * a := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h1 (z N)) (Rat.mul_le_mul_of_nonneg_right h1 (z a))
  have s2 : (n : Rat) * N ≤ n * a := Rat.mul_le_mul_of_nonneg_left h1 (z n)
  have s3 : (n : Rat) * N * γ ≤ n * a * γ := Rat.mul_le_mul_of_nonneg_right s2 hγ
  have s4 : 0 ≤ (c : Rat) * n * γ := Rat.mul_nonneg (Rat.mul_nonneg (z c) (z n)) hγ
  have s5 : 0 ≤ (n : Rat) * N * γ := Rat.mul_nonneg (Rat.mul_nonneg (z n) (z N)) hγ
  have s6 : 0 ≤ (n : Rat) * N := Rat.mul_nonneg (z n) (z N)
  have s7 : 0 ≤ (N : Rat) * N := Rat.mul_nonneg (z N) (z N)
  have := z n; have := z a
  simp only [δDraw, δBox, delta, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
  grind
theorem seeds_le {a h n b : Nat} (hb : b = 8 * n) (ha : a ≤ 2 ^ 121) (hh : h + 17 * 2 ^ 28 * n + 7 ≤ a) (r k : Nat) :
    E2E.seedLoss ⟨r, k, b⟩ h (2 ^ 18 * (2 * n)) ≤ seeds a n := by
  subst hb
  have z : ∀ k : Nat, (0 : Rat) ≤ k := fun _ => Rat.natCast_nonneg
  generalize hx : h + 512 * (2 ^ 18 * (2 * n)) + 3 + 512 * (8 * (2 ^ 18 * (2 * n))) + 1 = x
  generalize hy : h + 512 * (2 ^ 18 * (2 * n)) + 3 + 1024 * (8 * (2 ^ 18 * (2 * n))) + 4 = y
  have e : ((h + 512 * (2 ^ 18 * (2 * n)) + 3 : Nat) : Rat) + 512 * ((8 * (2 ^ 18 * (2 * n)) : Nat) : Rat) + 1 = x := by
    rw [← hx]; simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat]
  have e' : ((h + 512 * (2 ^ 18 * (2 * n)) + 3 : Nat) : Rat) + 1024 * ((8 * (2 ^ 18 * (2 * n)) : Nat) : Rat) + 4 = y := by
    rw [← hy]; simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat]
  have h0 : (x : Rat) ≤ a := Rat.natCast_le_natCast.2 (by omega)
  have h1 : (y : Rat) ≤ a := Rat.natCast_le_natCast.2 (by omega)
  have h2 : (a : Rat) ≤ 2 ^ 121 := by have := Rat.natCast_le_natCast.2 ha; rwa [Rat.natCast_pow] at this
  have s1 : (y : Rat) * y ≤ a * 2 ^ 121 :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 (z y)) (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h1 h2) (z a))
  have s2 : (x : Rat) * n ≤ a * n := Rat.mul_le_mul_of_nonneg_right h0 (z n)
  have s3 : 0 ≤ (a : Rat) * n := Rat.mul_nonneg (z a) (z n)
  have s4 : 0 ≤ (n : Rat) * n := Rat.mul_nonneg (z n) (z n)
  have := z n; have := z a; have := z x
  simp only [E2E.seedLoss, E2E.δ2, seeds, e, e', Rat.natCast_mul 8 n, Rat.natCast_ofNat]
  grind
end Threshold.Moulin

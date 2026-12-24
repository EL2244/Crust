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

theorem small_le {γ : Rat} (hγ : 0 ≤ γ) {N a x n c : Nat} (hN : N ≤ a) (hx : x ≤ a) (hn : 262144 * n ≤ a) :
    n * (1 / 2 ^ 384) + (δDraw γ c (255 * n) N + δBox γ (256 * (2 * n)) (2 ^ 15 * (2 * n)) N) + (N : Rat) ^ 2 / 2 ^ 512 +
      (1 / 2 ^ 278 + x / 2 ^ 528) ≤ delta γ a n c := by
  have z : ∀ k : Nat, (0 : Rat) ≤ k := fun _ => Rat.natCast_nonneg
  have h1 : (N : Rat) ≤ a := Rat.natCast_le_natCast.2 hN
  have h2 : (x : Rat) ≤ a := Rat.natCast_le_natCast.2 hx
  have h3 : 262144 * (n : Rat) ≤ a := by have := Rat.natCast_le_natCast.2 hn; rwa [Rat.natCast_mul] at this
  have s1 : (N : Rat) * N ≤ a * a := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h1 (z N)) (Rat.mul_le_mul_of_nonneg_right h1 (z a))
  have s2 : (n : Rat) * N ≤ n * a := Rat.mul_le_mul_of_nonneg_left h1 (z n)
  have s3 : (n : Rat) * N * γ ≤ n * a * γ := Rat.mul_le_mul_of_nonneg_right s2 hγ
  have s4 : 0 ≤ (c : Rat) * n * γ := Rat.mul_nonneg (Rat.mul_nonneg (z c) (z n)) hγ
  have s5 : 0 ≤ (n : Rat) * N * γ := Rat.mul_nonneg (Rat.mul_nonneg (z n) (z N)) hγ
  have s6 : 0 ≤ (n : Rat) * N := Rat.mul_nonneg (z n) (z N)
  have s8 := Rat.mul_le_mul_of_nonneg_right h3 (z a)
  have s7 : 0 ≤ (N : Rat) * N := Rat.mul_nonneg (z N) (z N)
  have := z n; have := z a
  simp only [δDraw, δBox, delta, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
  grind
theorem seeds3_le {a h m n : Nat} (hh : h + 1024 * m + 4 ≤ a) : E2E.δ3 (8 * n) h m ≤ seeds a n := by
  have z : ∀ k : Nat, (0 : Rat) ≤ k := fun _ => Rat.natCast_nonneg
  have h2 : ((h + 96 * m + 2 : Nat) : Rat) ≤ a := Rat.natCast_le_natCast.2 (by omega)
  unfold E2E.δ3
  generalize h + 96 * m + 2 = w at h2
  generalize hx : h + 512 * m + 1 = x
  generalize hy : h + 1024 * m + 4 = y at hh
  have e : (h : Rat) + 512 * m + 1 = x := by rw [← hx]; simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat]
  have e' : (h : Rat) + 1024 * m + 4 = y := by rw [← hy]; simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat]
  have h0 : (x : Rat) ≤ a := Rat.natCast_le_natCast.2 (by omega)
  have h1 : (y : Rat) ≤ a := Rat.natCast_le_natCast.2 hh
  have s1 : (y : Rat) * y ≤ a * a := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 (z y)) (Rat.mul_le_mul_of_nonneg_left h1 (z a))
  have s2 : (x : Rat) * n ≤ a * n := Rat.mul_le_mul_of_nonneg_right h0 (z n)
  have s3 : 0 ≤ (a : Rat) * n := Rat.mul_nonneg (z a) (z n)
  have s4 : 0 ≤ (n : Rat) * n := Rat.mul_nonneg (z n) (z n)
  have := z n; have := z a; have := z x
  simp only [E2E.δ2, seeds, e, e', Rat.natCast_mul 8 n, Rat.natCast_ofNat]
  grind
theorem seeds_le {a h n b : Nat} (hb : b = 8 * n) (hh : h + 17 * 2 ^ 28 * n + 7 ≤ a) (r k : Nat) :
    E2E.seedLoss ⟨r, k, b⟩ h (2 ^ 18 * (2 * n)) ≤ seeds a n := by
  subst hb
  unfold E2E.seedLoss
  exact seeds3_le (by omega)
end Threshold.Moulin

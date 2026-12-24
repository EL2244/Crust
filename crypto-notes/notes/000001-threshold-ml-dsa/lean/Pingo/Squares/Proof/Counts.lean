import Pingo.Squares.Proof.Walk
import Pingo.Squares.Proof.Short
import Pingo.Squares.Proof.Long0
import Pingo.Squares.Proof.Long1
import Pingo.Squares.Proof.Long2
import Pingo.Squares.Proof.Long3
import Pingo.Squares.Proof.Long4
import Pingo.Squares.Proof.Long5

/-! # From the checked ranges to the claims on the scan -/
namespace Pingo.Squares
open Finset

theorem first_natCast (n j : ℕ) : first n j = (Nat.sqrt n - j : ℕ) := by
  unfold first; rw [isqrt_natCast]; omega

theorem reaches_of_good {J N : ℕ} (h : Bits.Good J N) : Reaches (4 * N + 1 : ℕ) J := by
  obtain ⟨y, u, v, e, h⟩ := h
  have h1 : y ≤ Nat.sqrt (4 * N + 1) := Nat.le_sqrt.2 (by omega)
  have h2 : Nat.sqrt (4 * N + 1) < y + J := Nat.sqrt_lt.2 h
  refine ⟨Nat.sqrt (4 * N + 1) - y, by omega, u, v, ?_⟩
  rw [first_natCast, show Nat.sqrt (4 * N + 1) - (Nat.sqrt (4 * N + 1) - y) = y by omega, e]
  push_cast; ring

theorem serves_of_range {c J : ℕ} (h : Bits.Range J 0 (2 ^ (c + 1))) : Serves (2 * (c + 1)) J := by
  intro n hn hb h4
  refine (returns_proof n _ J (even_two_mul _) hn hb).1 ?_
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = (4 * N + 1 : ℕ) := ⟨(n / 4).toNat, by omega⟩
  refine reaches_of_good (h N (Nat.zero_le _) ?_)
  rw [pow_succ, mul_comm, Bits.base_even]
  have : 4 * N + 1 < 2 ^ (2 * (c + 1)) := by exact_mod_cast hb
  rw [show 2 ^ (2 * (c + 1)) = 4 * (2 ^ c * 2 ^ c) by ring] at this
  omega

theorem short_proof : Short := ⟨serves_of_range (c := 9) Bits.range20, serves_of_range (c := 11) Bits.range24⟩

theorem long_proof : Long := serves_of_range (c := 16)
  (Bits.long0.trans <| Bits.long1.trans <| Bits.long2.trans <| Bits.long3.trans <| Bits.long4.trans Bits.long5)

theorem reaches_of_hit {J n : ℕ} (h : Bits.Hit n J (Nat.sqrt n)) : Reaches n J := by
  obtain ⟨j, hj, u, v, e⟩ := h
  refine ⟨j, hj, u, v, ?_⟩
  have : (Nat.sqrt n - j) * (Nat.sqrt n - j) ≤ n :=
    (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)).trans (Nat.sqrt_le n)
  rw [first_natCast]
  have e' : (n : ℤ) = ((Nat.sqrt n - j : ℕ) : ℤ) * (Nat.sqrt n - j : ℕ) + (u * u + v * v) := by
    exact_mod_cast (by omega : n = (Nat.sqrt n - j) * (Nat.sqrt n - j) + (u * u + v * v))
  linarith

theorem roots_of_shell {H a : ℕ} (h : Bits.Shell 34 H a (H + 1)) (hH : H ≤ 2 ^ 17 - 1) (x : ℤ) (ha : a ≤ x) (hx : x ≤ H) :
    Roots (scan (4 * x * (H - x) + 1) 34 34) (4 * x * (H - x) + 1) := by
  have h0 : 0 ≤ x := (Int.natCast_nonneg a).trans ha
  have hH' : (H : ℤ) ≤ 2 ^ 17 - 1 := by omega
  refine (returns_proof _ 34 34 (by decide) (by nlinarith) (by nlinarith [sq_nonneg (H - 2 * x)])).1 ?_
  lift x to ℕ using h0
  have := reaches_of_hit (h x (by omega) (by omega))
  rwa [show ((4 * x * (H - x) + 1 : ℕ) : ℤ) = 4 * x * (H - x) + 1 by rw [← Nat.cast_sub (by omega)]; push_cast; rfl] at this

theorem radii_proof : Radii := by
  refine ⟨fun l hl => ?_, by decide +kernel⟩
  interval_cases l
  exacts [roots_of_shell Bits.shell0 (by decide),
    roots_of_shell Bits.shell1 (by decide),
    roots_of_shell Bits.shell2 (by decide),
    roots_of_shell Bits.shell3 (by decide),
    roots_of_shell Bits.shell4 (by decide),
    roots_of_shell Bits.shell5 (by decide),
    roots_of_shell Bits.shell6 (by decide),
    roots_of_shell Bits.shell7 (by decide),
    roots_of_shell Bits.shell8 (by decide),
    roots_of_shell Bits.shell9 (by decide),
    roots_of_shell Bits.shell10 (by decide),
    roots_of_shell Bits.shell11 (by decide),
    roots_of_shell Bits.shell12 (by decide),
    roots_of_shell Bits.shell13 (by decide),
    roots_of_shell Bits.shell14 (by decide),
    roots_of_shell Bits.shell15 (by decide)]

theorem fourSquares_proof : FourSquares := four_of_long long_proof

end Pingo.Squares

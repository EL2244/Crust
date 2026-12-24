import Stateless.Statement.Attempt
/-! # Reading an attempt backward, on one coefficient

Two facts of integer arithmetic behind the backward direction of Fit. Fit rebuilds the opened values from a stock
signature, and coverage gives a lacking nonce piece whose four pieces sum to the rebuilt value modulo `8q`. The first
fact reads the lacking piece's dither and the nonce from that sum. The second reads the rounding of the commitment: if its
four pieces and the public shift sum to `q w' + N` with `N` in the window of coverage, and the rebuilt `ψ'` lies in the window
of (T1), then `w'` is the high bits that Fit read, and the sum is `ψ'` plus the key's term modulo `q`. -/
noncomputable section
namespace Stateless
open Classical Function Common
open Nunatak (G)
open scoped BigOperators

theorem party_cases (J : Party) : J = 0 ∨ J = 1 ∨ J = 2 ∨ J = 3 := by fin_cases J <;> simp

/-- The nonce on one coefficient, read backward: if the four pieces sum to `q g + N` modulo `8q` for
`N = 8 (y + m + G) + U - g`, where `U` is the sum of the dithers with `d J` in place of the lacking piece's own, then the
lacking piece's dither is `d J`, the nonce is `y` and the sum is `N` modulo `q`. -/
theorem nonce_back {J : Party} {a d : Party → ℕ} (hd : ∀ j, j ≠ J → d j = a j % 8) (hdJ : d J < 8) {g : ℕ}
    {N y m : ℤ} (hN : N = 8 * (y + m + G) + (∑ j, (d j : ℤ)) - g)
    (hS : ((8 * q : ℕ) : ℤ) ∣ ((∑ j, a j : ℕ) : ℤ) - q * g - N) :
    d J = a J % 8 ∧ (∃ n : ℤ, (∑ j, ((a j / 8 : ℕ) : ℤ)) - m - 2 * G * g - G = y + q * n) ∧
      ∃ n : ℤ, ((∑ j, a j : ℕ) : ℤ) = N + q * n := by
  obtain ⟨k, hk⟩ := hS
  simp only [Fin.sum_univ_four, Nat.cast_add] at hN hk ⊢
  obtain rfl | rfl | rfl | rfl := party_cases J
  · have h1 := hd 1 (by decide); have h2 := hd 2 (by decide); have h3 := hd 3 (by decide)
    simp only [G, q] at *
    refine ⟨by omega, ⟨k, by omega⟩, ⟨g + 8 * k, by omega⟩⟩
  · have h1 := hd 0 (by decide); have h2 := hd 2 (by decide); have h3 := hd 3 (by decide)
    simp only [G, q] at *
    refine ⟨by omega, ⟨k, by omega⟩, ⟨g + 8 * k, by omega⟩⟩
  · have h1 := hd 0 (by decide); have h2 := hd 1 (by decide); have h3 := hd 3 (by decide)
    simp only [G, q] at *
    refine ⟨by omega, ⟨k, by omega⟩, ⟨g + 8 * k, by omega⟩⟩
  · have h1 := hd 0 (by decide); have h2 := hd 1 (by decide); have h3 := hd 2 (by decide)
    simp only [G, q] at *
    refine ⟨by omega, ⟨k, by omega⟩, ⟨g + 8 * k, by omega⟩⟩

/-- The commitment on one coefficient, read backward. Let the four pieces be `16 W_j + u'_j` modulo `16q` and the shift
`16 W₀ + 8G`, and let the five `W` sum to `G w + l + e + m'` modulo `q`. If the five summands are `q w' + N` modulo `16q` with
`N` in `[-511, q + 512)`, `ψ' = 16 (l + m') + U' + 8G - w` lies in the window of (T1) and `|e| ≤ β`, then `w' = w` and the
summands are `ψ' + 16 e` modulo `q`. -/
theorem commit_back {v W u : Party → ℕ} {v0 W0 g' w : ℕ} {l e m' n N t : ℤ}
    (hv : ∀ j, v j = (16 * W j + u j) % (16 * q)) (hv0 : v0 = (16 * W0 + 8 * G) % (16 * q))
    (hW : ((W0 + ∑ j, W j : ℕ) : ℤ) = G * w + l + e + m' + q * n)
    (hS : ((v0 + ∑ j, v j : ℕ) : ℤ) = q * g' + N + 16 * q * t) (N0 : -511 ≤ N) (N1 : N < q + 512) (hg : g' < 16)
    (hw : w < 16) (e0 : -196 ≤ e) (e1 : e ≤ 196)
    (p0 : 3728 ≤ 16 * (l + m') + ((∑ j, u j : ℕ) : ℤ) + 8 * G - w)
    (p1 : 16 * (l + m') + ((∑ j, u j : ℕ) : ℤ) + 8 * G - w < q - 3728) :
    g' = w ∧ ∃ n' : ℤ, ((v0 + ∑ j, v j : ℕ) : ℤ) - 16 * e = 16 * (l + m') + ((∑ j, u j : ℕ) : ℤ) + 8 * G - w + q * n' := by
  have q0 := Nat.mod_add_div (16 * W0 + 8 * G) (16 * q)
  have q1 := Nat.mod_add_div (16 * W 0 + u 0) (16 * q)
  have q2 := Nat.mod_add_div (16 * W 1 + u 1) (16 * q)
  have q3 := Nat.mod_add_div (16 * W 2 + u 2) (16 * q)
  have q4 := Nat.mod_add_div (16 * W 3 + u 3) (16 * q)
  rw [← hv0] at q0; rw [← hv 0] at q1; rw [← hv 1] at q2; rw [← hv 2] at q3; rw [← hv 3] at q4
  generalize (16 * W0 + 8 * G) / (16 * q) = a0 at q0
  generalize (16 * W 0 + u 0) / (16 * q) = a1 at q1
  generalize (16 * W 1 + u 1) / (16 * q) = a2 at q2
  generalize (16 * W 2 + u 2) / (16 * q) = a3 at q3
  generalize (16 * W 3 + u 3) / (16 * q) = a4 at q4
  simp only [Fin.sum_univ_four, Nat.cast_add] at hW hS p0 p1 ⊢
  have k0 : ((v0 : ℤ) + ((v 0 : ℤ) + v 1 + v 2 + v 3)) = q * w +
      (16 * (l + m') + ((u 0 : ℤ) + u 1 + u 2 + u 3) + 8 * G - w) + 16 * e +
      16 * q * (n - a0 - a1 - a2 - a3 - a4) := by
    simp only [G, q] at *; push_cast at *; linarith
  have k1 : N - (16 * (l + m') + ((u 0 : ℤ) + u 1 + u 2 + u 3) + 8 * G - w + 16 * e) =
      q * ((w : ℤ) - g' + 16 * (n - a0 - a1 - a2 - a3 - a4) - 16 * t) := by
    rw [hS] at k0; linarith
  generalize (w : ℤ) - g' + 16 * (n - a0 - a1 - a2 - a3 - a4) - 16 * t = D at k1
  have hD : D = 0 := by simp only [G, q] at *; push_cast at *; omega
  subst hD
  refine ⟨by simp only [G, q] at *; push_cast at *; omega, ⟨w + 16 * (n - a0 - a1 - a2 - a3 - a4), ?_⟩⟩
  rw [k0]; push_cast; ring
end Stateless

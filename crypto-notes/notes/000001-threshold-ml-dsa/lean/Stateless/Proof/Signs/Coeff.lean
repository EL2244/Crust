import Stateless.Statement.Attempt
/-! # One coefficient of an accepted attempt, four pieces

Steps (i) to (iii) of the proof that an accepted attempt of the four-party signer is a pass of the stock signer, on one
coefficient and over the integers. The sum of the four nonce pieces is `q g` plus a remainder in `[-63, q + 128)`, and the
sum of the shift and the four pieces of the commitment is `q w₁` plus a remainder in `[-511, q + 512)`. If the opened value
lies in the window of the test and the product with the key is short, the remainder is the opened value less (or plus)
that product, and the nonce and the commitment are read from it. -/
noncomputable section
namespace Stateless
open Classical Function Common
open Nunatak (G index top dither)

/-- The sum of the four nonce pieces is `q g` plus a remainder in `[-63, q + 128)`, modulo `8q`, for their rounding `g`. -/
theorem nonce_rem (x : Party → ZMod (8 * q)) : ∃ N t : ℤ,
    ((∑ j, (x j).val : ℕ) : ℤ) = q * (roundNonce x).val + N + 8 * q * t ∧ -63 ≤ N ∧ N < q + 128 := by
  have h0 := ZMod.val_lt (x 0)
  have h1 := ZMod.val_lt (x 1)
  have h2 := ZMod.val_lt (x 2)
  have h3 := ZMod.val_lt (x 3)
  refine ⟨((∑ j, (x j).val : ℕ) : ℤ) - q * ((∑ j, index 8 17 (x j) + 1) / 2 ^ 17 : ℕ),
    ((∑ j, index 8 17 (x j) + 1) / 2 ^ 17 / 8 : ℕ), ?_, ?_, ?_⟩ <;>
  · simp only [roundNonce, index, ZMod.val_natCast, Fin.sum_univ_four, q, Nat.reducePow, Nat.reduceMul] at *
    omega

/-- The sum of the shift and the four pieces of the commitment is `q w₁` plus a remainder in `[-511, q + 512)`, modulo
`16q`, for their rounding `w₁`. -/
theorem w_rem (x0 : ZMod (16 * q)) (x : Party → ZMod (16 * q)) : ∃ N t : ℤ,
    ((x0.val + ∑ j, (x j).val : ℕ) : ℤ) = q * (roundW x0 x).val + N + 16 * q * t ∧ -511 ≤ N ∧ N < q + 512 := by
  have h := ZMod.val_lt x0
  have h0 := ZMod.val_lt (x 0)
  have h1 := ZMod.val_lt (x 1)
  have h2 := ZMod.val_lt (x 2)
  have h3 := ZMod.val_lt (x 3)
  refine ⟨((x0.val + ∑ j, (x j).val : ℕ) : ℤ) - q * ((index 16 15 x0 + ∑ j, index 16 15 (x j) + 2) / 2 ^ 15 : ℕ),
    ((index 16 15 x0 + ∑ j, index 16 15 (x j) + 2) / 2 ^ 15 / 16 : ℕ), ?_, ?_, ?_⟩ <;>
  · simp only [roundW, index, ZMod.val_natCast, Fin.sum_univ_four, q, Nat.reducePow, Nat.reduceMul] at *
    omega

/-- Step (i): if `ψ = Σ_j X_j + 8e` lies in the window of (T3) and `|e| ≤ β`, the remainder of the nonce is `ψ - 8e`
over the integers. -/
theorem psi_rem (x : Party → ZMod (8 * q)) {psi : Fq} {e : ℤ}
    (hpsi : psi = ((∑ j, (x j).val : ℕ) : Fq) + 8 * (e : Fq)) (e0 : -196 ≤ e) (e1 : e ≤ 196)
    (l : 1696 ≤ psi.val) (h : psi.val < q - 1632) :
    ∃ t : ℤ, ((∑ j, (x j).val : ℕ) : ℤ) = q * (roundNonce x).val + ((psi.val : ℤ) - 8 * e) + 8 * q * t := by
  obtain ⟨N, t, hS, hN0, hN1⟩ := nonce_rem x
  have hp : (psi.val : ℤ) = (((∑ j, (x j).val : ℕ) : ℤ) + 8 * e) % (q : ℤ) := by
    rw [hpsi, show ((∑ j, (x j).val : ℕ) : Fq) + 8 * (e : Fq) =
      ((((∑ j, (x j).val : ℕ) : ℤ) + 8 * e : ℤ) : Fq) by push_cast; ring, ZMod.val_intCast]
  refine ⟨t, ?_⟩
  generalize ((∑ j, (x j).val : ℕ) : ℤ) = S at *
  simp only [q] at *
  omega

/-- Step (ii): with `U` the sum of the dithers `X_j mod 8` and `m` the sum of the masks, the nonce
`y = Σ (⌊X_j/8⌋ - m_j) - 2G g - G` satisfies `y + e ≡ z` for `z = (ψ + g - U)/8 - G - m`, which is exact, lies in
`[-524068, 524076]`, and gives back `ψ = 8 (z + m + G) + U - g`. -/
theorem nonce_z (x : Party → ZMod (8 * q)) {psi : Fq} {e m : ℤ}
    (hpsi : psi = ((∑ j, (x j).val : ℕ) : Fq) + 8 * (e : Fq)) (e0 : -196 ≤ e) (e1 : e ≤ 196)
    (l : 1696 ≤ psi.val) (h : psi.val < q - 1632) (m0 : -504 ≤ m) (m1 : m ≤ 500) :
    let g : ℤ := (roundNonce x).val
    let U : ℤ := ∑ j, (((x j).val % 8 : ℕ) : ℤ)
    let z : ℤ := ((psi.val : ℤ) + g - U) / 8 - G - m
    z ≤ 524076 ∧ -524068 ≤ z ∧ 8 * (z + m + G) + U - g = psi.val ∧
      ∃ n : ℤ, (∑ j, (((x j).val / 8 : ℕ) : ℤ)) - m - 2 * G * g - G + e = z + q * n := by
  obtain ⟨t, ht⟩ := psi_rem x hpsi e0 e1 l h
  have hg := ZMod.val_lt (roundNonce x)
  dsimp only
  simp only [Fin.sum_univ_four, Nat.cast_add] at ht ⊢
  refine ⟨?_, ?_, ?_, t, ?_⟩ <;> simp only [G, q] at * <;> omega

/-- Step (iii), first half: if `ψ' = X'₀ + Σ_j X'_j - 16e` lies in the window of (T1) and `|e| ≤ β`, the remainder of
the commitment is `ψ' + 16e` over the integers. -/
theorem psi'_rem (x0 : ZMod (16 * q)) (x : Party → ZMod (16 * q)) {psi' : Fq} {e : ℤ}
    (hpsi : psi' = ((x0.val + ∑ j, (x j).val : ℕ) : Fq) - 16 * (e : Fq)) (e0 : -196 ≤ e) (e1 : e ≤ 196)
    (l : 3728 ≤ psi'.val) (h : psi'.val < q - 3728) :
    ∃ t : ℤ, ((x0.val + ∑ j, (x j).val : ℕ) : ℤ) = q * (roundW x0 x).val + ((psi'.val : ℤ) + 16 * e) + 16 * q * t := by
  obtain ⟨N, t, hS, hN0, hN1⟩ := w_rem x0 x
  have hp : (psi'.val : ℤ) = (((x0.val + ∑ j, (x j).val : ℕ) : ℤ) - 16 * e) % (q : ℤ) := by
    rw [hpsi, show ((x0.val + ∑ j, (x j).val : ℕ) : Fq) - 16 * (e : Fq) =
      ((((x0.val + ∑ j, (x j).val : ℕ) : ℤ) - 16 * e : ℤ) : Fq) by push_cast; ring, ZMod.val_intCast]
  refine ⟨t, ?_⟩
  generalize ((x0.val + ∑ j, (x j).val : ℕ) : ℤ) = S at *
  simp only [q] at *
  omega

/-- Step (iii), second half: let the shift be `X'₀ = 16 b₀ + 8G` and the pieces `X'_j = 16 b_j + u'_j`, and `m` the sum
of the masks `m'`. Then `b₀ + Σ b_j - m - e ≡ G w₁ + r` for `r = (Y - U')/16 - m`, where `Y = ψ' + w₁ - 8G` and `U'` is
the sum of the dithers. The division is exact, `r` lies between `⌈(Y - 572)/16⌉` and `⌊(Y + 576)/16⌋` and within
`γ₂ - β` of zero, and `ψ' = 16 (r + m) + U' + 8G - w₁`. -/
theorem w_low (x0 : ZMod (16 * q)) (x : Party → ZMod (16 * q)) (b0 : ℕ) (b u : Party → ℕ) {psi' : Fq} {e m : ℤ}
    (h0 : x0.val = (16 * b0 + 8 * G) % (16 * q)) (hx : ∀ j, (x j).val = (16 * b j + u j) % (16 * q))
    (hu : ∀ j, u j < 16)
    (hpsi : psi' = ((x0.val + ∑ j, (x j).val : ℕ) : Fq) - 16 * (e : Fq)) (e0 : -196 ≤ e) (e1 : e ≤ 196)
    (l : 3728 ≤ psi'.val) (h : psi'.val < q - 3728) (m0 : -36 ≤ m) (m1 : m ≤ 32) :
    let w : ℤ := (roundW x0 x).val
    let Y : ℤ := psi'.val + w - 8 * G
    let U : ℤ := ∑ j, (u j : ℤ)
    let r : ℤ := (Y - U) / 16 - m
    r ≤ 261691 ∧ -261691 ≤ r ∧ -((572 - Y) / 16) ≤ r ∧ r ≤ (Y + 576) / 16 ∧ 16 * (r + m) + U + 8 * G - w = psi'.val ∧
      ∃ n : ℤ, ((b0 + ∑ j, b j : ℕ) : ℤ) - m - e = G * w + r + q * n := by
  obtain ⟨t, ht⟩ := psi'_rem x0 x hpsi e0 e1 l h
  have hw := ZMod.val_lt (roundW x0 x)
  have hu0 := hu 0
  have hu1 := hu 1
  have hu2 := hu 2
  have hu3 := hu 3
  have q0 := Nat.mod_add_div (16 * b0 + 8 * G) (16 * q)
  have q1 := Nat.mod_add_div (16 * b 0 + u 0) (16 * q)
  have q2 := Nat.mod_add_div (16 * b 1 + u 1) (16 * q)
  have q3 := Nat.mod_add_div (16 * b 2 + u 2) (16 * q)
  have q4 := Nat.mod_add_div (16 * b 3 + u 3) (16 * q)
  rw [← h0] at q0
  rw [← hx 0] at q1
  rw [← hx 1] at q2
  rw [← hx 2] at q3
  rw [← hx 3] at q4
  generalize (16 * b0 + 8 * G) / (16 * q) = a0 at q0
  generalize (16 * b 0 + u 0) / (16 * q) = a1 at q1
  generalize (16 * b 1 + u 1) / (16 * q) = a2 at q2
  generalize (16 * b 2 + u 2) / (16 * q) = a3 at q3
  generalize (16 * b 3 + u 3) / (16 * q) = a4 at q4
  dsimp only
  simp only [Fin.sum_univ_four, Nat.cast_add] at ht ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, t + a0 + a1 + a2 + a3 + a4, ?_⟩ <;> simp only [G, q] at * <;> push_cast at * <;> omega
end Stateless

import Nunatak.Statement.Attempt
/-! # One coefficient of an accepted attempt

Steps (i) to (iii) of the proof that an accepted attempt is a pass of the stock signer, on one coefficient and over the
integers. The sum of three pieces is `q g` plus a remainder within one cell of `[0, q)`, where `g` is their rounding. If
the opened value lies in the window of the test and the product with the key is short, the remainder is the opened value
less (or plus) that product, and the nonce and the commitment are read from it. None of this needs more of the rounding
than the window of the remainder. -/
noncomputable section
namespace Nunatak
open Classical Function Common

/-- The sum of three nonce pieces is `q g` plus a remainder in `[-128, q + 128)`, modulo `8q`, for their rounding `g`. -/
theorem nonce_rem (x1 x2 x3 : ZMod (8 * q)) : ∃ N t : ℤ,
    ((x1.val + x2.val + x3.val : ℕ) : ℤ) = q * (rnd 8 16 x1 x2 x3).val + N + 8 * q * t ∧ -128 ≤ N ∧ N < q + 128 := by
  have h1 := ZMod.val_lt x1
  have h2 := ZMod.val_lt x2
  have h3 := ZMod.val_lt x3
  refine ⟨((x1.val + x2.val + x3.val : ℕ) : ℤ) - q * ((index 8 16 x1 + index 8 16 x2 + index 8 16 x3 + 1) / 2 ^ 16 : ℕ),
    ((index 8 16 x1 + index 8 16 x2 + index 8 16 x3 + 1) / 2 ^ 16 / 8 : ℕ), ?_, ?_, ?_⟩ <;>
  · simp only [rnd, index, ZMod.val_natCast, q, Nat.reducePow, Nat.reduceMul] at *
    omega

/-- The sum of three pieces of the commitment is `q w₁` plus a remainder in `[-512, q + 512)`, modulo `16q`, for their
rounding `w₁`. -/
theorem w_rem (x1 x2 x3 : ZMod (16 * q)) : ∃ N t : ℤ,
    ((x1.val + x2.val + x3.val : ℕ) : ℤ) = q * (rnd 16 14 x1 x2 x3).val + N + 16 * q * t ∧ -512 ≤ N ∧ N < q + 512 := by
  have h1 := ZMod.val_lt x1
  have h2 := ZMod.val_lt x2
  have h3 := ZMod.val_lt x3
  refine ⟨((x1.val + x2.val + x3.val : ℕ) : ℤ) - q * ((index 16 14 x1 + index 16 14 x2 + index 16 14 x3 + 1) / 2 ^ 14 : ℕ),
    ((index 16 14 x1 + index 16 14 x2 + index 16 14 x3 + 1) / 2 ^ 14 / 16 : ℕ), ?_, ?_, ?_⟩ <;>
  · simp only [rnd, index, ZMod.val_natCast, q, Nat.reducePow, Nat.reduceMul] at *
    omega

/-- Step (i): if `ψ = X₁ + X₂ + X₃ + 8e` lies in the window of (T3) and `|e| ≤ β`, the remainder of the nonce is `ψ - 8e`
over the integers. -/
theorem psi_rem (x1 x2 x3 : ZMod (8 * q)) {psi : Fq} {e : ℤ}
    (hpsi : psi = ((x1.val + x2.val + x3.val : ℕ) : Fq) + 8 * (e : Fq)) (e0 : -196 ≤ e) (e1 : e ≤ 196)
    (l : 1696 ≤ psi.val) (h : psi.val < q - 1696) :
    ∃ t : ℤ, ((x1.val + x2.val + x3.val : ℕ) : ℤ) = q * (rnd 8 16 x1 x2 x3).val + ((psi.val : ℤ) - 8 * e) + 8 * q * t := by
  obtain ⟨N, t, hS, hN0, hN1⟩ := nonce_rem x1 x2 x3
  have hp : (psi.val : ℤ) = (((x1.val + x2.val + x3.val : ℕ) : ℤ) + 8 * e) % (q : ℤ) := by
    rw [hpsi, show ((x1.val + x2.val + x3.val : ℕ) : Fq) + 8 * (e : Fq) =
      ((((x1.val + x2.val + x3.val : ℕ) : ℤ) + 8 * e : ℤ) : Fq) by push_cast; ring, ZMod.val_intCast]
  refine ⟨t, ?_⟩
  simp only [q] at *
  omega

/-- Step (ii): with `U` the sum of the dithers `X_K mod 8` and `m` the sum of the masks, the nonce
`y = Σ (⌊X_K/8⌋ - m_K) - 2G g - G` satisfies `y + e ≡ z` for `z = (ψ + g - U)/8 - G - m`, which is exact, lies in
`[-524076, 524077]`, and gives back `ψ = 8 (z + m + G) + U - g`. -/
theorem nonce_z (x1 x2 x3 : ZMod (8 * q)) {psi : Fq} {e m : ℤ}
    (hpsi : psi = ((x1.val + x2.val + x3.val : ℕ) : Fq) + 8 * (e : Fq)) (e0 : -196 ≤ e) (e1 : e ≤ 196)
    (l : 1696 ≤ psi.val) (h : psi.val < q - 1696) (m0 : -513 ≤ m) (m1 : m ≤ 510) :
    let g : ℤ := (rnd 8 16 x1 x2 x3).val
    let U : ℤ := ((x1.val % 8 : ℕ) : ℤ) + ((x2.val % 8 : ℕ) : ℤ) + ((x3.val % 8 : ℕ) : ℤ)
    let z : ℤ := ((psi.val : ℤ) + g - U) / 8 - G - m
    z ≤ 524077 ∧ -524076 ≤ z ∧ 8 * (z + m + G) + U - g = psi.val ∧
      ∃ n : ℤ, ((x1.val / 8 : ℕ) : ℤ) + ((x2.val / 8 : ℕ) : ℤ) + ((x3.val / 8 : ℕ) : ℤ) - m - 2 * G * g - G + e =
        z + q * n := by
  obtain ⟨t, ht⟩ := psi_rem x1 x2 x3 hpsi e0 e1 l h
  have hg := ZMod.val_lt (rnd 8 16 x1 x2 x3)
  dsimp only
  refine ⟨?_, ?_, ?_, t, ?_⟩ <;> simp only [G, q] at * <;> omega

/-- Step (iii), first half: if `ψ' = X'₁ + X'₂ + X'₃ - 16e` lies in the window of (T1) and `|e| ≤ β`, the remainder of
the commitment is `ψ' + 16e` over the integers. -/
theorem psi'_rem (x1 x2 x3 : ZMod (16 * q)) {psi' : Fq} {e : ℤ}
    (hpsi : psi' = ((x1.val + x2.val + x3.val : ℕ) : Fq) - 16 * (e : Fq)) (e0 : -196 ≤ e) (e1 : e ≤ 196)
    (l : 3648 ≤ psi'.val) (h : psi'.val < q - 3648) :
    ∃ t : ℤ, ((x1.val + x2.val + x3.val : ℕ) : ℤ) = q * (rnd 16 14 x1 x2 x3).val + ((psi'.val : ℤ) + 16 * e) + 16 * q * t := by
  obtain ⟨N, t, hS, hN0, hN1⟩ := w_rem x1 x2 x3
  have hp : (psi'.val : ℤ) = (((x1.val + x2.val + x3.val : ℕ) : ℤ) - 16 * e) % (q : ℤ) := by
    rw [hpsi, show ((x1.val + x2.val + x3.val : ℕ) : Fq) - 16 * (e : Fq) =
      ((((x1.val + x2.val + x3.val : ℕ) : ℤ) - 16 * e : ℤ) : Fq) by push_cast; ring, ZMod.val_intCast]
  refine ⟨t, ?_⟩
  simp only [q] at *
  omega

/-- Step (iii), second half: let the pieces be `X'_K = 16 b_K + u'_K`, with `8G` added to the third, and `m` the sum of
the masks `m'`. Then `Σ b_K - m - e ≡ G w₁ + r` for `r = (V - U')/16 - m`, where `V = ψ' + w₁ - 8G` and `U'` is the sum
of the dithers. The division is exact, `r` lies between `r⁻ = ⌈(V - 429)/16⌉` and `r⁺ = ⌊(V + 432)/16⌋` and within
`γ₂ - β` of zero, and `ψ' = 16 (r + m) + U' + 8G - w₁`. -/
theorem w_low (x1 x2 x3 : ZMod (16 * q)) (b1 b2 b3 u1 u2 u3 : ℕ) {psi' : Fq} {e m : ℤ}
    (h1 : x1.val = (16 * b1 + u1) % (16 * q)) (h2 : x2.val = (16 * b2 + u2) % (16 * q))
    (h3 : x3.val = (16 * b3 + u3 + 8 * G) % (16 * q)) (hu1 : u1 < 16) (hu2 : u2 < 16) (hu3 : u3 < 16)
    (hpsi : psi' = ((x1.val + x2.val + x3.val : ℕ) : Fq) - 16 * (e : Fq)) (e0 : -196 ≤ e) (e1 : e ≤ 196)
    (l : 3648 ≤ psi'.val) (h : psi'.val < q - 3648) (m0 : -27 ≤ m) (m1 : m ≤ 24) :
    let w : ℤ := (rnd 16 14 x1 x2 x3).val
    let V : ℤ := psi'.val + w - 8 * G
    let U : ℤ := u1 + u2 + u3
    let r : ℤ := (V - U) / 16 - m
    r ≤ 261687 ∧ -261686 ≤ r ∧ -((429 - V) / 16) ≤ r ∧ r ≤ (V + 432) / 16 ∧ 16 * (r + m) + U + 8 * G - w = psi'.val ∧
      ∃ n : ℤ, ((b1 + b2 + b3 : ℕ) : ℤ) - m - e = G * w + r + q * n := by
  obtain ⟨t, ht⟩ := psi'_rem x1 x2 x3 hpsi e0 e1 l h
  have hw := ZMod.val_lt (rnd 16 14 x1 x2 x3)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, t + ((16 * b1 + u1) / (16 * q) + (16 * b2 + u2) / (16 * q) +
    (16 * b3 + u3 + 8 * G) / (16 * q) : ℕ), ?_⟩ <;> simp only [G, q] at * <;> omega
end Nunatak

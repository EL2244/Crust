import Common.KeyOnly.Statement
import Common.Tools.RingConj

/-! # Serac: constants, the table of the nonce, the coin and the test on one number

Serac is Moulin's test on cores (proofs/serac.md). This file holds sections 1, 2 and 4 of that proof: the constants, the
distribution of a nonce and of a coin, the number that opens after the message, and the verdict. All maps are functions of
values. Shares, parties and messages come in the other files. -/
noncomputable section
namespace MoulinCores
open Common Common.Negacyclic Finset Classical
open scoped ENNReal

/-- A challenge, by its coefficients. -/
abbrev Chal := Fin 256 → ℤ
/-- One of the 1,536 coefficients of `w`. -/
abbrev Place := Fin (6 * 256)
/-- The modulus `P` of the test, a prime of 48.4 bits. The claims on the ideal steps do not read that it is prime. The premises on rings for
messages do. -/
abbrev prime : ℕ := 330 * 2 ^ 17 * q + 1
abbrev Fp := ZMod prime
/-- The ring in which a nonce is shared. -/
abbrev Short := ZMod (2 ^ 17)
/-- The pieces of a shared random value that the adversary knows, one for each seed. There are fewer than `2^23` seeds, and
a piece that is not used is zero. -/
abbrev Pieces (β : Type) := Fin (2 ^ 23) → β

/-! ## Constants, for the scale `k` -/
section Constants
variable (k : ℕ)
/-- The step `Δ` of the nonce. -/
def stepSize : ℝ := k * q / 2 ^ 17
/-- The integer `g`. -/
def gain : ℕ := 330 * 2 ^ 16 / k
/-- The circle `L`, in nats. -/
def circle : ℝ := 2 ^ 17 / (9 * stepSize k)
/-- The level `Λ = 9.05 B`, with `B = 843/3Δ`. -/
def level : ℝ := 9.05 * (843 / (3 * stepSize k))
/-- `V_s`, the part of the noise that smooths the grid of the nonce. -/
def smoothing : ℝ := 1.7 * stepSize k ^ 2
/-- The least deviations `√V₁` and `√V₂` of a signer's noise, if `h₀` signers are surely honest. -/
def deviation (h₀ : ℕ) : ℝ × ℝ := (√((smoothing k + 32 * 1183 ^ 2) / h₀), √(1200 ^ 2 / h₀))
end Constants

/-! ## The table and the coin -/
/-- The distribution with masses in proportion to the integers `w`. `Alias` says that an alias table draws it from fair bits. -/
def byMass {n : ℕ} (w : Fin (n + 1) → ℕ) : PMF (Fin (n + 1)) :=
  let f : Fin (n + 1) → ℝ≥0∞ := fun j => w j
  if h : tsum f ≠ 0 ∧ tsum f ≠ ⊤ then .normalize f h.1 h.2 else pure 0
/-- Masses that total `2^b`: `w j` at each `j > 0`, and the rest at 0. -/
def restAtZero {n : ℕ} (b : ℕ) (w : Fin (n + 1) → ℕ) (j : Fin (n + 1)) : ℕ := if j = 0 then 2 ^ b - ∑ i with i ≠ 0, w i else w j
/-- The masses of the magnitudes 0 to 31, in units of `2^-65`: those of the size of a discrete Gaussian of variance 9, rounded down. -/
def magnitudes : Fin 32 → ℕ := restAtZero 65 fun m => ⌊2 ^ 65 * (2 * (gauss 3 0 (m.val : ℤ)).toReal)⌋₊
/-- One place of a nonce: a magnitude with a fair sign. -/
def entry : PMF ℤ := do let m ← byMass magnitudes; let s ← unif Bool; pure (if s then -(m.val : ℤ) else m.val)
/-- The table `p`: a nonce has 1,280 independent places. -/
def table : PMF (Vec 5 ℤ) := each _ fun _ => entry
/-- The nearest integer. -/
def nearest (x : ℝ) : ℕ := ⌊x + 1 / 2⌋₊
/-- The masses of digit `i` of the coin, in units of `2^-51` (four bits name a cell and 47 are compared). -/
def digitMasses (k : ℕ) (i : Fin 10) : Fin 16 → ℕ :=
  let w (j : Fin 16) : ℝ := Real.exp (-(16 ^ i.val * j.val * circle k / 2 ^ 41))
  restAtZero 51 fun j => nearest (2 ^ 51 * w j / ∑ l, w l)
/-- The masses of the top bit, in units of `2^-47` (one comparison of 47 bits, with no cell). -/
def topMasses (k : ℕ) : Fin 2 → ℕ := restAtZero 47 fun _ => nearest (2 ^ 47 * Real.exp (-(circle k / 2)))
/-- The coin `E`: ten digits of four bits and a top bit, which clears the bits 29 to 39. -/
def coin (k : ℕ) : PMF ℕ := do
  let d ← each 10 fun i => byMass (digitMasses k i); let top ← byMass (topMasses k)
  let e := ∑ i, 16 ^ i.val * (d i).val
  pure (if top = 1 then 2 ^ 40 + e % 2 ^ 29 else e)

/-! ## Tests on the key and the challenge -/
/-- `∑ x_l s_l*`. It is `u` for a nonce `x` and `s = s₁`, and `Γ` for `x = s = s₁`. -/
def cross (x s : Vec 5 ℤ) : Fin 256 → ℤ := ∑ l, mul (elt x l) (conj (elt s l))
/-- The sum of the squares of the coefficients 1 to 127. -/
def sideSquares (a : Fin 256 → ℤ) : ℤ := ∑ i : Fin 256 with 1 ≤ i.val ∧ i.val ≤ 127, a i ^ 2
/-- The key test, on `Γ`. -/
def KeyTest (s₁ : Vec 5 ℤ) : Prop := cross s₁ s₁ 0 ≤ 9125 ∧ sideSquares (cross s₁ s₁) ≤ 10212485
/-- The filter on challenges. -/
def Admitted (c : Chal) : Prop := sideSquares (mul c (conj c)) ≤ 1700
/-- An admitted value with at most 49 coefficients `±1` and zeros elsewhere, as SampleInBall gives. -/
def Fit (c : Chal) : Prop := Admitted c ∧ (∀ i, |c i| ≤ 1) ∧ ∑ i, |c i| ≤ 49

/-! ## Nonces and kits -/
/-- What the adversary knows of the mask `r` of `u`: its own pieces, and the opened value `e_u = u - r`. -/
structure Cover where (known : Pieces (Fin 256 → Short)) (reply : Fin 256 → Short)
/-- A nonce `x` with the hidden piece of `r`. -/
structure Nonce extends Cover where (x : Vec 5 ℤ) (hidden : Fin 256 → Short)
/-- A kit: the pieces of `r̂` and the coin. -/
structure Kit where (known : Pieces Fp) (hidden : Fp) (coin : ℕ)
/-- `⌊P v/2^17⌉`. -/
def up (v : Short) : ℕ := (prime * v.val + 2 ^ 16) / 2 ^ 17
/-- `⌊2^41 v/P⌋`. -/
def down (v : Fp) : ℕ := 2 ^ 41 * v.val / prime
/-- `û`, the second form of `u`: each piece and the reply are scaled alone. -/
def Nonce.product (n : Nonce) (i : Fin 256) : Fp := (∑ U, up (n.known U i) + up (n.hidden i) + up (n.reply i) : ℕ)
/-- `r̂`. -/
def Kit.mask (κ : Kit) : Fp := ∑ U, κ.known U + κ.hidden
/-- The top six bits of `o = ϱ + E` modulo `2^41`, which name the one cell bit that is 1. -/
def Kit.cell (κ : Kit) : ℕ := (∑ U, down (κ.known U) + down κ.hidden + κ.coin) % 2 ^ 41 / 2 ^ 35
/-- `T(c) = ⟨c, û⟩ + g ⟨c c*, Γ⟩`. -/
def statistic (k : ℕ) (s₁ : Vec 5 ℤ) (n : Nonce) (c : Chal) : Fp :=
  ∑ i, c i * n.product i + gain k * (∑ i, mul c (conj c) i * cross s₁ s₁ i : ℤ)
/-- `j₀(D)`. -/
def firstCell (k : ℕ) (D : Fp) : ℤ := ⌈64 * ((D.val : ℝ) / prime + level k / circle k)⌉
/-- The verdict `b(D) = 1`: the cell is one of the 33 from `j₀` on, modulo 64. -/
def Kit.Passes (κ : Kit) (k : ℕ) (D : Fp) : Prop := (κ.cell - firstCell k D) % 64 ≤ 32

/-! ## The public chance of a pass -/
/-- `ω/L`: the gap to the first cell, the roundings of known pieces and of the reply, and half a step for the hidden piece. -/
def slack (k : ℕ) (r : Cover) (known : Pieces Fp) (c : Chal) (D : Fp) : ℝ :=
  let off (v : Short) : ℝ := up v - prime * v.val / 2 ^ 17
  (firstCell k D / 64 - D.val / prime - level k / circle k) + (∑ i, c i * (∑ U, off (r.known U i) + off (r.reply i))) / prime +
    (∑ U, Int.fract ((2 : ℝ) ^ 41 * (known U).val / prime) + 1 / 2) / 2 ^ 41
/-- `p̄ = exp(-Λ - ω)`. It reads no secret. -/
def passRate (k : ℕ) (r : Cover) (known : Pieces Fp) (c : Chal) (D : Fp) : ℝ := Real.exp (-level k - circle k * slack k r known c D)
/-- The log-ratio `θ(x)` for the shift `ν`. -/
def logRatio (k : ℕ) (ν x : Vec 5 ℤ) : ℝ :=
  -(2 * stepSize k * (∑ i, x i * ν i : ℤ) + (∑ i, ν i ^ 2 : ℤ)) / (18 * stepSize k ^ 2)

end MoulinCores

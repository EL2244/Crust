import Glaze.Statement.Chain
import Pingo.Coin.Statement.Coin
import Pingo.Scores.Statement.Shells
import Pingo.Masks.Statement.Game

/-! # Pingo: the terms of the theorem

The theorem bounds a forger's chance by a sum of statistical terms and of advantages under factors and powers. This file
writes each term as proofs/pingo.md prints it, as a function of the counts, the row and the advantages. It also holds the last
column of Table 2, from which the price of the integer masks is read, and the computed figures of each row.

A *pool* holds *blocks* of *attempts*, and a signature uses one attempt. The *lack* is the mass that the secret coin of an attempt
lacks against a geometric distribution, and the *tilt* is the step of the proof that adds it. A *kept piece* is a summand of an
integer mask that the adversary cannot compute. A *latent* is the secret normal vector behind a nonce and its score, and a *heavy
draw* is a draw from the lack.

`bits x` is `2^{-x}`, `es` is the smoothing factor `e_s = (1 + 2⁻¹¹⁰)/(1 - 2⁻¹¹⁰)`, `cutFactor` is `e_c = (1 - 2⁻⁸⁶)⁻¹`, and `eps` is
`ε = 2^{-42.7}`, the relative error of the masses of the coin. The numbers `Z`, `J`, `s_block` and
`s_pool`, the terms of Lemma K and the advantages are fields, so a claim that needs their sizes names them as premises. -/
noncomputable section
namespace Pingo.Bound
open Real
open Glaze.Terms (bits es)
open Pingo.Scores (cutFactor)
open Pingo.Coin (Row rows eps)

/-- The sizes, counts, figures, orders and advantages in the theorem. -/
structure Terms where
  /-- `T` signers, at most `f` corrupt parties and `T'` active signers. -/
  (T f active : ℕ)
  /-- `Q_h` counts the calls of all oracles by anyone, honest parties included, each once for every 64 bytes of its input.
  `Q_n` counts the runs of step 1 by honest signers over all keys. `Q_p`, `Q_a` and `Q_s` count, under one key, the pools with honest
  roots, the attempts of the pools with an honest point of the toss, and the blocks with an honest proof or answer. Steps that
  refuse count too. -/
  (Qh Qn Qp Qa Qs : ℕ)
  /-- The number of key generations among which the adversary can choose. -/
  R : ℕ
  /-- `Z`, one plus a bound on the mean mass of the lack. -/
  Z : ℝ
  /-- `J` of Lemma 3, or a bound on it. -/
  J : ℝ
  /-- Bounds on the sums of `D²/W²` over the entries that honest signers mask for one block and for one pool. -/
  (sBlock sPool : ℝ)
  /-- `ε_once^K`, `ε_run^K`, `η_K` and `Λ_K` of Lemma K. -/
  (onceK runK ηK ΛK : ℝ)
  /-- The orders `α₁` and `α'`. -/
  (α₁ α' : ℝ)
  /-- `Adv_K` is an advantage against MLWE: on the ten rows with a ramp key, with continuous errors at the variances
  `7.2² - 2⁻¹⁸` and `1.475² - 2⁻¹⁸`, and on the six other rows at ML-DSA-65's own instance. `Adv_ST` is an advantage against
  SelfTargetMSIS of ML-DSA-65, in the form with the two steps of hashing of FIPS 204, for a solver with `Q = Q_h + 2²⁵ Q_a` calls.
  The published form with one oracle lies about `Q² 2⁻³⁸⁴` away, and no term here holds this bridge. -/
  (advK advST : ℝ)

namespace Terms
variable (t : Terms)

/-- The cost of Game 1. -/
def digests : ℝ := (t.Qn : ℝ) ^ 2 * bits 257 + t.Qh * bits 448 + 3 * (t.Qh : ℝ) ^ 2 * bits 513
/-- `ε_once`. -/
def once : ℝ := t.onceK + t.digests
/-- `ε_run`. -/
def run : ℝ := t.runK + t.Qh * bits 254.9
/-- `ε_coin` of Theorem C. -/
def coin : ℝ := t.Qh * bits 252 + (t.Qh : ℝ) ^ 2 * bits 512
/-- `ε_chk`. -/
def chk : ℝ := bits 219 + t.Qh * bits 251.8 + t.Qs * t.active * bits 159 + t.Qs * bits 240 + t.Qa * t.f * bits 169.9
/-- `ε_mid`. -/
def mid : ℝ := t.Qa * es * (t.Qh + 64 * t.Qa) * bits 6000 + t.Qa * bits 350
/-- `ε_post`. -/
def post : ℝ := t.Qa * bits 368 + bits 417
/-- `c₀`. -/
def c₀ : ℝ := 0.51 * t.J * (t.Qs * t.sBlock + t.Qp * t.sPool)
/-- `Λ_fix` of Lemma F. -/
def Λfix : ℝ := t.Qa * t.active * bits 81.6
/-- `Λ_s`. -/
def Λs : ℝ := t.Λfix + t.ΛK + t.Qs * ((t.active : ℝ) ^ 2 - t.active + t.f + 1) * 1280 * bits 105.1
/-- The factors in `ε_core`. -/
def factor : ℝ :=
  t.Z ^ t.Qa * cutFactor ^ (t.active * t.Qa) * es ^ ((2 * t.active + 2) * t.Qa) * exp (0.51 * t.Qs * t.α' * eps ^ 2)
/-- `ε_core`. -/
def core : ℝ := t.mid + t.factor * (t.post + t.ηK * (t.advK + t.advST)) ^ (1 - 1 / t.α')
/-- The factors and powers of Games 5 and 6 around a value `x` in the place of `ε_core`. -/
def outer (x : ℝ) : ℝ := exp (t.α₁ * t.c₀ + bits 9) * (exp t.Λs * x ^ (1 - bits 14)) ^ (1 - 1 / t.α₁)
/-- The bound for one of the `R` keys. -/
def perKey : ℝ := t.run + t.coin + t.chk + t.outer t.core
/-- The theorem's bound. -/
def bound : ℝ := t.once + t.R * t.perKey

/-- The caps on the sizes and counts: `T' ≤ T ≤ 17`, `f ≤ 8`, `Q_h ≤ 2¹⁸⁰`, `Q_n ≤ 2⁶⁴`, `Q_p ≤ 2⁶²`, `Q_a ≤ 2⁷²` and `Q_s ≤ 2⁶⁴`. -/
structure Caps : Prop where
  T : t.T ≤ 17
  active : t.active ≤ t.T
  f : t.f ≤ 8
  Qh : t.Qh ≤ 2 ^ 180
  Qn : t.Qn ≤ 2 ^ 64
  Qp : t.Qp ≤ 2 ^ 62
  Qa : t.Qa ≤ 2 ^ 72
  Qs : t.Qs ≤ 2 ^ 64
end Terms

/-! ## The terms of Lemma K -/

/-- The counts and advantages in the additive terms of Lemma K. -/
structure Keys where
  /-- `N` parties, `c` of them corrupt, and at most `R₀` runs of one honest party. -/
  (N c R₀ : ℕ)
  /-- The advantages against ML-DSA-87 and ML-KEM-1024. -/
  (euf cca : ℝ)

namespace Keys
variable (k : Keys) (Qh : ℕ)

/-- `n_e = R₀ (N - c) (N - c - 1)`. -/
def ciphertexts : ℕ := k.R₀ * (k.N - k.c) * (k.N - k.c - 1)
/-- `ε_once^K`. -/
def once : ℝ := (k.N - k.c : ℕ) * k.euf + k.ciphertexts * (k.cca + bits 174) + Qh * bits 255 + (Qh : ℝ) ^ 2 * bits 511 +
  (k.N : ℝ) ^ 3 * (k.R₀ : ℝ) ^ 2 * bits 256
/-- What `ε_once^K` gains if a party hashes its fresh values from one string for each run. -/
def oneSeed : ℝ := k.N * (k.R₀ + 1) * Qh * bits 512 + (k.N : ℝ) ^ 2 * (k.R₀ + 1) ^ 2 * bits 512
/-- `ε_run^K`. -/
def run : ℝ := Qh * bits 256 + (k.N : ℝ) ^ 2 * bits 512
end Keys

/-! ## Table 2 and the price of the masks -/

/-- A class of entries of a proof: their number, their size `m`, and the bound on the sum of `D²/4^m` over the class, for the
distance `D` of an honest entry from its centre. -/
structure Class where
  count : ℕ
  size : ℕ
  sum : ℝ

/-- Table 2 without `κ`: the direction, `u`, the wrap, the shell bits, the radius, the pad, the product, the gap with `y₁`, the
halves, the carry, the squares for (R1), the first and the other squares for (R3), the squares for (R4), those for (R5) and
(R6), `y₂` and `z`. -/
def table : Fin 17 → Class := ![⟨257, 9, 256.51⟩, ⟨1, 31, 1⟩, ⟨1, 0, 1⟩, ⟨15, 0, 1⟩, ⟨1, 15, 1.01⟩, ⟨1, 19, 1⟩, ⟨1, 57, 0.97⟩,
  ⟨2, 63, 5.88⟩, ⟨13, 0, 13⟩, ⟨1, 0, 1⟩, ⟨3, 9, 4⟩, ⟨1, 31, 3⟩, ⟨3, 16, 3.47⟩, ⟨3, 15, 4.41⟩, ⟨6, 11, 1.97⟩, ⟨1, 32, 2.43⟩,
  ⟨1, 33, 2.43⟩]

/-- The number of entries of a proof. -/
def entries : ℕ := ∑ c, (table c).count

/-- The bound on the sum of `D²/4^m` over a proof. -/
def proofSum : ℝ := ∑ c, (table c).sum

/-- The same bound where each distance is split between two pieces, whose squares sum to at most `(D² + 1)/2`. -/
def halvedSum : ℝ := ∑ c, ((table c).sum + (table c).count / 4 ^ (table c).size) / 2

/-- The number of distinct active sets of a pool that can hold one signer: six at most on a small family, one if all
signers are active, and else `T'` of the `T` sets of `T'` signers in a row. -/
def turns (ρ : Row) : ℕ := if ρ.key = .family then 6 else if ρ.active = ρ.T then 1 else ρ.active

/-- The last line of Table 2, `B̃²/(49 · 4¹⁴)`, for the 128 coefficients of `κ`. -/
def kappaSum (ρ : Row) : ℝ := (ρ.Bt : ℝ) ^ 2 / (49 * 4 ^ 14)

/-- `s_block`: at most `min(T', T - f)` honest provers with one kept piece for each mask, or at most `T'` with two. The step
of a mask is `W = 2^{m + 43}`. -/
def sBlock (ρ : Row) : ℝ := max ((min ρ.active (ρ.T - ρ.f) : ℕ) * proofSum) (ρ.active * halvedSum) / 4 ^ 43

/-- `s_pool`: at most `T - f` honest signers with one kept piece for each mask, or at most `T` with two, each with one `κ` for
each active set that holds it. -/
def sPool (ρ : Row) : ℝ :=
  turns ρ * max ((ρ.T - ρ.f : ℕ) * kappaSum ρ) (ρ.T * ((kappaSum ρ + 128 / 4 ^ 14) / 2)) / 4 ^ 43

/-- A bound on the number of kept pieces in `Q_s` blocks and `Q_p` pools. -/
def pieces (ρ : Row) (Qs Qp : ℕ) : ℕ := 2 * (Qs * ρ.active * entries + Qp * ρ.T * turns ρ * 128)

/-! ## The computed figures of each row -/

/-- Three figures of a row, rounded to nearest, and an order for the masks. The first is printed in Table 5. The second and the
third are the output of the program behind the ranges that proofs/pingo.md prints, and the order is chosen here. -/
structure Printed where
  /-- `10³ Q_a (Z - 1)` at `Q_a = 2⁷²`, the last column of Table 5. -/
  lack3 : ℕ
  /-- `-10 log₂ c₀` at the caps. -/
  mask1 : ℕ
  /-- The loss of the reduction at `2⁻¹⁹²`, in hundredths of a bit. -/
  lost2 : ℕ
  /-- An order `α₁` near the best one. -/
  order : ℕ

/-- The rows with their figures. -/
def lines : List (Row × Printed) := rows.zip [⟨245, 161, 51, 3050⟩, ⟨127, 161, 34, 3050⟩, ⟨131, 161, 35, 3090⟩,
  ⟨162, 161, 40, 3050⟩, ⟨190, 156, 46, 2600⟩, ⟨155, 157, 41, 2670⟩, ⟨225, 153, 53, 2330⟩, ⟨146, 154, 42, 2390⟩,
  ⟨194, 149, 53, 2000⟩, ⟨196, 145, 56, 1750⟩, ⟨224, 160, 49, 2980⟩, ⟨242, 160, 51, 2960⟩, ⟨218, 160, 48, 2930⟩,
  ⟨207, 159, 47, 2860⟩, ⟨196, 157, 47, 2660⟩, ⟨261, 154, 59, 2370⟩]

/-- The terms lie on the row `ρ` and under the caps, `J` is the constant of Lemma 3, the sums of `D²/W²` are at most those of
Table 2, `η_K ≤ 1 + 2^{-13.9}` and `Λ_K ≤ 2⁻⁶⁶`. -/
structure Terms.OnRow (t : Terms) (ρ : Row) : Prop where
  caps : t.Caps
  sizes : t.T = ρ.T ∧ t.f = ρ.f ∧ t.active = ρ.active
  Z : 1 ≤ t.Z
  J : t.J = Masks.J
  sBlock : 0 ≤ t.sBlock ∧ t.sBlock ≤ Bound.sBlock ρ
  sPool : 0 ≤ t.sPool ∧ t.sPool ≤ Bound.sPool ρ
  ηK : 0 ≤ t.ηK ∧ t.ηK ≤ 1 + bits 13.9
  ΛK : 0 ≤ t.ΛK ∧ t.ΛK ≤ bits 66

/-- The terms lie on a row, `Q_a (Z - 1)` is at most the computed figure of that row plus the half unit of its rounding, and the
orders are `α' = 26,900` and the `α₁` of the row. -/
structure Terms.OnLine (t : Terms) (x : Row × Printed) : Prop where
  row : t.OnRow x.1
  lack : t.Qa * (t.Z - 1) ≤ (x.2.lack3 + 0.5) / 1000
  orders : t.α₁ = x.2.order ∧ t.α' = 26900

end Pingo.Bound

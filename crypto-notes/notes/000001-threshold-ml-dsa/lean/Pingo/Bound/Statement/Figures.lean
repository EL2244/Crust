import Pingo.Bound.Statement.Chain
import Pingo.Squares.Statement.Entries

/-! # Pingo: the figures of the theorem

The claims here are arithmetic. They check the sums inside the games, the bounds `s_block` and `s_pool` that Game 5 reads
off Table 2 of proofs/pingo.md, and the figures that the proof there reads off the bound. The bounds of Table 2 on honest entries (`Squares.Table`),
the bound on `κ` from the key check and the prices of the samplers are premises. So are the size of `Z` and the tail at 7.3
nats in this file, and `Statement/Size` bounds both.

The figures of a row are rounded to nearest, so a claim on a row allows half a unit of the last digit. `Chain` reads `GameFour`,
`Tails` and the first item of `OtherGames`. `Masks.Counted` leads from sums by blocks and pools to the total in `Masked`. No
claim joins `KeyFigures` to the bounds on `η_K` and `Λ_K` in `OnRow`. -/
noncomputable section
namespace Pingo.Bound
open Real
open Glaze.Terms (bits es)
open Pingo.Scores (cutFactor)
open Pingo.Coin (Row rows eps)

/-! ## Game 5: the sums over a block and over a pool -/

/-- An entry of a proof with the shared values `s`, as Game 5 reads it: its size, its distance from its centre, and whether
two pieces of its mask are kept. -/
def proofEntry (known : Fin 13 → ℤ) (s : Relation.Shared ℤ) (two : Bool) (e : Relation.Entry) : Masks.Entry :=
  ⟨e.size, Squares.distance known s e, two⟩

/-- A coefficient of `κ`, as Game 5 reads it. -/
def kappaEntry (κ : Fin 128 → ℤ) (two : Bool) (j : Fin 128) : Masks.Entry := ⟨Relation.kappaSize, κ j, two⟩

/-- **`s_block` and `s_pool` from Table 2.** A proof has 311 entries, and the bounds of the table sum to under 305.
1. Take the proofs of `n` honest provers of a block, each within the table, with `n ≤ min(T', T - f)` on one kept piece or
   `n ≤ T'` on two. Their squared shifts sum to at most `s_block`, and they keep at most `2 T' · 311` pieces.
2. Take `n` honest signers of a pool, with `n ≤ T - f` on one kept piece or `n ≤ T` on two, each with one `κ` for each active set
   that holds it, whose squares sum to at most `B̃²/49`. Their squared shifts sum to at most `s_pool`, and they keep at most
   `2 T · 128` pieces for each active set. On the rows each coefficient is at most `2^{m + 4}` in size. -/
def Sums : Prop := Fintype.card Relation.Entry = entries ∧ entries = 311 ∧ proofSum < 305 ∧ ∀ (ρ : Row) (n : ℕ) (two : Bool),
  (∀ (known : Fin n → Fin 13 → ℤ) (s : Fin n → Relation.Shared ℤ), (∀ i, Squares.Table (known i) (s i)) →
    n ≤ (if two then ρ.active else min ρ.active (ρ.T - ρ.f)) →
    ∑ i, ∑ e, (proofEntry (known i) (s i) two e).square ≤ sBlock ρ ∧
    ∑ i, ∑ e, (proofEntry (known i) (s i) two e).pieces ≤ 2 * (ρ.active * entries)) ∧
  ∀ κ : Fin n → Fin (turns ρ) → Fin 128 → ℤ, (∀ i u, ∑ j, (κ i u j : ℝ) ^ 2 ≤ (ρ.Bt : ℝ) ^ 2 / 49) →
    n ≤ (if two then ρ.T else ρ.T - ρ.f) →
    ∑ i, ∑ u, ∑ j, (kappaEntry (κ i u) two j).square ≤ sPool ρ ∧
    ∑ i, ∑ u, ∑ j, (kappaEntry (κ i u) two j).pieces ≤ 2 * (ρ.T * turns ρ * 128) ∧
    (ρ ∈ rows → ∀ i u j, |κ i u j| ≤ 2 ^ (Relation.kappaSize + 4))

/-- **The price of the masks.** On each row `c₀` is at most the computed power of two, up to its rounding, and so at most
`2^{-14.48}`. It is at least `2^{-16.2}` at the cap on `Q_s` and the sum of the table. There are at most `2^{77.6}` kept pieces. -/
def MaskFigures : Prop := ∀ x ∈ lines, ∀ t : Terms, t.OnRow x.1 →
  t.c₀ ≤ bits ((x.2.mask1 - 0.5) / 10) ∧ t.c₀ ≤ bits 14.48 ∧ (t.Qs = 2 ^ 64 → t.sBlock = sBlock x.1 → bits 16.2 ≤ t.c₀) ∧
  pieces x.1 t.Qs t.Qp ≤ (2 : ℝ) ^ (77.6 : ℝ)

/-! ## The sums inside the games -/

/-- **Game 4.** The terms in `Q_h` sum to at most `2 · 2⁻²⁵³ + 2 · 2⁻²⁵⁶ + 2 · 2⁻³⁸⁴ + 2⁻⁴²⁹` for each call, which is under
`2^{-251.8}`. The terms for field values stay under `2⁻²⁴⁰` for each block. The five changes cost at most `ε_chk`. -/
def GameFour : Prop :=
  bits 254 + (bits 384 + bits 256 + bits 254) + bits 256 + bits 439 + (bits 253 + bits 384) + bits 430 ≤
    2 * bits 253 + 2 * bits 256 + 2 * bits 384 + bits 429 ∧
  2 * bits 253 + 2 * bits 256 + 2 * bits 384 + bits 429 ≤ bits 251.8 ∧
  ∀ t : Terms, t.Caps → t.active * bits 245 + 2 * t.values * (19 * bits 255) ≤ bits 240 ∧
    ∑ i, t.change i ≤ t.chk

/-- **The other games.**
1. The costs inside Games 1, 2 and 7 stay under those of Table 3.
2. Game 2: under each of two labels with `2⁷⁷` inputs of 64 bytes, each of them a call, a call meets an input or two inputs are
   equal, at under `2⁷⁹ Q_h 2⁻⁵¹²` in all.
3. Game 7: a tail of `2⁻³⁵²` at 7.3 nats for independent draws, the threshold that code/calc/variants/pingo_tilt.py tests, stays under `2⁻³⁵⁰`
   after the factors of `h ≤ T'` honest signers and `f` cheaters.
4. Games 8 and 9: the factor `1 + 10⁻⁵` in `Z` covers the error of the coin, the rounding of `f` rotations and the errors of
   18 computed masses. -/
def OtherGames : Prop := ∀ t : Terms, t.Caps →
  (t.clashes ≤ t.digests ∧ t.guesses ≤ t.Qh * bits 254.9 ∧ t.stale ≤ t.mid) ∧
  2 * (2 ^ 77 * t.Qh * bits 512 + 2 ^ 77 * t.Qh / 2 * bits 512) ≤ 2 ^ 79 * t.Qh * bits 512 ∧
  (cutFactor * es) ^ t.active * (1 + bits 21.5) ^ t.f * bits 352 ≤ bits 350 ∧
  1 - bits 30 ≤ ((1 - bits 40) / (1 + bits 40)) ^ 18 ∧ (1 + eps) * (1 + bits 21.5) ^ t.f / (1 - bits 30) ≤ 1 + 1 / 10 ^ 5

/-- **The caps of Game 9.** With `n p ≤ 0.28` the bound of `Counts` on 65 heavy draws is at most `(0.28 e/65)⁶⁵`, which is under
`2⁻⁴¹⁷`. A loop of `2¹⁸` rounds fails with chance under `2⁻³⁶⁹`. -/
def Tails : Prop := (∀ (n : ℕ) (p : ℝ), 0 ≤ p → n * p ≤ 0.28 → n.choose 65 * p ^ 65 ≤ (0.28 * exp 1 / 65) ^ 65) ∧
  (0.28 * exp 1 / 65) ^ 65 < bits 417 ∧ 0 ≤ loopFails ∧ loopFails < bits 369

/-- **The factors of Lemma K.** On a ramp `η_K = (1 + 2⁻¹⁴) e^{Λ_emb}` is under `1 + 2^{-13.9}` for `Λ_emb ≤ 2⁻¹⁰¹`, and
`Λ_K = n_V (2816 · 2^{-92.43} + 2^{-118.1})` is under `2⁻⁶⁶` for `n_V ≤ 24,990`. -/
def KeyFigures : Prop := (∀ Λ : ℝ, Λ ≤ bits 101 → (1 + bits 14) * exp Λ < 1 + bits 13.9) ∧
  ∀ n : ℕ, n ≤ 24990 → n * (2816 * bits 92.43 + bits 118.1) < bits 66

/-! ## Reading the bound -/

/-- **The figures of the rows lie in the range of the chain.** There are sixteen rows, each has
`Q_a (Z - 1) + T' Q_a 2⁻⁸⁶ ≤ 0.28`, and its terms meet `InRange`. -/
def Ranges : Prop := lines.length = 16 ∧ lines.map Prod.fst = rows ∧ ∀ x ∈ lines, ∀ t : Terms, t.OnLine x →
  t.Qa * (t.Z - 1) + t.active * t.Qa * bits 86 ≤ 0.28 ∧ t.InRange

/-- **The loss.** On each row, if the two advantages sum to `2⁻¹⁹²` or more, the last term of the bound for one key, with
`ε_mid` and `ε_post` in it, is at most this sum times two to the computed loss of the row, up to its rounding, and so at most
`2^{0.59}` times the sum. This prices one term only. The factor `R` is left out, and so are the additive terms, which lead the bound
at such advantages: `Q_s T' 2⁻¹⁵⁹` alone passes `2⁻¹⁵⁸` after one block, and lies between `2^{-93.5}` and `2^{-90.9}` at the cap. The work of
the solvers (`2⁹⁷` further calls at the cap, `2¹⁸` rounds for each attempt, 64 heavy draws, exact real samples) has no term. The
bridge to the published form of SelfTargetMSIS is left out, and it is `2⁻¹⁹⁰` for each key at `2⁹⁷` calls. The advantage against ML-KEM-1024
carries the factor `n_e` in `ε_once`, up to `2^{41.2}` at `R₀ = 2³²` and `N = 25`. -/
def Loss : Prop := ∀ x ∈ lines, ∀ t : Terms, t.OnLine x → bits 192 ≤ t.advK + t.advST →
  t.outer t.core ≤ (2 : ℝ) ^ ((x.2.lost2 + 0.5 : ℝ) / 100) * (t.advK + t.advST) ∧
  t.outer t.core ≤ (2 : ℝ) ^ (0.59 : ℝ) * (t.advK + t.advST)

/-- **The theorem on a row.** If abstract games meet the hops at terms on a row, the first chance of a win is at most
`ε_once + R (ε_run + ε_coin + ε_chk + 2^{0.59} y)` for each `y ≥ 2⁻¹⁹²` that bounds the sum of the two advantages. The bridge to the
published form of SelfTargetMSIS, `2⁻¹⁹⁰` for each key at `2⁹⁷` calls, is not in the sum. -/
def OnRows : Prop := ∀ x ∈ lines, ∀ (t : Terms) (G : Games t.R) (y : ℝ), t.OnLine x → Hops t G → 0 ≤ t.advK + t.advST →
  t.advK + t.advST ≤ y → bits 192 ≤ y →
  Glaze.win G.real ≤ t.once + t.R * (t.run + t.coin + t.chk + (2 : ℝ) ^ (0.59 : ℝ) * y)

/-- **The parts of the loss**, each by itself at a value `y ≥ 2⁻¹⁹²`: the tilt with the cut costs at most 0.38 bit, the tables
0.0145, the samplers 0.045 and the masks 0.225. -/
def Parts : Prop := ∀ x ∈ lines, ∀ t : Terms, t.OnLine x → ∀ y : ℝ, bits 192 ≤ y →
  t.Z ^ t.Qa * cutFactor ^ (t.active * t.Qa) ≤ (2 : ℝ) ^ (0.38 : ℝ) ∧
  exp (0.51 * t.Qs * t.α' * eps ^ 2) * y ^ (1 - 1 / t.α') ≤ (2 : ℝ) ^ (0.0145 : ℝ) * y ∧
  exp t.Λs * y ^ (1 - bits 14) ≤ (2 : ℝ) ^ (0.045 : ℝ) * y ∧
  exp (t.α₁ * t.c₀ + bits 9) * y ^ (1 - 1 / t.α₁) ≤ (2 : ℝ) ^ (0.225 : ℝ) * y

/-- **The loss from the common bound on the lack.** With `Q_a (Z - 1) + T' Q_a 2⁻⁸⁶ ≤ 0.28` in place of the figure of the row,
the loss is at most 0.69 bit at the orders 1,750 and 26,900. -/
def LossAtCap : Prop := ∀ ρ ∈ rows, ∀ t : Terms, t.OnRow ρ → t.Qa * (t.Z - 1) + t.active * t.Qa * bits 86 ≤ 0.28 →
  t.α₁ = 1750 → t.α' = 26900 → bits 192 ≤ t.advK + t.advST → t.outer t.core ≤ (2 : ℝ) ^ (0.69 : ℝ) * (t.advK + t.advST)

/-- The statistical terms for one key that read no call. -/
def Terms.free (t : Terms) (k : Keys) : ℝ := (k.N : ℝ) ^ 2 * bits 512 +
  (bits 219 + t.Qs * t.active * bits 159 + t.Qs * bits 240 + t.Qa * t.f * bits 169.9) +
  (t.Qa * es * (64 * t.Qa) * bits 6000 + t.Qa * bits 350) + t.post

/-- The statistical terms for one key that are linear in `Q_h`, for each call. -/
def Terms.perCall (t : Terms) : ℝ := bits 256 + bits 254.9 + bits 252 + bits 251.8 + t.Qa * es * bits 6000

/-- **The small terms for each key.** With `ε_run^K` of Lemma K and `N ≤ 25`, the five statistical terms split into a part that
reads no call, under `2^{-90.8}` and so under `2^{-90.5}`, a part linear in `Q_h`, under `Q_h 2^{-250.7}`, and the engine's
`Q_h² 2⁻⁵¹²`. With the term `Q_h 2⁻²⁵⁵` of `ε_once^K` the linear part stays under `Q_h 2^{-250.69}`, and so under `Q_h 2^{-250.6}`. The sum is
read before the factors and powers around `ε_mid` and `ε_post`, and it leaves out the bridge to the published form of
SelfTargetMSIS. -/
def SmallTerms : Prop := ∀ (t : Terms) (k : Keys), t.Caps → k.N ≤ 25 → t.runK = k.run t.Qh →
  t.run + t.coin + t.chk + t.mid + t.post = t.free k + t.Qh * t.perCall + (t.Qh : ℝ) ^ 2 * bits 512 ∧
  t.free k ≤ bits 90.8 ∧ t.free k ≤ bits 90.5 ∧ t.perCall ≤ bits 250.7 ∧ t.perCall + bits 255 ≤ bits 250.69

/-- **The terms that count once.** With `ε_once^K` of Lemma K, `ε_once` is at most `2⁻¹²⁹ + Q_h 2⁻⁴⁴⁸` for the bytes of step 1,
`Q_h² 2⁻⁵¹⁰` for digests, and the other terms of Lemma K. -/
def OnceTerms : Prop := ∀ (t : Terms) (k : Keys), t.Caps → t.onceK = k.once t.Qh →
  t.once ≤ (bits 129 + t.Qh * bits 448) + (t.Qh : ℝ) ^ 2 * bits 510 +
    ((k.N - k.c : ℕ) * k.euf + k.ciphertexts * (k.cca + bits 174) + t.Qh * bits 255 +
      (k.N : ℝ) ^ 3 * (k.R₀ : ℝ) ^ 2 * bits 256)

/-- **The whole bound with no advantage.** Take a row, the terms of Lemma K with `N ≤ 25` and at most `R₀ ≤ 2³²` runs of key
generation by one party (a cap of this claim, not of proofs/pingo.md), and all four advantages zero. Then the bound is at most
`2^{-126.5} + R 2^{-90.8}` up to `2¹²⁸` calls, and at most `2^{-74.9} + R 2^{-70.7}` up to the cap of `2¹⁸⁰` calls. The value `R = R₀` always
serves, and at `R = 2³²` these are about `2^{-58.8}` and `2^{-38.7}`. The claim holds too if parties hash their fresh values from one
string, and it leaves out the bridge to the published form of SelfTargetMSIS, which enters `Adv_ST` for each of the `R` keys. It
is `2⁻¹²⁸` at `2¹²⁸` calls and `2⁻²⁴` at `2¹⁸⁰`, so with it the bound says nothing at the cap from `R = 2²⁴` on. -/
def NoAdvantage : Prop := ∀ x ∈ lines, ∀ (t : Terms) (k : Keys), t.OnLine x → k.N ≤ 25 → k.R₀ ≤ 2 ^ 32 →
  t.onceK ≤ k.once t.Qh + k.oneSeed t.Qh → t.runK = k.run t.Qh → k.euf = 0 → k.cca = 0 → t.advK = 0 → t.advST = 0 →
  (t.Qh ≤ 2 ^ 128 → t.bound ≤ bits 126.5 + t.R * bits 90.8) ∧ t.bound ≤ bits 74.9 + t.R * bits 70.7

end Pingo.Bound

import Graupel.Statement.Circuit.Steps
import Graupel.Statement.Reductions.Caller
import Graupel.Statement.Reductions.Commitments
import Shared.Circuit.Base1Graupel
/-! # Graupel's circuit: key switches with rounding, derived keys and the last stage

The file gives three things. `Applies` is one key switch with all special primes of its key. `Derives` and `Turned`
say how a party derives 17 keys and 48 seed ciphertexts from the table. `split`, `heads` and `dot` are the last stage
and the inner products with strands, from which `ctL` and `ctB` form the encryptions under ok of the opened value v
and of 1 - b, for the accept bit b.

A polynomial in X is kept as 16 strands, where strand j holds coefficient 16 n + j at X ^ (16 n). The head of an
attempt is the part of v that does not depend on the challenge, its noise plus its mask, less a constant E₁. Junk is
any term at X ^ 16, X ^ 32, up to X ^ 240 beside a wanted value.

The steps are a transcription of the reference code. That its digits and dropped parts have coefficients of at most 1
/ 2 + 2 ^ (-30) times their modulus is a premise on the code (`Rounded`, through `Graupel.Evaluator.RunsCircuit`). It
is asked in the last stage, for the derived keys, and of one half in `Rotates`. The last stage carries no computed
bound: its noise has a fixed worst case, which the last part of the file states for the proof, for keys and rows that
are `Bounded` and key switches that meet `Rounds`. The Lean text writes `l` for a level, `sw` for the evaluator's key
switch as a function, and `holder` for the ciphertext that holds the one-hot vectors. The L of `ctL` stands for v. -/
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise
open Classical Finset Graupel.Proof.Rows
open Graupel (RQ)
open Graupel.RingOk (X)
open Graupel (junk)

/-- Each coefficient of `x` is at most 1 / 2 + 2 ^ (-30) times `q` in size. -/
def Rounded (x : RingSk) (q : ℕ) : Prop := ∃ v, RingSk.element v = x ∧ ∀ a k, |(v a k : ℝ)| ≤ (1 / 2 + 1 / 2 ^ 30) * q
/-- For each digit of the key, the product of its primes below level `l`. -/
def Name.moduli (n : Name) (l : ℕ) : List ℕ := n.rows.map fun r => (r.digit.filter (· ∈ chainPrimes.take l)).prod
/-- `c'` is the image of `c` under the map of key `n`, switched by that key at level `l` with all its special primes. The
digits and the part that the division drops are rounded. -/
def Applies (G : Ground) (n : Name) (l : ℕ) (c c' : RingSk × RingSk) : Prop := let s := n.shape.2.2.1; let P := (specials s).prod
  ∃ (d : ℕ) (D : Fin d → RingSk) (r : RingSk × RingSk), Cuts n l s (n.map c.2) D ∧ (∀ g : Fin d, Rounded (D g) ((n.moduli l).getD g 1)) ∧
    Rounded r.1 P ∧ Rounded r.2 P ∧ Congs (specials s) (gathered G n s (n.map c.1, 0) D) r ∧
    Congs (primes l 0) (P • c') (gathered G n s (n.map c.1, 0) D - r)
/-- The Euclidean norm over all embeddings. -/
def wide (x : RingSk) : ℝ := √(∑ σ : Emb, ‖σ x‖ ^ 2)
/-- The bound on the noise of one key switch at level 6, in that norm. Used in the proof alone. -/
def gain (n : Name) : ℝ := √(256 * 385 * 61440) * (1 / 2 + 1 / 2 ^ 30) * (1 + (if n.sub then s2max else smax) +
  one * n.err * (((n.moduli 6).filter (· ≠ 1)).sum : ℕ) / ((specials n.shape.2.2.1).prod : ℕ))
/-- For keys and rows within their bounds, a key switch at level 6 gives the wanted phase, with noise within `gain`. Used
in the proof alone. -/
def Gain : Prop := ∀ G h n c c', Dealt G h → Holds G h n → Applies G n 6 c c' →
  ∃ N, wide N ≤ gain n ∧ Cong (primes 6 0) (h.phase n.sub c') (n.map c.1 + n.map c.2 * n.payload h.S + N)

/-- Each row of each derived key comes from a public pair (0, k). Let Π be the product of the chain primes from the key's
level up to the working level. The number k is Π modulo the primes of the row's digit, and 0 modulo the other primes
below the working level. The map and the switch of the source act on the pair at the working level as often as listed.
The result is multiplied by the new key's special primes and divided by Π with rounding. -/
def Derives (G : Ground) : Prop := ∀ (i : Fin 17) (g : Fin (Name.made i).rows.length),
  let x := derived i; let l := x.1.2.1; let top := dropped x.2.2.2 (x.2.2.2 - l); let P := (specials x.1.2.2.1).prod
  ∃ (k : ℕ) (c : ℕ → RingSk × RingSk) (r : RingSk × RingSk), c 0 = (0, (k : RingSk)) ∧
    (∀ p ∈ chainPrimes.take x.2.2.2, k ≡ (if p ∈ (Name.made i).rows[g].digit then top.prod else 0) [MOD p]) ∧
    (∀ j < x.2.2.1, Applies G (.dealt x.2.1) x.2.2.2 (c j) (c (j + 1))) ∧ Congs top (P • c x.2.2.1) r ∧
    Rounded r.1 top.prod ∧ Rounded r.2 top.prod ∧ Congs (primes l x.1.2.2.1) (top.prod • G.key (.made i) g) (P • c x.2.2.1 - r)
/-- `c'` is the image of `c` under X ↦ X ^ 5, switched at level 29 with five special primes. The first half of the dropped
part is rounded. The second half and the digits need not be, and their sizes enter the bounds: `ρ` bounds π times the
second half, and `κ` bounds π times the term on the key's errors, both divided by the special primes. -/
def Rotates (G : Ground) (c c' : RingSk × RingSk) (ρ κ : Emb → ℝ) : Prop := let n := Name.dealt 5; let P := (specials 5).prod
  ∃ (D : Fin n.rows.length → RingSk) (r : RingSk × RingSk), Cuts n 29 5 (n.map c.2) D ∧ Rounded r.1 P ∧
    Congs (specials 5) (gathered G n 5 (n.map c.1, 0) D) r ∧ Congs (primes 29 0) (P • c') (gathered G n 5 (n.map c.1, 0) D - r) ∧
    ∀ σ : Emb, ‖σ Rows.tp‖ * ‖σ r.2‖ / P ≤ ρ σ ∧ ‖σ Rows.tp‖ * keyTerm n D σ / P ≤ κ σ
/-- A figure for the noise that `m` such images add at the embedding `σ`. The bounds of image `k` are read at the
embedding `τ k`, whose values the later images bring to `σ`. The terms on the key's errors add in squares, since the
images read the errors of one key at different embeddings. -/
def chained (ρ κ : ℕ → Emb → ℝ) (m : ℕ) (σ : Emb) : ℝ := let τ (k : ℕ) := after σ (auto (5, 0, 0, 0) ^ (m - 1 - k))
  m * ‖σ Rows.tp‖ * (one * √61440 * (1 / 2 + 1 / 2 ^ 30)) +
    min (smax * ∑ k ∈ range m, ρ k (τ k)) √(min (m * smax ^ 2) ex * ∑ k ∈ range m, ρ k (τ k) ^ 2) +
    √(∑ k ∈ range m, κ k (τ k) ^ 2)
/-- Each seed row takes 15 images in turn, and the seed ciphertexts are these rows and images. `added` is at least the
Euclidean norm of the figures of all 48 at the eight embeddings that the inner products read. -/
def Turned (G : Ground) : Prop := ∃ (c : Fin 3 → ℕ → RingSk × RingSk) (ρ κ : Fin 3 → ℕ → Emb → ℝ),
  (∀ b, c b 0 = G.seed b ∧ ∀ k < 15, Rotates G (c b k) (c b (k + 1)) (ρ b k) (κ b k)) ∧
  (∀ r : Fin 48, G.turned r = c ⟨r / 16, by omega⟩ (r % 16)) ∧ ∀ σ, √(∑ g : Fin 8, ∑ r : Fin 48,
    chained (ρ ⟨r / 16, by omega⟩) (κ ⟨r / 16, by omega⟩) (r % 16) (after σ (auto (449, 0, 0, 0) ^ g.val)) ^ 2) ≤ G.added σ
/-- Derived keys hold their payloads within twice the bound of a row in the table, and the seed ciphertexts carry values
within their bound. Used in the proof alone. -/
def Twice : Prop := ∀ G h, Dealt G h → Derives G → Turned G → ∃ rows, Bounded G { h with rows }

namespace Name
/-- The key from sk to ok. -/
def ks1 : Name := dealt 1
/-- The key for the Frobenius map (257, 2, 3, 5). -/
def frob : Name := dealt 3
/-- For `i` from 0 to 7, the derived keys for X ↦ X ^ e with e = 5, 25, 113, 481, 449, 385, 257 and 511. For `i` = 8, the
key that inverts ζ₅. -/
def rs (i : ℕ) : Name := if i = 8 then dealt 4 else made (.ofNat 17 (2 + i))
/-- For `i` from 1 to 5, the derived key for ζ₁₁ ↦ ζ₁₁ ^ (2 ^ i). -/
def gol (i : ℕ) : Name := made (.ofNat 17 (9 + i))
/-- The derived key for ζ₇ ↦ ζ₇ ^ (3 ^ 2). -/
def z2 : Name := made 15
/-- The derived key for ζ₇ ↦ ζ₇ ^ (3 ^ 4). -/
def z4 : Name := made 16
end Name
open Graupel.Proof.Noise.Name Graupel.Proof.Rows.Name
/-- A key switch as a function of the key and the ciphertext. -/
abbrev Switch := Name → RingSk × RingSk → RingSk × RingSk
/-- For each of the 17 keys of the last stage and each input, the function gives a key switch at level 6. -/
def Rounds (G : Ground) (sw : Switch) : Prop := ∀ n ∈ [ks1, frob, rs 0, rs 1, rs 3, rs 4, rs 5, rs 6, rs 7, rs 8, gol 1, gol 2,
  gol 3, gol 4, gol 5, z2, z4], ∀ c, Applies G n 6 c (sw n c)
section
variable (sw : Switch)
/-- Adds to `y` its images under the listed keys. -/
def plus (y : RingSk × RingSk) (ks : List Name) : RingSk × RingSk := y + (ks.map (sw · y)).sum
/-- Adds the images under four maps of ζ₁₁, then under the fifth, and then under the two maps of ζ₇. -/
def sweep (y : RingSk × RingSk) : RingSk × RingSk := [[gol 1, gol 2, gol 3, gol 4], [gol 5], [z2, z4]].foldl (plus sw) y
/-- X ^ (-n), for `n` up to 512. -/
def back (n : ℕ) : RingSk := RingSk.ofOk X ^ (512 - n)
/-- Splits each entry into its sum and its difference with its image under X ^ 385, X ^ 449 or X ^ 481, for `i` = 1, 2 or
3. The differences are multiplied by X ^ (-2 ^ i) and follow the sums. -/
def layer (T : List (RingSk × RingSk)) (i : ℕ) : List (RingSk × RingSk) :=
  T.map (plus sw · [rs (6 - i)]) ++ T.map fun t => back (2 ^ i) • (t - sw (rs (6 - i)) t)
/-- The sum of the four images of `m x` under the maps of ζ₅, as an element of `RQ`. The step from `RingSk` back to
`RingOk` inverts the inclusion by choice. -/
def folded (m x : RingSk) : RQ := Ideal.Quotient.mk _ (Function.invFun RingSk.ofOk (∑ a : Fin 4, auto (1, a, 0, 0) (m * x)))
/-- Strand `j` of a ciphertext under sk, as a ciphertext under ok. The strands are those of 80 times the trace of the
phase to ℤ[X], up to noise (see `Split`). Two strands share one switch to ok. -/
def split (ct : RingSk × RingSk) (j : Fin 16) : RQ × RQ :=
  let y := sweep sw (plus sw ct [rs 8]); let f := sw frob y
  let T := [1, 2, 3].foldl (layer sw) [plus sw (y + f) [rs 6], back 1 • (y - f - sw (rs 6) (y - f))]
  let c := sw ks1 (RingSk.zeta5 • T.getD (j / 2 * 2) 0 + RingSk.zeta5 ^ 4 • T.getD (j / 2 * 2 + 1) 0)
  let z := if j.val % 2 = 0 then RingSk.zeta5 else RingSk.zeta5 ^ 4
  let m := 1 - z ^ 2 - 2 * z ^ 3 + 2 * z ^ 4; (folded m c.1, folded m c.2)
/-- The value `a + X ^ s b` plus the image of `a - X ^ s b` under the key `n`. -/
def merge (n : Name) (s : ℕ) (a b : RingSk × RingSk) : RingSk × RingSk := a + RingSk.ofOk X ^ s • b + sw n (a - RingSk.ofOk X ^ s • b)
/-- Merges the heads of the seven attempts into one ciphertext, adds images that clear all coefficients but those of the
powers X ^ (16 n), and switches to ok. Head k stands at X ^ (32 k), times 128, and junk stays at X ^ (32 n + 16) (see
`Heads`). -/
def heads (ct : Fin 7 → RingSk × RingSk) : RQ × RQ :=
  let c (k : ℕ) := if h : k < 7 then ct ⟨k, h⟩ else 0
  let once (k : ℕ) := merge sw (rs 7) 128 (c k) (c (k + 4))
  let twice (k : ℕ) := merge sw (rs 0) 64 (once k) (once (k + 2))
  let y := sw ks1 ([[frob], [rs 6], [rs 5], [rs 4], [rs 3]].foldl (plus sw) (sweep sw (merge sw (rs 1) 32 (twice 0) (twice 1))))
  (folded 1 y.1, folded 1 y.2)
end
/-- The inner product of the public vector `v` with a polynomial that is kept as 16 strands. It needs no key switch. The
result stands at X ^ 0, with junk at the other powers X ^ (16 n). -/
def dot (v : Fin 256 → ℤ) (U : Fin 16 → RQ × RQ) : RQ × RQ :=
  ∑ j : Fin 16, (Ideal.Quotient.mk _ (∑ i : Fin 256 with i.val % 16 = j.val, v i • X ^ (512 + j.val - i.val)) : RQ) • U j
/-- The ciphertext times the element dual to the weights `W`, and times 1 / n modulo Q. The factor 385 of `dual` is
divided out. -/
def scaled (W : Weights) (n : ℕ) (c : RingSk × RingSk) : RingSk × RingSk := (dual W * inverseMod (385 * n) Q) • c

/-- The weights that read the sum of the given slot rows, at the first coordinate of its pairs if `part` is 0 and else at
the second. They scale by `scale`, divide out the unit `factor` and, at the second coordinate, `pairDelta`, and are
reduced modulo π ^ 4. The factor -Q over `keyRowCofactor` lets them read a phase as a fraction of Q. -/
def weightsAt (rows : Finset ℕ) (part : ℕ) (scale factor : ZMod P4) : Weights := fun t =>
  let v : ZMod P4 := -(Q * scale) * (keyRowCofactor * factor * pairDelta ^ part)⁻¹
  let y : Zeta5 := fun a => (((∑ s ∈ rows, let z := pairRoot ((rootExponents (60 * a.val + t) s).sum % 385)
    if part = 0 then z.re else z.im) * v).val : ℕ)
  y - acrossMul (fourthPower tp) fun a => nearestP4 (acrossMul (fourthPower tpBar) y a)
/-- The number by which `rootExponents` names the slot row (0, `place`). -/
def slotRow (place : ℕ) : ℕ := 60 + 120 * (place / 10) + place % 10
/-- The weights for the head of attempt `k`. They sum over the rows of the 219 values of the noise's third term, the row
of the mask bits, and the row of the two squares. -/
def headWeights (k : Fin 7) : Weights := weightsAt (((range 219).image (fun i => [5, 11, 17, 15, 1, 7].getD ((219 * k + i) / 256) 0) ∪
  {[5, 11, 17].getD (k % 3) 0, ![0, 2, 3, 4, 6, 8, 9] k}).image slotRow) 0 1 (chainPrime 6 : ZMod P4)⁻¹
/-- The weights for the one-hot vector of attempt `k`. They read the second coordinate of its free row, the slot row (⌊k /
3⌋, m) with m = 5, 11 or 17 for k mod 3. This coordinate holds no part of a nonce. -/
def hotWeights (k : Fin 7) : Weights := weightsAt {slotRow ([5, 11, 17].getD (k % 3) 0) + 20 * (k / 3)} 1 (inverseMod 259 769) keyRowFactor
/-- The weight 1 at component 0, and 0 elsewhere. -/
def rowZero : Weights := Pi.single 0 (Pi.single 0 1)
/-- The sum of the mask's twelve weights times the inverse of 2 modulo P ^ 4. A head leaves this constant out. -/
def K0 : ℕ := mask 4095 * (P4 / 2 + 1) % P4
/-- The integer nearest to Q E₁ / P ^ 4, where E₁ is `K0` + 7,661,000,000 modulo P ^ 4. -/
def constant : ℕ := (2 * Q * ((K0 + 7661000000) % P4) + P4) / (2 * P4)
/-- The 128 values of `autocorrelation c`, and then zeros. -/
def filled (c : Challenge) (i : Fin 256) : ℤ := if h : i.val < 128 then autocorrelation c ⟨i, h⟩ else 0
/-- The encryption of v for attempt `k` and the challenge `c`: the head of the attempt moved to X ^ 0, less the inner
product of c with the strands of `u`, less that of the autocorrelation with the strands of Γ, plus the constant. The
ciphertext `u` holds 40 times the correlation u of the nonce with the signing key. -/
def ctL (sw : Switch) (hs : Fin 7 → RingSk × RingSk) (u gamma : RingSk × RingSk) (k : Fin 7) (c : Challenge) : RQ × RQ :=
  (Ideal.Quotient.mk _ (X ^ (512 - 32 * k.val)) : RQ) • heads sw (fun k => scaled (headWeights k) 128 (hs k)) +
    dot (-c) (split sw (scaled 1 80 u)) + dot (-filled c) (split sw (scaled rowZero 80 gamma)) + ((constant : RQ), 0)
/-- The vector with 1 at place 32 k + j for each cell j that the window refuses at the range `g`, and 0 elsewhere. -/
def fails (k : Fin 7) (g : Fin 32) (i : Fin 256) : ℤ := if i.val / 32 = k ∧ ¬ window (128 * (i.val % 32)) g then 1 else 0
/-- The encryption of 1 - b for attempt `k` and the range `g`: the inner product of `fails` with the strands of the seven
one-hot vectors, each moved by X ^ (32 k). -/
def ctB (sw : Switch) (holder : RingSk × RingSk) (k : Fin 7) (g : Fin 32) : RQ × RQ :=
  dot (fails k g) (split sw (∑ k : Fin 7, RingSk.ofOk X ^ (32 * k.val) • scaled (hotWeights k) 80 holder))
/-- The coefficients of X ^ s times the polynomial `m`, modulo X ^ 256 + 1, for `s` up to 256. Used in the proof alone. -/
def turned (s : ℕ) (m : Fin 256 → ℤ) (i : Fin 256) : ℤ := (if s ≤ i then 1 else -1) * m (.ofNat 256 (i + 256 - s))

/-- The part of the worst-case noise that strands and heads share. Used in the proof alone. -/
def sweepGain : ℝ := 192 * (gain (gol 1) + gain (gol 2) + gain (gol 3) + gain (gol 4)) + 96 * gain (gol 5) +
  32 * (gain z2 + gain z4) + 16 * gain frob + 8 * gain (rs 6) + 4 * gain (rs 5) + 2 * gain (rs 4) + gain (rs 3)
/-- The worst-case noise of a strand, in the norm of `Close`. Used in the proof alone. -/
def strandGain : ℝ := √50 * (2 * (960 * gain (rs 8) + sweepGain) + gain ks1)
/-- The worst-case noise of the heads, in the norm of `Close`. Used in the proof alone. -/
def headsGain : ℝ := 2 * (960 * (16 * gain (rs 7) + 4 * gain (rs 0) + gain (rs 1)) + sweepGain + gain ks1)
/-- The worst cases give the further terms 2 ^ (-118.55) on v and 2 ^ (-123.9) on 1 - b, as fractions of Q. Used in the
proof alone. -/
def Figures : Prop := headsGain + 449 * strandGain ≤ 2 ^ (-118.55 : ℝ) * Q ∧ 11 * strandGain ≤ 2 ^ (-123.9 : ℝ) * Q
/-- The phase of `c` under ok is `y` plus an error of norm at most `B` over the embeddings of `RingOk`. Used in the proof
alone. -/
def Close (h : Hidden) (c : RQ × RQ) (y : RQ) (B : ℝ) : Prop :=
  ∃ e, c.1 + c.2 * Ideal.Quotient.mk _ h.S2 = y + ringElement e ∧ ∑ᶠ σ : RingOk →+* ℂ, ‖σ (RingOk.element e)‖ ^ 2 ≤ B ^ 2
/-- The sum of the images of `f` under the 240 maps that fix X is the polynomial `g` in X, modulo Q. Used in the proof
alone. -/
def Traced (f : RingSk) (g : Fin 256 → ℤ) : Prop :=
  Cong (primes 6 0) (∑ m : Fin 4 × Fin 6 × Fin 10, auto (1, m.1, m.2.1, m.2.2) f) (∑ i, g i • RingSk.ofOk X ^ i.val)
/-- Strand j holds 80 times the coefficients 16 n + j of the trace, at X ^ (16 n), within `strandGain`. Used in the proof
alone. -/
def Split : Prop := ∀ G h sw ct g, Bounded G h → Rounds G sw → Traced (h.phase false ct) g → ∀ j, Close h (split sw ct j)
  (Ideal.Quotient.mk _ (∑ n : Fin 16, (80 * g ⟨16 * n + j, by omega⟩) • X ^ (16 * n.val))) strandGain
/-- The merged ciphertext holds 128 times the first coefficient of trace k at X ^ (32 k), with junk at X ^ (32 n + 16),
within `headsGain`. Used in the proof alone. -/
def Heads : Prop := ∀ G h sw ct (g : Fin 7 → Fin 256 → ℤ), Bounded G h → Rounds G sw → (∀ k, Traced (h.phase false (ct k)) (g k)) →
  ∃ J : Fin 8 → ℤ, Close h (heads sw ct)
    (Ideal.Quotient.mk _ (∑ k, (128 * g k 0) • X ^ (32 * k.val) + ∑ n, J n • X ^ (32 * n.val + 16))) headsGain
/-- An inner product with strands holds the inner product of the vectors plus junk, and the bound on its error is that of
a strand times the sum of the sizes of the entries of `v`. Used in the proof alone. -/
def Dot : Prop := ∀ h U (g v : Fin 256 → ℤ) B, 0 ≤ B →
  (∀ j : Fin 16, Close h (U j) (Ideal.Quotient.mk _ (∑ n : Fin 16, g ⟨16 * n + j, by omega⟩ • X ^ (16 * n.val))) B) →
  ∃ J, Close h (dot v U) ((∑ i, v i * g i : ℤ) + junk J) ((∑ i, |v i| : ℤ) * B)
/-- `ctL` at a good challenge and `ctB` hold the weighted sums of the phases that they read, plus junk, within the two
further terms. Used in the proof alone. -/
def Const : Prop := ∀ G h sw k, Bounded G h → Rounds G sw → let Has c y := Cong (primes 6 0) (h.phase false c) (RingSk.element y)
  (∀ hs u (yh : Fin 7 → Parts) yu yg c, (∀ k, Has (hs k) (yh k)) → Has u yu → Has G.gamma yg → GoodChallenge c → ∃ J, Close h (ctL sw hs u G.gamma k c)
    ((weigh (headWeights k) (yh k) 0 - ∑ i, c i * weigh 1 yu i - ∑ i, filled c i * weigh rowZero yg i + constant : ℤ) + junk J)
    (2 ^ (-118.55 : ℝ) * Q)) ∧
  ∀ holder y g, Has holder y → ∃ J, Close h (ctB sw holder k g)
    ((∑ k' : Fin 7, ∑ i, fails k g i * turned (32 * k') (weigh (hotWeights k') y) i : ℤ) + junk J) (2 ^ (-123.9 : ℝ) * Q)
/-- All propositions on the last stage. Used in the proof alone. -/
def Trace : Prop := Gain ∧ Figures ∧ Split ∧ Heads ∧ Dot ∧ Const
end Graupel.Proof.Noise

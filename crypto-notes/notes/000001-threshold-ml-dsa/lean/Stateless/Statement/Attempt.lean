import Nunatak.Statement.Attempt
import Wrapped.Statement
/-! # One attempt of the stateless four-party signer

Four parties hold every secret as a sum of four pieces, and piece `j` is known to all parties but `j`. If party `J` is
corrupt, piece `J` is the one that it lacks. The arithmetic follows the two-of-three signer (`Nunatak`), with four
pieces in place of three. The public shift is a fifth summand with an index of its own, so that every choice of dealer and
evaluators adds the same indices and finds the same rounding. The constants change with the count of summands:

* the masks `m_j` take 252 values, in place of 342;
* the nonce is rounded at precision 17 with `+ 1`, and `w₁` at precision 15 with `+ 2`, in place of 16 and 14 with `+ 1`;
* (T1) asks for `ψ'` in `[3728, q - 3728)`, in place of `[3648, q - 3648)`;
* (T2) reads the offsets 576 and 572, in place of 432 and 429;
* (T3) asks for `ψ` in `[1696, q - 1632)`, in place of `[1696, q - 1696)`.

A nonce holds a point `X_j` of `ℤ/8q` in each piece and coefficient, and its public rounding is
`g = ⌊(Σ_j I₁₇(X_j) + 1)/2^17⌋ mod 8`. An attempt holds masks `m_j` on `[-126, 125]` and `m'_j` on `[-9, 8]` and a dither
`u'_j` on `[0, 16)`. With `G = 2γ₂`, put `X'_j = 16 (A(⌊X_j/8⌋ - m_j) + m'_j mod q) + u'_j` and the shift
`X'₀ = 16 (-A(2G g + G) mod q) + 8G` in `ℤ/16q`. Then `w₁ = ⌊(I₁₅(X'₀) + Σ_j I₁₅(X'_j) + 2)/2^15⌋ mod 16`,
`ψ' = X'₀ + Σ_j X'_j - 16 c s₂` and `ψ = Σ_j X_j + 8 c s₁` modulo `q`.

The hash is a fixed function `H` throughout, so an attempt is a function of its pieces. The file ends with the attempt as
an instance of the generic core (`Wrapped`), whose four properties it must meet. -/
noncomputable section
namespace Stateless
open Classical Finset Function Common
open Nunatak (G NoncePiece View index repFrom top dither ctOf cOf signature stockOn)
open scoped BigOperators ENNReal

/-- The four parties, and the four pieces: piece `j` is known to all parties but `j`. -/
abbrev Party := Fin 4
/-- One piece of an attempt, as indices: the mask `m` (252 values), the mask `m'` (18 values) and the dither `u'`. -/
abbrev AttemptPiece := Vec 5 (Fin 252) × Vec 6 (Fin 18) × Vec 6 (Fin 16)
/-- The mask `m` of an attempt piece, on `[-126, 125]`. -/
def maskOf (p : AttemptPiece) : Vec 5 ℤ := fun i => (p.1 i : ℤ) - 126
/-- The mask `m'` of an attempt piece, on `[-9, 8]`. -/
def mask'Of (p : AttemptPiece) : Vec 6 ℤ := fun k => (p.2.1 k : ℤ) - 9
/-- The image `A m - m'` of a piece's masks, the one value through which a rejected attempt reads them. -/
def maskImage (A : Mat) (p : AttemptPiece) : Vec 6 Fq := image A (maskOf p, -mask'Of p)

/-! ## The two roundings -/

/-- The rounding of one coefficient of a nonce: four indices at precision 17, plus 1. -/
def roundNonce (x : Party → ZMod (8 * q)) : ZMod 8 := (((∑ j, index 8 17 (x j) + 1) / 2 ^ 17 : ℕ) : ZMod 8)
/-- The rounding of one coefficient of `w`: the shift's index and four more at precision 15, plus 2. -/
def roundW (x0 : ZMod (16 * q)) (x : Party → ZMod (16 * q)) : ZMod 16 :=
  (((index 16 15 x0 + ∑ j, index 16 15 (x j) + 2) / 2 ^ 15 : ℕ) : ZMod 16)
/-- The public rounding `g` of a nonce. -/
def gOf (X : Party → NoncePiece) : Vec 5 (ZMod 8) := fun i => roundNonce fun j => X j i
/-- `X'_j = 16 (A ⌊X_j/8⌋ - b mod q) + u'_j`, where `b` stands for `A m_j - m'_j`. -/
def x'Of (A : Mat) (x : NoncePiece) (b : Vec 6 Fq) (u : Vec 6 (Fin 16)) : Vec 6 (ZMod (16 * q)) := fun k =>
  16 * (((A.app (modq (top x)) - b) k).val : ZMod (16 * q)) + ((u k : ℕ) : ZMod (16 * q))
/-- The public shift `X'₀ = 16 (-A(2G g + G) mod q) + 8G`. -/
def shiftOf (A : Mat) (g : Vec 5 (ZMod 8)) : Vec 6 (ZMod (16 * q)) := fun k =>
  16 * (((-A.app (modq fun i => 2 * G * ((g i).val : ℤ) + G)) k).val : ZMod (16 * q)) + ((8 * G : ℕ) : ZMod (16 * q))

/-! ## The view, the test and the signature -/

/-- The view `(w₁, ψ', ψ)` on `μ` under the key `s`, where `b j` stands for `A m_j - m'_j` and `u j` is `u'_j`. -/
def viewOf (H : Bytes → Out) (A : Mat) (s : Pair) (X : Party → NoncePiece) (b : Party → Vec 6 Fq)
    (u : Party → Vec 6 (Fin 16)) (mu : Bytes) : View :=
  let x0 := shiftOf A (gOf X)
  let x' (j : Party) := x'Of A (X j) (b j) (u j)
  let w1 : Vec 6 (ZMod 16) := fun k => roundW (x0 k) fun j => x' j k
  let c := cOf H mu w1
  (w1, fun k => ((x0 k).val : Fq) + (∑ j, ((x' j k).val : Fq)) - 16 * scale c (modq s.2) k,
    fun i => (∑ j, ((X j i).val : Fq)) + 8 * scale c (modq s.1) i)
/-- (T1) for one coefficient of `ψ'`: it lies in `[592 + 16β, q - 592 - 16β)`, with `β = 196`. -/
def InLowWindow (x : Fq) : Prop := 3728 ≤ x.val ∧ x.val < q - 3728
/-- (T3) for one coefficient of `ψ`: it lies in `[128 + 8β, q - 64 - 8β)`. -/
def InResponseWindow (x : Fq) : Prop := 1696 ≤ x.val ∧ x.val < q - 1632
/-- (T2): with `Y = ψ' + w₁ - 8G`, at most 55 coefficients have `⌊(Y + 576)/16⌋ + c t₀ > γ₂` or `⌈(Y - 572)/16⌉ + c t₀ ≤ -γ₂`. -/
def FewHints (t : Vec 6 Fq) (c : Fin 256 → ℤ) (w1 : Vec 6 (ZMod 16)) (psi' : Vec 6 Fq) : Prop :=
  let Y (k : Fin (6 * 256)) : ℤ := (psi' k).val + (w1 k).val - 8 * G
  let e := scale c (low t)
  (#{k | 261888 < (Y k + 576) / 16 + e k ∨ -((572 - Y k) / 16) + e k ≤ -261888} ≤ 55)
/-- The test on the low part, (T1) and (T2). It reads `w₁` and `ψ'` alone. -/
def PassesLow (t : Vec 6 Fq) (c : Fin 256 → ℤ) (w1 : Vec 6 (ZMod 16)) (psi' : Vec 6 Fq) : Prop :=
  (∀ k, InLowWindow (psi' k)) ∧ FewHints t c w1 psi'
/-- The whole test, (T1) to (T3). -/
def Passes (t : Vec 6 Fq) (c : Fin 256 → ℤ) (v : View) : Prop :=
  PassesLow t c v.1 v.2.1 ∧ ∀ i, InResponseWindow (v.2.2 i)
/-- The sum `Σ_j (X_j mod 8)` of four dithers. -/
def ditherSum (d : Party → Vec 5 (ZMod 8)) : Vec 5 ℤ := fun i => ∑ j, ((d j i).val : ℤ)
/-- The sum `Σ_j m_j`. -/
def maskSum (P : Party → AttemptPiece) : Vec 5 ℤ := fun i => ∑ j, maskOf (P j) i
/-- What the games show of an accepted attempt besides its view: the lacking piece's dither `X_J mod 8` and its whole
attempt piece. The parties open only `X_J mod 8` and `m_J`; showing more only helps the adversary. -/
abbrev Rel := Vec 5 (ZMod 8) × AttemptPiece
/-- What an attempt shows, and its signature if it passes. -/
abbrev Outcome := (View × Option Rel) × Option Sig
/-- The attempt on the pieces `X` and `P`, where the adversary lacks piece `J`. -/
def settle (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (X : Party → NoncePiece) (P : Party → AttemptPiece)
    (mu : Bytes) : Outcome :=
  let v := viewOf H A s X (fun j => maskImage A (P j)) (fun j => (P j).2.2) mu
  let c := cOf H mu v.1
  if Passes (image A s) c v then
    ((v, some (dither (X J), P J)),
      some (signature A (image A s) (ctOf H mu v.1) c (gOf X) v (ditherSum fun j => dither (X j)) (maskSum P)))
  else ((v, none), none)
/-- The nonce of an attempt: `y = Σ_j (⌊X_j/8⌋ - m_j) - 2G g - G`. -/
def nonceOf (X : Party → NoncePiece) (P : Party → AttemptPiece) : Vec 5 Fq :=
  modq fun i => (∑ j, (top (X j) i - maskOf (P j) i)) - 2 * G * ((gOf X i).val : ℤ) - G
/-- The lacking nonce piece, drawn uniformly among those that give the rounding `g`. Each coefficient is drawn by itself, until
it gives its entry of `g`, which one value in eight does. -/
@[irreducible] def drawGiven (J : Party) (X : Party → NoncePiece) (g : Vec 5 (ZMod 8)) : PMF NoncePiece :=
  each (5 * 256) fun i => given (unif (ZMod (8 * q))) fun x => roundNonce (update (fun j => X j i) J x) = g i
/-- Fit: from a stock signature, draw the lacking piece's dither and attempt piece, rebuild `ψ = 8(z + m + G) + U - g` and
`ψ' = 16(r + m') + U' + 8G - w₁` over the integers, with `w₁` and `r` the high and low bits of `A z - c t`, and keep them if
they lie in `[0, q)` and pass the test. -/
def fit (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (J : Party) (X : Party → NoncePiece) (g : Vec 5 (ZMod 8))
    (P : Party → AttemptPiece) (σ : Sig) : PMF (Option (View × Option Rel)) := (unif Rel).map fun (u, p) =>
  let c := sampleInBall (H σ.ct)
  let P' := update P J p
  let r := A.app σ.z - scale c t
  let psi : Vec 5 ℤ := fun i =>
    8 * (centred σ.z i + maskSum P' i + G) + ditherSum (update (fun j => dither (X j)) J u) i - (g i).val
  let psi' : Vec 6 ℤ := fun k => 16 * (lowBits r k + ∑ j, mask'Of (P' j) k) + (∑ j, (((P' j).2.2 k : ℕ) : ℤ)) +
    8 * G - (highBits r k).val
  let v : View := (highBits r, modq psi', modq psi)
  if (∀ i, 0 ≤ psi i ∧ psi i < q) ∧ (∀ k, 0 ≤ psi' k ∧ psi' k < q) ∧ Passes t c v then some (v, some (u, p)) else none
/-- The distribution of `(m, -m')` for one attempt piece. Decision MLWE at it asks to tell `A m - m'` from uniform. -/
def maskKey : PMF Pair := (unif AttemptPiece).map fun p => (maskOf p, -mask'Of p)
/-- What widens a sample of ML-DSA-65's MLWE to `A m - m'`: `m = s₁ + 9 u - 122` and `-m' = s₂ + 9 u' - 4`. -/
def widening : PMF Pair := do
  let u ← boxInt 5 0 27; let u' ← boxInt 6 0 1
  pure (fun i => 9 * u i - 122, fun k => 9 * u' k - 4)
/-- The view when `b` stands for the lacking piece's `A m_J - m'_J` and `u` is its dither `u'_J`. -/
def viewOn (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (X : Party → NoncePiece) (P : Party → AttemptPiece)
    (mu : Bytes) (b : Vec 6 Fq) (u : Vec 6 (Fin 16)) : View :=
  viewOf H A s X (update (fun j => maskImage A (P j)) J b) (update (fun j => (P j).2.2) J u) mu

/-- The attempt as an instance of the generic core. The adversary names, for a nonce, the party `J` and its three pieces, and
for an attempt its three pieces; entry `J` is not read. The public output is `g`. An attempt draws the lacking nonce piece
given `g`. The early part of a view is `(w₁, ψ')` and the late part is `ψ`. -/
abbrev prep : Wrapped.Prep where
  Kn := Party × (Party → NoncePiece)
  Pub := Vec 5 (ZMod 8)
  Arg := Party → AttemptPiece
  View := View
  Rel := Rel
  Early := Vec 6 (ZMod 16) × Vec 6 Fq
  Late := Vec 5 Fq
  pub k := (unif NoncePiece).map fun x => gOf (update k.2 k.1 x)
  zero := 0
  early v := (v.1, v.2.1)
  late v := v.2.2
  high v := v.1
  Passes _ _ := Passes
  masks := maskKey
  view H A s k g P mu b := (drawGiven k.1 k.2 g).bind fun x => (unif (Vec 6 (Fin 16))).map fun u =>
    viewOn H A s k.1 (update k.2 k.1 x) P mu b u
  real H A s k g P mu := (drawGiven k.1 k.2 g).bind fun x => (unif AttemptPiece).map fun p =>
    settle H A s k.1 (update k.2 k.1 x) (update P k.1 p) mu
  fit H A t k g P σ := fit H A t k.1 k.2 g P σ

/-! ## The claims about one attempt -/

/-- **Coverage for the nonce** (Lemma 1). Fix three pieces. There is an integer `a₀` in `[-63, 128]` such that the sum less
`q g` always has a representative in `[a₀, a₀ + q)`, and as piece `J` runs over `ℤ/8q`, the rounding `g` and that
representative take each value of `ℤ/8 × [a₀, a₀ + q)` exactly once. -/
def CoversNonce : Prop := ∀ (J : Party) (X : Party → ZMod (8 * q)),
  let N (a0 : ℤ) (x : ZMod (8 * q)) : ℤ :=
    repFrom 8 a0 ((∑ j, update X J x j) - (q : ZMod (8 * q)) * ((roundNonce (update X J x)).val : ZMod (8 * q)))
  ∃ a0 : ℤ, -63 ≤ a0 ∧ a0 ≤ 128 ∧ (∀ x, N a0 x < a0 + q) ∧
    ∀ (g : ZMod 8) (n : ℤ), a0 ≤ n → n < a0 + q → ∃! x, roundNonce (update X J x) = g ∧ N a0 x = n
/-- **Coverage for `w`** (Lemma 1). The same with the shift as a fourth known summand, in `ℤ/16q`, with `a₀` in `[-511, 512]`. -/
def CoversW : Prop := ∀ (J : Party) (x0 : ZMod (16 * q)) (X : Party → ZMod (16 * q)),
  let N (a0 : ℤ) (x : ZMod (16 * q)) : ℤ := repFrom 16 a0
    (x0 + (∑ j, update X J x j) - (q : ZMod (16 * q)) * ((roundW x0 (update X J x)).val : ZMod (16 * q)))
  ∃ a0 : ℤ, -511 ≤ a0 ∧ a0 ≤ 512 ∧ (∀ x, N a0 x < a0 + q) ∧
    ∀ (h : ZMod 16) (n : ℤ), a0 ≤ n → n < a0 + q → ∃! x, roundW x0 (update X J x) = h ∧ N a0 x = n
/-- **An accepted attempt is a stock pass** (Lemma 2). For a short key, if the test passes, then the nonce `y` lies in the
range of FIPS 204's nonces, and the loop on `y` signs and gives the attempt's signature. -/
def StockPass : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (X : Party → NoncePiece)
    (P : Party → AttemptPiece) (mu : Bytes) (σ : Sig), size s.1 ≤ 4 → size s.2 ≤ 4 → (settle H A s J X P mu).2 = some σ →
  (∀ i, -524287 ≤ centred (nonceOf X P) i ∧ centred (nonceOf X P) i ≤ 524288) ∧
  LowerBounds.Exact.law (stockOn (LowerBounds.Exact.fixedHash H) A s mu (nonceOf X P)) = PMF.pure (some σ)
/-- **One distribution and a uniform view** (Lemmas 3 and 4): the attempt meets the four properties of the generic core. -/
def MeetsCore : Prop := prep.Masks ∧ prep.Uniform ∧ prep.Fit ∧ prep.Rare
/-- **The early part hides the nonce** (Lemma 4). On a uniform `b` and a uniform dither, `w₁` and `ψ'` are uniform, whatever
all four pieces of the nonce. -/
def Hides : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (X : Party → NoncePiece)
    (P : Party → AttemptPiece) (mu : Bytes),
  ((unif (Vec 6 Fq × Vec 6 (Fin 16))).map fun bu => prep.early (viewOn H A s J X P mu bu.1 bu.2)) =
    unif (Vec 6 (ZMod 16) × Vec 6 Fq)
/-- The masks' distribution is the key's distribution plus an independent widening, so by convolution (`Common.Ladder`) each
mask term is a term of ML-DSA-65's own MLWE instance. -/
def Widens : Prop := maskKey = conv Stock.key widening
end Stateless

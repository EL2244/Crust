import Nunatak.Statement.Round
import Gyre.Online.Statement
/-! # One attempt of the two-of-three signer

Three parties hold every secret as a sum of three pieces. Piece 0 (`A`) is held by the dealer and the first signer,
piece 1 (`B`) by the dealer and the second signer, and piece 2 (`C`) by the two signers. If one party is corrupt, one
piece is hidden from it, and `J` names that piece.

A nonce holds, in each piece and for each of the 1280 coefficients of `y`, a point `X` of `ℤ/8q`. Its rounding
`g = Rnd₈(X_A, X_B, X_C)` at precision 16 is public. An attempt on the nonce holds, in each piece, short masks `m` on
`[-171, 170]` and `m'` on `[-9, 8]` and a dither `u'` on `[0, 16)`. With `G = 2γ₂`, the preparation makes
`W_K = A(⌊X_K/8⌋ - m_K - [K = C](2G g + G)) + m'_K` and `X'_K = 16 W_K + u'_K + [K = C] 8G` in `ℤ/16q`, and the high
bits `w₁ = Rnd₁₆(X'_A, X'_B, X'_C)` at precision 14. On a message the parties open `ψ' = Σ X'_K - 16 c s₂` and
`ψ = Σ X_K + 8 c s₁` modulo `q` and test them in public. On a pass the second signer opens the mask `m` and the dither `X mod 8` of the
piece that the first signer lacks, and the first signer computes the signature `z = (ψ + g - Σ_K (X_K mod 8))/8 - G - Σ_K m_K`.

The nonce of the signature is `y = Σ_K (⌊X_K/8⌋ - m_K) - 2G g - G`. An accepted attempt is a pass of FIPS 204's loop on
`y` that signs (`StockPass`, `Signs`). It shows what a stock pass that signs shows, beside a fresh draw of the hidden
piece, and is `κ = (2^23/q)^1280` times as likely (`OneLaw`). If `A m_J - m'_J` is replaced by a uniform vector, the
openings are uniform (`Hides`, `UniformView`). -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open scoped BigOperators ENNReal

instance : NeZero (8 * q) := ⟨by norm_num⟩
instance : NeZero (16 * q) := ⟨by norm_num⟩

/-- `G = 2γ₂ = (q - 1)/16`. -/
abbrev G : ℕ := 523776
/-- The three pieces: `0` is `A`, `1` is `B` and `2` is `C`. -/
abbrev Piece := Fin 3
/-- One piece of a nonce: a point of `ℤ/8q` for each coefficient of `y`. -/
abbrev NoncePiece := Vec 5 (ZMod (8 * q))
/-- One piece of an attempt, as indices: the mask `m` (342 values), the mask `m'` (18 values) and the dither `u'`. -/
abbrev AttemptPiece := Vec 5 (Fin 342) × Vec 6 (Fin 18) × Vec 6 (Fin 16)
/-- The mask `m` of an attempt piece, on `[-171, 170]`. -/
def maskOf (p : AttemptPiece) : Vec 5 ℤ := fun i => (p.1 i : ℤ) - 171
/-- The mask `m'` of an attempt piece, on `[-9, 8]`. -/
def mask'Of (p : AttemptPiece) : Vec 6 ℤ := fun k => (p.2.1 k : ℤ) - 9
/-- The dither `u'` of an attempt piece. -/
def dither'Of (p : AttemptPiece) : Vec 6 (Fin 16) := p.2.2
/-- `⌊X/8⌋`, in `[0, q)`. -/
def top (x : NoncePiece) : Vec 5 ℤ := fun i => ((x i).val / 8 : ℕ)
/-- The dither `X mod 8` of a nonce piece. -/
def dither (x : NoncePiece) : Vec 5 (ZMod 8) := fun i => ((x i).val : ZMod 8)
/-- The public rounding `g` of a nonce. -/
def gOf (X : Piece → NoncePiece) : Vec 5 (ZMod 8) := fun i => rnd 8 16 (X 0 i) (X 1 i) (X 2 i)
/-- The image `A m - m'` of a piece's masks, the one value through which a rejected attempt reads them. -/
def maskImage (A : Mat) (p : AttemptPiece) : Vec 6 Fq := image A (maskOf p, -mask'Of p)
/-- `W_K = A(⌊X_K/8⌋ - [K = C](2G g + G)) - b`, where `b` stands for `A m_K - m'_K`. -/
def wOf (A : Mat) (K : Piece) (g : Vec 5 (ZMod 8)) (x : NoncePiece) (b : Vec 6 Fq) : Vec 6 Fq :=
  A.app (modq fun i => top x i - if K = 2 then 2 * G * ((g i).val : ℤ) + G else 0) - b
/-- `X'_K = 16 W_K + u'_K + [K = C] 8G`, in `ℤ/16q`. -/
def x'Of (K : Piece) (w : Vec 6 Fq) (u : Vec 6 (Fin 16)) : Vec 6 (ZMod (16 * q)) := fun k =>
  16 * ((w k).val : ZMod (16 * q)) + (((u k : ℕ)) : ZMod (16 * q)) + if K = 2 then ((8 * G : ℕ) : ZMod (16 * q)) else 0
/-- The three pieces `X'_K` of an attempt on the nonce pieces `X`, where `b K` stands for `A m_K - m'_K` and `u K` is `u'_K`. -/
def x's (A : Mat) (X : Piece → NoncePiece) (b : Piece → Vec 6 Fq) (u : Piece → Vec 6 (Fin 16)) :
    Piece → Vec 6 (ZMod (16 * q)) := fun K => x'Of K (wOf A K (gOf X) (X K) (b K)) (u K)
/-- The high bits `w₁ = Rnd₁₆(X'_A, X'_B, X'_C)` at precision 14. -/
def w1Of (x' : Piece → Vec 6 (ZMod (16 * q))) : Vec 6 (ZMod 16) := fun k => rnd 16 14 (x' 0 k) (x' 1 k) (x' 2 k)
/-- `ψ' = Σ X'_K - 16 c s₂` modulo `q`. -/
def psi'Of (x' : Piece → Vec 6 (ZMod (16 * q))) (c : Fin 256 → ℤ) (s : Pair) : Vec 6 Fq :=
  fun k => (∑ K, ((x' K k).val : Fq)) - 16 * scale c (modq s.2) k
/-- `ψ = Σ X_K + 8 c s₁` modulo `q`. -/
def psiOf (X : Piece → NoncePiece) (c : Fin 256 → ℤ) (s : Pair) : Vec 5 Fq :=
  fun i => (∑ K, ((X K i).val : Fq)) + 8 * scale c (modq s.1) i
/-- The openings before the response: `w₁`, `ψ'` and `ψ`. -/
abbrev View := Vec 6 (ZMod 16) × Vec 6 Fq × Vec 5 Fq
/-- What the games show of an accepted attempt besides its view: the hidden piece's dither `X_J mod 8` and its whole
attempt piece. The second signer opens only `X_B mod 8` and `m_B`; showing more only helps the adversary. -/
abbrev Rel := Vec 5 (ZMod 8) × AttemptPiece
/-- All that an attempt shows. -/
abbrev Shown := View × Option Rel

/-- The public test on `t`, the challenge `c` and a view. With `V = ψ' + w₁ - 8G`, `r⁺ = ⌊(V + 432)/16⌋` and
`r⁻ = ⌈(V - 429)/16⌉`, and `β = τη = 196`: (T1) each `ψ'` lies in `[κ' + 16β, q - κ' - 16β)` for `κ' = 512`; (T2) at most 55 coefficients have
`r⁺ + c t₀ > γ₂` or `r⁻ + c t₀ ≤ -γ₂`; (T3) each `ψ` lies in `[κ + 8β, q - κ - 8β)` for `κ = 128`. -/
def Passes (t : Vec 6 Fq) (c : Fin 256 → ℤ) (v : View) : Prop :=
  let V (k : Fin (6 * 256)) : ℤ := (v.2.1 k).val + (v.1 k).val - 8 * G
  let e := scale c (low t)
  (∀ k, 3648 ≤ (v.2.1 k).val ∧ (v.2.1 k).val < q - 3648) ∧
  #{k | 261888 < (V k + 432) / 16 + e k ∨ -((429 - V k) / 16) + e k ≤ -261888} ≤ 55 ∧
  (∀ i, 1696 ≤ (v.2.2 i).val ∧ (v.2.2 i).val < q - 1696)
/-- The sum `U = Σ_K (X_K mod 8)` of three dithers. -/
def ditherSum (d : Piece → Vec 5 (ZMod 8)) : Vec 5 ℤ := fun i => ∑ K, ((d K i).val : ℤ)
/-- The sum `m = Σ_K m_K`. -/
def maskSum (P : Piece → AttemptPiece) : Vec 5 ℤ := fun i => ∑ K, maskOf (P K) i
/-- The sum `m' = Σ_K m'_K`. -/
def mask'Sum (P : Piece → AttemptPiece) : Vec 6 ℤ := fun k => ∑ K, mask'Of (P K) k
/-- The sum `U' = Σ_K u'_K`. -/
def dither'Sum (P : Piece → AttemptPiece) : Vec 6 ℤ := fun k => ∑ K, ((dither'Of (P K) k : ℕ) : ℤ)
/-- The signature of an accepted attempt, which the first signer computes from the openings and its own pieces: `z = (ψ + g - U)/8 - G - m`, and a
hint where the high bits of `A z - c t₁ 2^d` differ from `w₁`. -/
def signature (A : Mat) (t : Vec 6 Fq) (ct : Bytes) (c : Fin 256 → ℤ) (g : Vec 5 (ZMod 8)) (v : View) (U m : Vec 5 ℤ) :
    Sig :=
  let z : Vec 5 Fq := fun i => ((((v.2.2 i).val + (g i).val - U i) / 8 : ℤ) : Fq) - (G : Fq) - (m i : Fq)
  ⟨ct, z, fun k => highBits (A.app z - scale c (scaleUp (high t))) k ≠ v.1 k⟩
/-- The nonce of an attempt: `y = Σ_K (⌊X_K/8⌋ - m_K) - 2G g - G`. -/
def nonceOf (X : Piece → NoncePiece) (P : Piece → AttemptPiece) : Vec 5 Fq :=
  modq fun i => (∑ K, (top (X K) i - maskOf (P K) i)) - 2 * G * ((gOf X i).val : ℤ) - G
/-- `c~` under a fixed hash. -/
def ctOf (H : Bytes → Out) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Bytes := take 48 (H (mu ++ w1Encode w1))
/-- `c` under a fixed hash. -/
def cOf (H : Bytes → Out) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Fin 256 → ℤ := sampleInBall (H (ctOf H mu w1))

section Attempt
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
/-- The view of an attempt on the nonce pieces `X`, where `b K` stands for `A m_K - m'_K` and `u K` is the dither `u'_K`,
beside `c~` and `c`. -/
def outcome (A : Mat) (s : Pair) (X : Piece → NoncePiece) (b : Piece → Vec 6 Fq) (u : Piece → Vec 6 (Fin 16))
    (mu : Bytes) : Prog Q R (View × Bytes × (Fin 256 → ℤ)) := do
  let x' := x's A X b u
  let w1 := w1Of x'
  let (ct, c) ← challengeOf hash mu w1
  pure ((w1, psi'Of x' c s, psiOf X c s), ct, c)
/-- An attempt whose pieces are all fixed, on `μ`, where `J` is the hidden piece: what it shows, and its signature if the
test passes. -/
def settle (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (mu : Bytes) :
    Prog Q R (Shown × Option Sig) := do
  let (v, ct, c) ← outcome hash A s X (fun K => maskImage A (P K)) (fun K => dither'Of (P K)) mu
  pure (if Passes (image A s) c v then
      ((v, some (dither (X J), P J)),
        some (signature A (image A s) ct c (gOf X) v (ditherSum fun K => dither (X K)) (maskSum P)))
    else ((v, none), none))
/-- An attempt on a nonce whose rounding is `g`: the hidden piece of the nonce is drawn uniformly among those that give
`g`, and the hidden piece of the attempt uniformly. Entry `J` of `X` and of `P` is not read. -/
def attempt (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8))
    (P : Piece → AttemptPiece) (mu : Bytes) : Prog Q R (Shown × Option Sig) := do
  let x ← sample (given (unif NoncePiece) fun x => gOf (update X J x) = g)
  let p ← sample (unif AttemptPiece)
  settle hash A s J (update X J x) (update P J p) mu
/-- Fit: from a stock signature, draw the hidden piece's dither and attempt piece as the parties do, rebuild
`ψ = 8(z + m + G) + U - g` and `ψ' = 16(r + m') + U' + 8G - w₁` over the integers, with `w₁` and `r` the high and low bits
of `A z - c t`, and keep them if they lie in `[0, q)` and pass the test. -/
def fit (A : Mat) (t : Vec 6 Fq) (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) (P : Piece → AttemptPiece)
    (σ : Sig) : Prog Q R (Option Shown) := do
  let c := sampleInBall (← hash σ.ct)
  let u ← sample (unif (Vec 5 (ZMod 8))); let p ← sample (unif AttemptPiece)
  let P' := update P J p
  let U := ditherSum (update (fun K => dither (X K)) J u)
  let r := A.app σ.z - scale c t
  let psi : Vec 5 ℤ := fun i => 8 * (centred σ.z i + maskSum P' i + G) + U i - (g i).val
  let psi' : Vec 6 ℤ := fun k => 16 * (lowBits r k + mask'Sum P' k) + dither'Sum P' k + 8 * G - (highBits r k).val
  let v : View := (highBits r, modq psi', modq psi)
  pure (if (∀ i, 0 ≤ psi i ∧ psi i < q) ∧ (∀ k, 0 ≤ psi' k ∧ psi' k < q) ∧ Passes t c v then some (v, some (u, p))
    else none)
/-- One pass of FIPS 204's loop on the nonce `y`: the lines of `Stock.attempt` after its draw. -/
def stockOn (A : Mat) (s : Pair) (mu : Bytes) (y : Vec 5 Fq) : Prog Q R (Option Sig) := do
  let w := A.app y
  let (ct, c) ← challengeOf hash mu (highBits w)
  let z := y + scale c (modq s.1)
  let r := w - scale c (modq s.2)
  let ct0 := scale c (modq (low (image A s)))
  let h := makeHint (-ct0) (r + ct0)
  pure (if size (centred z) < 524288 - 196 ∧ size (lowBits r) < 261888 - 196 ∧ size (centred ct0) < 261888 ∧
    weight h ≤ 55 then some ⟨ct, z, h⟩ else none)
end Attempt

/-! ## The claims about one attempt -/

/-- `Stock.attempt` draws `y` and runs `stockOn`. -/
def Split : Prop := ∀ (Q : Type) (R : Q → Type) (hash : Bytes → Prog Q R Out) (A : Mat) (s : Pair) (mu : Bytes),
  Stock.attempt hash 55 A s mu = (do stockOn hash A s mu (modq (← sample (boxInt 5 (-524287) 1048575))))
/-- **An accepted attempt is a stock pass** (Lemma 2). For a short key, if the test passes, then FIPS 204's loop on the
attempt's nonce `y` signs, with the same `w₁` and `c`, and gives the attempt's signature. -/
def StockPass : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (mu : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
  let hash := LowerBounds.Exact.fixedHash H
  Env.closed.Pr (do
    let r ← settle hash A s J X P mu
    r.2.elim (pure True) fun σ => do pure ((← stockOn hash A s mu (nonceOf X P)) = some σ)) = 1
/-- Every accepted attempt gives a signature that the stock verifier accepts, with its limit of 55 hints. -/
def Signs : Prop := ∀ (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (m : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
  let hash := LowerBounds.Exact.fixedHash H
  let pk := PK.of a (image a.2 s)
  Env.closed.Pr (do
    let r ← settle hash a.2 s J X P (← digest hash pk m)
    r.2.elim (pure True) (accepts hash 55 pk m)) = 1
/-- **One distribution** (Lemma 3). Fix the hash, the matrix, a short key, `μ`, the known pieces and the rounding `g`. An
attempt shows a given accepted outcome with signature `σ` exactly `κ` times as often as a stock pass signs `σ` and Fit
rebuilds that outcome from it. -/
def OneLaw : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (g : Vec 5 (ZMod 8)) (P : Piece → AttemptPiece) (mu : Bytes) (x : Shown) (σ : Sig), size s.1 ≤ 4 → size s.2 ≤ 4 →
  let hash := LowerBounds.Exact.fixedHash H
  Env.closed.Pr ((· = (x, some σ)) <$> attempt hash A s J X g P mu) = Gyre.Online.kappa * Env.closed.Pr (do
    let answer ← Stock.attempt hash 55 A s mu
    pure (answer = some σ ∧ (← fit hash A (image A s) J X g P σ) = some x))
/-- **A uniform view** (Lemma 4, first part). Put a uniform vector, shifted by any `e`, in place of the hidden piece's
`A m_J - m'_J`, and draw its dither `u'_J` uniformly. Then `w₁` and `ψ'` are uniform, whatever the pieces of the nonce, the
other attempt pieces, the key and the hash. -/
def Hides : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (b : Piece → Vec 6 Fq) (u : Piece → Vec 6 (Fin 16)) (e : Vec 6 Fq) (mu : Bytes),
  ((unif (Vec 6 Fq × Vec 6 (Fin 16))).bind fun bu =>
    (LowerBounds.Exact.law (outcome (LowerBounds.Exact.fixedHash H) A s X (update b J (bu.1 + e)) (update u J bu.2) mu)).map
      fun r => (r.1.1, r.1.2.1)) = unif (Vec 6 (ZMod 16) × Vec 6 Fq)
/-- **A uniform view** (Lemma 4, second part). If moreover the hidden nonce piece is drawn among those that give `g`, the
whole view is uniform, with `c~` and `c` from its high bits. -/
def UniformView : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (g : Vec 5 (ZMod 8)) (b : Piece → Vec 6 Fq) (u : Piece → Vec 6 (Fin 16)) (e : Vec 6 Fq) (mu : Bytes),
  ((given (unif NoncePiece) fun x => gOf (update X J x) = g).bind fun x =>
    (unif (Vec 6 Fq × Vec 6 (Fin 16))).bind fun bu =>
      LowerBounds.Exact.law (outcome (LowerBounds.Exact.fixedHash H) A s (update X J x) (update b J (bu.1 + e)) (update u J bu.2) mu)) =
  (unif View).map fun v => (v, ctOf H mu v.1, cOf H mu v.1)
/-- A uniform view passes the tests (T1) and (T3), which read neither `c` nor `w₁`, with chance under `0.16` (it is about
`0.1563`), so it passes the whole test with at most that chance, whatever the challenge. -/
def Rare : Prop := (unif View).toOuterMeasure {v | (∀ k, 3648 ≤ (v.2.1 k).val ∧ (v.2.1 k).val < q - 3648) ∧
  ∀ i, 1696 ≤ (v.2.2 i).val ∧ (v.2.2 i).val < q - 1696} ≤ 16 / 100
end Nunatak

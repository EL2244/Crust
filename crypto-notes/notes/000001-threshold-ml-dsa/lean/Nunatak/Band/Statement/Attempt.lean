import Nunatak.Statement.Protocol
/-! # One attempt, with the unsent bits as the mask

Parties, pieces and rounding are those of Nunatak, the two-of-three signer (`Nunatak.Statement.Attempt`): piece 0 (`A`) is
held by the dealer and the first signer, piece 1 (`B`) by the dealer and the second signer, and piece 2 (`C`) by the two
signers. Here there are no masks `m` and `m'`, each nonce serves one attempt, and the two roundings have the precisions 17
and 16, with cells of `κ = 64` and `κ' = 128` points.

On a message each piece `K` has its part `(ψ_K, ψ'_K)` of the response, and `ψ` and `ψ'` are the sums of the three parts. The
holder of `A` or `B` adds a public offset `(ζ, ζ')` to its part and sends only the top 5 bits of each value on the side of
`ψ` and the top 6 on the side of `ψ'`, which name a *coarse cell*. The cells of the two parts confine each coefficient of `ψ`
and `ψ'` to an *arc*. The coefficients whose arc leaves the test in doubt form the *band*, with about 160 of 2,816 members in
simulations. If the band has at most 190 members, the signers send 12 or 11 more bits on it, which name a *fine cell* of
64 points, and decide the test in public. The rest of `ψ` opens only on a pass. The bits that stay unsent are the mask.

An accepted attempt is a pass of FIPS 204's loop on `y = Σ_K ⌊X_K/8⌋ - 2G g - G` that signs (`StockPass`, `Signs`). It shows
what a stock pass that signs shows beside a fresh draw of the hidden dithers, and is `κ₀ = (2^23/q)^1280` times as likely
(`OneLaw`). A uniform offset turns the unsent bits into a uniform mask (`Offset`). -/
noncomputable section
namespace Nunatak.Band
open Classical Finset Function Common
open Nunatak.Protocol (Signer pieceOf ModPair keyPart xi complete)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-! ## Cells, arcs, the band and the test -/

/-- The offsets `(ζ_J, ζ'_J)` for the part of piece `A` (entry 0) and of piece `B` (entry 1). -/
abbrev Offsets := Signer → ModPair
/-- The top 5 of the 23 bits of each value on the side of `ψ`, and the top 6 on the side of `ψ'`. -/
abbrev Top := Vec 5 (Fin 32) × Vec 6 (Fin 64)
/-- A set of coefficients of `ψ` and a set of coefficients of `ψ'`. -/
abbrev Places := Finset (Fin (5 * 256)) × Finset (Fin (6 * 256))
/-- The next 12 bits on the side of `ψ`, and the next 11 on the side of `ψ'`, at some places. Six low bits stay unsent. -/
abbrev Fine := Vec 5 (Option (Fin 4096)) × Vec 6 (Option (Fin 2048))
/-- The low 18 bits of each value on the side of `ψ`. -/
abbrev Low := Vec 5 (Fin (2 ^ 18))
/-- The coarse cells of a part. -/
def topOf (v : ModPair) : Top :=
  (fun i => Fin.ofNat _ ((v.1 i).val / 2 ^ 18), fun k => Fin.ofNat _ ((v.2 k).val / 2 ^ 17))
/-- The fine cells of a part at the places `π`, less the bits that the coarse cells give. -/
def fineOf (π : Places) (v : ModPair) : Fine :=
  (fun i => if i ∈ π.1 then some (Fin.ofNat _ ((v.1 i).val / 2 ^ 6)) else none,
    fun k => if k ∈ π.2 then some (Fin.ofNat _ ((v.2 k).val / 2 ^ 6)) else none)
/-- What the coarse cells leave of a part on the side of `ψ`. -/
def lowOf (v : ModPair) : Low := fun i => Fin.ofNat _ (v.1 i).val
/-- The count of places. -/
def members (π : Places) : ℕ := #π.1 + #π.2
/-- The start and the length of cell number `a` of width `2^w` in `[0, q)`. The last cell is shorter. -/
def cellAt (w a : ℕ) : ℤ × ℤ := (2 ^ w * a, min (2 ^ w) (q - 2 ^ w * a))
/-- The arc `[λ₀, λ₁]` to which a cell of each sent part confines the sum, where `base` is the part of piece `C` less both
offsets. It starts at `base` plus both starts, modulo `q`, and has `L_A + L_B - 1` points. -/
def arc (base : Fq) (cA cB : ℤ × ℤ) : ℤ × ℤ :=
  let lo : ℤ := (base + (cA.1 : Fq) + (cB.1 : Fq)).val
  (lo, lo + cA.2 + cB.2 - 2)
/-- An arc of `ψ` lies, with no wrap, in `[κ + 8β, q - κ - 8β)`, for `κ = 64` and `β = 196`. -/
def InsideZ (a : ℤ × ℤ) : Prop := 1632 ≤ a.1 ∧ a.2 < q - 1632
/-- An arc of `ψ'` lies, with no wrap, in `[κ' + 16β, q - κ' - 16β)`, for `κ' = 128`. -/
def InsideR (a : ℤ × ℤ) : Prop := 3264 ≤ a.1 ∧ a.2 < q - 3264
/-- What both signers know when they test: `w₁`, `δ = c t₀`, the part of piece `C` less both offsets, and the dither `u'_C`. -/
structure Shared where (w1 : Vec 6 (ZMod 16)) (delta : Vec 6 ℤ) (base : ModPair) (uC : Vec 6 ℤ)
section Test
variable (p : Shared)
/-- `r⁺ = ⌊(λ₁ + w₁ - 8G - u'_C)/16⌋`, an upper bound on the low bits of `w - c s₂`. -/
def rHigh (k : Fin (6 * 256)) (a : ℤ × ℤ) : ℤ := (a.2 + (p.w1 k).val - 8 * G - p.uC k) / 16
/-- `r⁻ = ⌈(λ₀ + w₁ - 8G - u'_C - 30)/16⌉`, a lower bound, since `u'_A + u'_B ≤ 30`. -/
def rLow (k : Fin (6 * 256)) (a : ℤ × ℤ) : ℤ := -((30 + p.uC k + 8 * G - (p.w1 k).val - a.1) / 16)
/-- The largest value below the range that takes no hint: `-γ₂`, or `-γ₂ - 1` at `w₁ = 0`. -/
def bottom (k : Fin (6 * 256)) : ℤ := if p.w1 k = 0 then -261889 else -261888
/-- Some value of the arc could take a hint. -/
def MayHint (k : Fin (6 * 256)) (a : ℤ × ℤ) : Prop :=
  261888 < rHigh p k a + p.delta k ∨ rLow p k a + p.delta k ≤ bottom p k
/-- Each value of the arc takes a hint. -/
def MustHint (k : Fin (6 * 256)) (a : ℤ × ℤ) : Prop :=
  261888 < rLow p k a + p.delta k ∨ rHigh p k a + p.delta k ≤ bottom p k
variable (top : Signer → Top) (fine : Signer → Fine)
/-- The arcs from the coarse cells. -/
def coarseZ (i : Fin (5 * 256)) : ℤ × ℤ := arc (p.base.1 i) (cellAt 18 ((top 0).1 i)) (cellAt 18 ((top 1).1 i))
def coarseR (k : Fin (6 * 256)) : ℤ × ℤ := arc (p.base.2 k) (cellAt 17 ((top 0).2 k)) (cellAt 17 ((top 1).2 k))
/-- The arcs from the fine cells. -/
def fineZ (i : Fin (5 * 256)) : ℤ × ℤ :=
  let at' (j : Signer) := cellAt 6 (4096 * ((top j).1 i).val + (((fine j).1 i).getD 0).val)
  arc (p.base.1 i) (at' 0) (at' 1)
def fineR (k : Fin (6 * 256)) : ℤ × ℤ :=
  let at' (j : Signer) := cellAt 6 (2048 * ((top j).2 k).val + (((fine j).2 k).getD 0).val)
  arc (p.base.2 k) (at' 0) (at' 1)
/-- The band: each coefficient whose coarse arc is not inside, or may take a hint and need not. -/
def bandOf : Places :=
  (univ.filter fun i => ¬ InsideZ (coarseZ p top i),
    univ.filter fun k => ¬ InsideR (coarseR p top k) ∨
      (MayHint p k (coarseR p top k) ∧ ¬ MustHint p k (coarseR p top k)))
/-- The test: the band has at most 190 members, each fine arc on it is inside, and at most 55 coefficients may take a hint,
by their fine arcs on the band and their coarse arcs elsewhere. -/
def Accepts : Prop :=
  let π := bandOf p top
  members π ≤ 190 ∧ (∀ i ∈ π.1, InsideZ (fineZ p top fine i)) ∧ (∀ k ∈ π.2, InsideR (fineR p top fine k)) ∧
    #{k | MayHint p k (if k ∈ π.2 then fineR p top fine k else coarseR p top k)} ≤ 55
end Test

/-! ## The attempt -/

/-- The dithers `u'` of one piece. -/
abbrev Dither := Vec 6 (Fin 16)
/-- The public rounding `g = Rnd₈(X_A, X_B, X_C)` of a nonce, at precision 17. -/
def gOf (X : Piece → NoncePiece) : Vec 5 (ZMod 8) := fun i => rnd 8 17 (X 0 i) (X 1 i) (X 2 i)
/-- `X'_K = 16 W_K + u'_K + [K = C] 8G`, for `W_K = A(⌊X_K/8⌋ - [K = C](2G g + G))`. -/
def commitPiece (A : Mat) (g : Vec 5 (ZMod 8)) (K : Piece) (x : NoncePiece) (u : Dither) : Vec 6 (ZMod (16 * q)) :=
  x'Of K (wOf A K g x 0) u
/-- The high bits `w₁ = Rnd₁₆(X'_A, X'_B, X'_C)`, at precision 16. -/
def highOf (A : Mat) (X : Piece → NoncePiece) (u : Piece → Dither) : Vec 6 (ZMod 16) := fun k =>
  let x' K := commitPiece A (gOf X) K (X K) (u K) k
  rnd 16 16 (x' 0) (x' 1) (x' 2)
/-- The part `(ψ_K, ψ'_K) = (X_K + 8 c s_{1,K}, X'_K - 16 c s_{2,K})` modulo `q`, for the piece `sK` of the key. -/
def part (A : Mat) (g : Vec 5 (ZMod 8)) (K : Piece) (x : NoncePiece) (u : Dither) (c : Fin 256 → ℤ) (sK : ModPair) :
    ModPair := (xi x, fun k => ((commitPiece A g K x u k).val : Fq)) + keyPart c sK
/-- The nonce of the signature: `y = Σ_K ⌊X_K/8⌋ - 2G g - G`. -/
def nonceOf (X : Piece → NoncePiece) : Vec 5 Fq := modq fun i => (∑ K, top (X K) i) - 2 * G * ((gOf X i).val : ℤ) - G
/-- What the adversary names for an attempt: the piece `J` that it lacks, the rounding `g`, its two pieces of the nonce, of
the dithers and of the key (entry `J` is not read), and the offsets, which are read only if it lacks `C`. -/
structure Named where
  (J : Piece) (g : Vec 5 (ZMod 8)) (X : Piece → NoncePiece) (u : Piece → Dither) (key : Piece → ModPair)
  (offsets : Offsets)
/-- The three parts at the challenge `c`, where the part of `J` is the sum `(ψ, ψ')` of the view less the two known parts. -/
def Named.parts (n : Named) (A : Mat) (c : Fin 256 → ℤ) (v : View) : Piece → ModPair :=
  complete n.J (fun K => part A n.g K (n.X K) (n.u K) c (n.key K)) (v.2.2, v.2.1)
/-- The offsets: a dealer, which lacks `C`, holds all that fixes them, so it names them. For a signer they are uniform. -/
def Named.draw (n : Named) : PMF Offsets := if n.J = 2 then pure n.offsets else unif Offsets
/-- The signer that sends the part of a piece, if any. -/
def sender (J : Piece) : Option Signer := if J = 0 then some 0 else if J = 1 then some 1 else none
/-- What an attempt shows before its last opening: `w₁`, the offsets, the band and the verdict, and, to a signer, the coarse
cells of the part that it lacks, with the fine cells on the band if the band is within the cap. -/
structure Seen where
  (w1 : Vec 6 (ZMod 16)) (offsets : Offsets) (top : Option Top) (band : Places) (fine : Option Fine) (pass : Bool)
/-- All that an attempt shows: on a pass, `ψ` too. -/
abbrev Shown := Seen × Option (Vec 5 Fq)
/-- What the parts `r` show to the party that lacks `J`. -/
def shownOf (t : Vec 6 Fq) (c : Fin 256 → ℤ) (J : Piece) (r : Piece → ModPair) (ζ : Offsets) (w1 : Vec 6 (ZMod 16))
    (uC : Vec 6 ℤ) : Shown :=
  let v (i : Signer) := r (pieceOf i) + ζ i
  let p : Shared := ⟨w1, scale c (low t), r 2 - ζ 0 - ζ 1, uC⟩
  let top (i : Signer) := topOf (v i)
  let π := bandOf p top
  let fine (i : Signer) := fineOf π (v i)
  (⟨w1, ζ, (sender J).map top, π, if members π ≤ 190 then (sender J).map fine else none, decide (Accepts p top fine)⟩,
    if Accepts p top fine then some (∑ K, r K).1 else none)
/-- A dither as integers. -/
def ditherInt (u : Dither) : Vec 6 ℤ := fun k => ((u k : ℕ) : ℤ)

section Attempt
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
/-- An attempt on `μ` whose hidden nonce piece `x`, hidden dither `u` and offsets `ζ` are fixed: what it shows, and on a pass
its signature, with `z = (ψ + g - Σ_K (X_K mod 8))/8 - G`. -/
def settle (A : Mat) (s : Pair) (n : Named) (x : NoncePiece) (u : Dither) (ζ : Offsets) (mu : Bytes) :
    Prog Q R (Shown × Option Sig) := do
  let X := update n.X n.J x
  let u := update n.u n.J u
  let w1 := highOf A X u
  let (ct, c) ← challengeOf hash mu w1
  let v : View := (w1, psi'Of (fun K => commitPiece A (gOf X) K (X K) (u K)) c s, psiOf X c s)
  let out := shownOf (image A s) c n.J (n.parts A c v) ζ w1 (ditherInt (u 2))
  pure (out, out.2.map fun _ => signature A (image A s) ct c (gOf X) v (ditherSum fun K => dither (X K)) 0)
/-- One attempt. The hidden nonce piece is uniform among those that give the rounding `g`, and the hidden dither is uniform. -/
def attempt (A : Mat) (s : Pair) (n : Named) (mu : Bytes) : Prog Q R (Shown × Option Sig) := do
  let x ← sample (given (unif NoncePiece) fun x => gOf (update n.X n.J x) = n.g)
  settle hash A s n x (← sample (unif Dither)) (← sample n.draw) mu
/-- The simulated view, which reads no key: `w₁`, `ψ'` and `ψ` are uniform. If `u'_C` is hidden, it is the residue
`w₁ + ψ' - u'_A - u'_B` modulo 16, which is its true value wherever `ψ'` lies inside, and the test reads it only there. -/
def flat (A : Mat) (t : Vec 6 Fq) (n : Named) (mu : Bytes) : Prog Q R Shown := do
  let v ← sample (unif View); let ζ ← sample n.draw
  let (_, c) ← challengeOf hash mu v.1
  let uC : Vec 6 ℤ := if n.J = 2 then fun k =>
      (((v.1 k).val : ℤ) + (v.2.1 k).val - ditherInt (n.u 0) k - ditherInt (n.u 1) k) % 16 else ditherInt (n.u 2)
  pure (shownOf t c n.J (n.parts A c v) ζ v.1 uC)
/-- Fit: from a stock signature, draw the hidden dithers `u_J` and `u'_J` and the offsets, rebuild `ψ = 8(z + G) + U - g` and
`ψ' = 16 r + U' + 8G - w₁` over the integers, with `w₁` and `r` the high and low bits of `A z - c t`, and keep what they show
if they lie in `[0, q)` and pass the test. -/
def fit (A : Mat) (t : Vec 6 Fq) (n : Named) (σ : Sig) : Prog Q R (Option Shown) := do
  let c := sampleInBall (← hash σ.ct)
  let d ← sample (unif (Vec 5 (ZMod 8))); let u ← sample (unif Dither); let ζ ← sample n.draw
  let u := update n.u n.J u
  let U := ditherSum (update (fun K => dither (n.X K)) n.J d)
  let r := A.app σ.z - scale c t
  let psi : Vec 5 ℤ := fun i => 8 * (centred σ.z i + G) + U i - (n.g i).val
  let psi' : Vec 6 ℤ := fun k => 16 * lowBits r k + (∑ K, ditherInt (u K) k) + 8 * G - (highBits r k).val
  let v : View := (highBits r, modq psi', modq psi)
  let out := shownOf t c n.J (n.parts A c v) ζ v.1 (ditherInt (u 2))
  pure (if (∀ i, 0 ≤ psi i ∧ psi i < q) ∧ (∀ k, 0 ≤ psi' k ∧ psi' k < q) ∧ out.2 ≠ none then some out else none)
end Attempt

/-! ## The claims about one attempt -/

/-- **An accepted attempt is a stock pass.** For a short key, if the test passes, then FIPS 204's loop on the
attempt's nonce signs and gives the attempt's signature. `Assembles` (`Statement.Completes`) says that step 5 of the protocol
outputs this signature. -/
def StockPass : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (n : Named) (x : NoncePiece) (u : Dither) (ζ : Offsets)
    (mu : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
  Env.closed.Pr (do
    let r ← settle (fixedHash H) A s n x u ζ mu
    r.2.elim (pure True) fun σ => do
      pure ((← stockOn (fixedHash H) A s mu (nonceOf (update n.X n.J x))) = some σ)) = 1
/-- Every accepted attempt gives a signature that the stock verifier accepts, with its limit of 55 hints. -/
def Signs : Prop := ∀ (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (n : Named) (m : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
  let pk := PK.of a (image a.2 s)
  Env.closed.Pr (do
    let r ← attempt (fixedHash H) a.2 s n (← digest (fixedHash H) pk m)
    r.2.elim (pure True) (accepts (fixedHash H) 55 pk m)) = 1
/-- **One distribution.** An attempt shows a given accepted outcome with signature `σ` exactly `κ₀` times as often
as a stock pass signs `σ` and Fit rebuilds that outcome from it. -/
def OneLaw : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (n : Named) (mu : Bytes) (x : Shown) (σ : Sig),
  size s.1 ≤ 4 → size s.2 ≤ 4 →
  Env.closed.Pr ((· = (x, some σ)) <$> attempt (fixedHash H) A s n mu) = Gyre.Online.kappa * Env.closed.Pr (do
    let answer ← Stock.attempt (fixedHash H) 55 A s mu
    pure (answer = some σ ∧ (← fit (fixedHash H) A (image A s) n σ) = some x))
/-- **An offset turns truncation into a mask.** Let `ζ` be uniform, `a` the number of the cell of `ψ + ζ` and `r`
its place in the cell. The first part is the content of the claim: whatever `ψ` is, each pair `(a, r)` with `r` inside the cell
has the chance `1/q`, so `r` is uniform on the cell given `a`, and the pair is independent of `ψ`. The second part is an identity
that holds for every `ζ`, namely `ζ = 2^w a - (ψ - r)`. It ties the offset to the cell: given `a`, each of `ζ` and `ψ - r`
fixes the other. -/
def Offset : Prop := ∀ (w : ℕ) (ψ : Fq),
  (∀ a r : ℕ, ((unif Fq).map fun ζ => ((ψ + ζ).val / 2 ^ w, (ψ + ζ).val % 2 ^ w)) (a, r) =
    if (r : ℤ) < (cellAt w a).2 then (q : ℝ≥0∞)⁻¹ else 0) ∧
  ∀ ζ : Fq, ζ = ((2 ^ w * ((ψ + ζ).val / 2 ^ w) : ℕ) : Fq) - (ψ - (((ψ + ζ).val % 2 ^ w : ℕ) : Fq))
/-- A simulated view passes with chance under `0.19`. The two windows alone give about `0.1835`. This is an upper bound alone.
`FlatPasses` (`Statement.Rate`) is the lower bound. -/
def Rare : Prop := ∀ (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (n : Named) (mu : Bytes),
  Env.closed.Pr ((·.2 ≠ none) <$> flat (fixedHash H) A t n mu) ≤ 19 / 100
end Nunatak.Band

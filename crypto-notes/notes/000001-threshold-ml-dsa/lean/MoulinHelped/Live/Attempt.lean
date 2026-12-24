import MoulinHelped.Model.Claims
import MoulinHelped.Model.Steps
import Common.Tools.Mean
import MoulinHelped.Model.Correct
/-! # One honest attempt, on the values that a batch draws

In the game whose outputs come from their ideal distribution, a batch draws at its commit point the nonce, the noise, the
mask and the summed dither of f + 1 rounding parties afresh. The claims take a sum of two exact Gaussians (`Task.blurred`) in place of this dither. What the
past has fixed is a `Past`. The challenge comes from
answers of H at new points, so it is independent of the draw. The claims bound the chance that the attempt gives no
signature, apart from the chance of more than 55 hints, which `HintsFit` names. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Common Finset Moulin.Proof MoulinHelped.Correct Classical Shared.Games
open Moulin (Fp)
open scoped ENNReal
variable {G : Setup}

/-- The draws of one block: the nonces, and for each attempt the coin of the noise and the mask. -/
abbrev BlockDraw := Block × (Fin 4 → Coin × Fp)
/-- Attempt i of the block is accepted under the key s and the challenge c. -/
def AcceptedAt (s : Pair) (c : Fin 256 → ℤ) (i : Fin 4) (z : BlockDraw) : Prop :=
  Accepts Class.c32.row ((logRatio Class.c32.row (slice (Block.nonce z.1) i) s c : ℤ) + Coin.gn (z.2 i).1 + (z.2 i).2) (z.2 i).2
/-- What the past of a batch fixes for one attempt: the task, the part C of the nonce mod q and the part o of the nonce
mod P that the other rounding parties hold, the dithers that the fresh sum replaces, and those that it leaves. -/
structure Past (G : Setup) where (t : Task G) (C : Both Fq) (o : ℕ → Fp) (others rest : Pair)
/-- The nonce mod q, from the nonce x and the fresh sum δ of dithers. -/
def Past.y (π : Past G) (x δ : Pair) : Both Fq :=
  let r := rounded π.t (fun g => flat (modP x) g - π.o g) (δ - π.others); π.C + (modq r.1, modq r.2)
/-- The rounding parties were honest: the nonce mod q is an integer vector near x / (2 g). -/
def Past.Lifts (π : Past G) : Prop := ∀ (β : Block) (i : Fin 4) (δ : Pair), let x := slice (Block.nonce β) i
  ∃ y : Pair, π.y x δ = (modq y.1, modq y.2) ∧ Near π.t.row.sc1 (#π.t.rounders + 1) x.1 (δ + π.rest).1 y.1 ∧
    Near π.t.row.sc2 (#π.t.rounders + 1) x.2 (δ + π.rest).2 y.2
/-- The dithers that the draw leaves are of typical size. -/
def Typical (ρ : Pair) : Prop := let s := IdealSigner.dev Class.c32.row.d2
  (∀ k, |(ρ.1 k : ℝ)| ≤ 140000 * Moulin.P) ∧ (∀ k, |(ρ.2 k : ℝ)| ≤ 12 * s) ∧ ∑ k, (ρ.2 k : ℝ) ^ 2 ≤ 3 / 2 * 1536 * s ^ 2
/-- A committee of class c32 that bears 1 to 63 corrupt parties, with honest rounding parties and typical dithers. -/
def Past.Ok (π : Past G) : Prop := π.t.row = Class.c32.row ∧ 1 ≤ π.t.f ∧ π.t.f ≤ 63 ∧ #π.t.rounders = 2 * π.t.f + 1 ∧
  π.t.roundingRow.d1 = narrowChain π.t.f π.t.row.d1 ∧ π.t.roundingRow.d2 = narrowChain π.t.f π.t.row.d2 ∧ π.Lifts ∧ Typical π.rest
/-- The rounded commitment of the nonce y. -/
def digitsOf (A : Mat) (y : Both Fq) : Digits := enc' 14 (A.app y.1 + y.2)
/-- The pick, from the answers o at its 16 points and o' at the 16 seeds of challenges. -/
def pickFrom (A : Mat) (wt : Digits) (o o' : Fin 16 → Out) : Option Pick :=
  (first fun j => sampleInBall (o' j)).map fun j => ⟨least Class.c32.row A wt j, take 48 (o j), sampleInBall (o' j)⟩
/-- The signature on the nonce y under the key k and the pick p. The seed of the matrix plays no part in its bounds. -/
def signatureOf (rho : Rho) (A : Mat) (k : Pair) (y : Both Fq) (p : Pick) : Sig :=
  assemble ⟨rho, A, high (image A k)⟩ (digitsOf A y) p (y.1 + offset p.k + scale p.c (modq k.1))
/-- The mean of F over the draw of attempt i, where two exact discrete Gaussians stand for the f + 1 dithers, and over the answers of H. -/
def Past.mean (π : Past G) (A : Mat) (i : Fin 4) (F : BlockDraw → Both Fq → Option Pick → ℝ≥0∞) : ℝ≥0∞ :=
  Common.mean (unif BlockDraw) fun z => Common.mean π.t.blurred fun δ => let y := π.y (slice (Block.nonce z.1) i) δ
    Common.mean (each 16 fun _ => unif Out) fun o => Common.mean (each 16 fun _ => unif Out) fun o' => F z y (pickFrom A (digitsOf A y) o o')
/-- The chance that the attempt has no pick, is rejected, or is not short. -/
def Past.fails (π : Past G) (rho : Rho) (A : Mat) (k : Pair) (i : Fin 4) : ℝ≥0∞ :=
  π.mean A i fun z y q => ind ¬ ∃ p ∈ q, AcceptedAt k p.c i z ∧ Short A k y p (signatureOf rho A k y p)
/-- The chance that the attempt has a pick and needs more than 55 hints. -/
def Past.hints (π : Past G) (rho : Rho) (A : Mat) (k : Pair) (i : Fin 4) : ℝ≥0∞ :=
  π.mean A i fun _ y q => ind (∃ p ∈ q, 55 < KeyOnly.weight (signatureOf rho A k y p).h)

/-- **One attempt.** It fails with chance at most 0.622 plus the chance of too many hints. -/
def OneAttempt : Prop := ∀ (G : Setup) (π : Past G) rho A k i, π.Ok → InRange k → Passes Class.c32.row k →
  π.fails rho A k i ≤ .ofReal 0.622 + π.hints rho A k i
/-- Under the matrix A and the key k, each attempt needs more than 55 hints with chance at most δ. -/
def HintsFitAt (δ : ℝ≥0∞) (A : Mat) (k : Pair) : Prop := ∀ (G : Setup) (π : Past G) rho i, π.Ok → π.hints rho A k i ≤ δ
/-- **The premise on hints**, which is not proved: for all but a share ε of matrices and keys, an attempt needs
more than 55 hints with chance at most δ. -/
def HintsFit (δ ε : ℝ≥0∞) : Prop :=
  Common.mean (unif Mat) (fun A => Common.mean keyLaw fun k => ind (Passes Class.c32.row k ∧ ¬ HintsFitAt δ A k)) ≤ ε
end MoulinHelped.Live

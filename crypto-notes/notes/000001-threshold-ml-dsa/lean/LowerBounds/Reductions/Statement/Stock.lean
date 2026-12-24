import Common.Hardness
import Common.Regularity.Statement
import LowerBounds.Reductions.Statement.Shown
/-! # What a plain reduction to ML-DSA-65 demands

The claims of `Shown` at the stock signer, for every function `H` in the place of SHAKE256 and every `expandA`. The stock
game shows all of `t`, draws keys and nonces uniformly in place of ExpandS and ExpandMask, and stops the signer's loop after
`L` passes. SampleInBall reads at most 256 bytes and keeps a lighter challenge if they run out, where the standard reads on. That the matrices of the standard's
ExpandA are regular, as nearly all matrices are, is a heuristic. -/
noncomputable section
namespace LowerBounds.Reductions
open Common Classical Finset Function
open scoped ENNReal
variable {Msg Rep Coins : Type}

/-- A signature scheme that calls no oracle. -/
def Signer.closed (Γ : SigScheme Empty fun _ => Unit) : Signer Γ.PK Γ.SK Γ.Sig where
  keygen := Env.closed.law Γ.keygen
  sign sk m := Env.closed.law (Γ.sign sk m)
  valid pk m s := Env.closed.law (Γ.verify pk m s) = .pure True

/-- The seed, the matrix and the vector `t`. -/
abbrev Key := (Rho × Mat) × Vec 6 Fq
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : ℕ)
/-- ML-DSA-65 with a limit of `ω` hints. -/
def mldsa (ω : ℕ) : Signer Key ((Rho × Mat) × Pair) Sig :=
  .closed ((World.plain H expandA).mldsa true Stock.key L ω)
/-- The stock scheme. -/
abbrev stock := mldsa H expandA L 55
/-- The stock verifier without its limit on the number of hints: a hint has 1,536 bits. -/
abbrev lenient := (mldsa H expandA L 1536).valid
/-- The high bits `w₁` that the verifier recovers from a signature and hashes. -/
def point (k : Key) (σ : Sig) : Vec 6 (ZMod 16) := fun i =>
  useHint (σ.h i) ((k.1.2.app σ.z - scale (sampleInBall (H σ.ct)) (scaleUp (high k.2))) i)
/-- The matrix spreads the nonce evenly over the cells of HighBits, in the sense of `Common.Regularity`. -/
def Regular (A : Mat) : Prop := Regularity.fine A ≤ 1
/-- Each key of the protocol is `t = A s₁ + s₂` for some short `s₁, s₂`, however it was made. Stock keys have coefficients
in `[-4, 4]`, and sums of many such keys fit too. -/
def ShortKeys (P : Protocol Key Msg Rep) : Prop :=
  ∀ k ∈ P.setup.support, ∃ s : Pair, size s.1 ≤ 10000 ∧ size s.2 ≤ 1248 ∧ k.1.2 = image k.1.1.2 s

/-- The strong game of these claims is the game SUF-CMA of `Common`, in the world where the hash functions are fixed. -/
def StrongIsSuf : Prop :=
  ∀ H expandA L (B : Key → WithSigner Sig (Bytes × Sig)),
    ((stock H expandA L).strong (stock H expandA L).valid B).toReal = (World.plain H expandA).suf65 true L fun k =>
      (B k).via fun m => call (R := Two (fun _ : Empty => Unit) fun _ => Option Sig) (Sum.inr m)

/-! ## Facts on the stock signer -/

/-- Under a short key a forgery on a message that was not requested always exists, such as `z = c s₁` with no hint at the point
`w₁ = 0`. -/
def AllSignable : Prop :=
  ∀ H expandA L (Msg Rep : Type) (P : Protocol Key Msg Rep), ShortKeys P → ∃ forge, Forges P (stock H expandA L) forge
/-- All but a share `2^(-395)` of the matrices are regular. -/
def MostlyRegular : Prop := chance (unif Mat) (¬ Regular ·) ≤ 1 / 2 ^ 395
/-- Under a regular matrix, an answer of the signer has a given point with probability at most `L 2^(-6142)`, among `2^6144` points. -/
def FreshPoint : Prop :=
  ∀ H expandA L, ∀ k ∈ (stock H expandA L).keygen.support, Regular k.1.1.2 → ∀ m u,
    chance ((stock H expandA L).sign k.2 m) (fun o => ∃ σ, o = some σ ∧ point H k.1 σ = u) ≤ L / 2 ^ 6142
/-- An answer of the signer is a given signature with probability at most `L 2^(-25600)`, since only one nonce gives it. -/
def FreshSignature : Prop :=
  ∀ H expandA L sk m σ₀, chance ((stock H expandA L).sign sk m) (fun o => ∃ σ, o = some σ ∧ σ = σ₀) ≤ L / 2 ^ 25600
/-- No answer of the signer has more than 55 hints. -/
def FewHints : Prop :=
  ∀ H expandA L sk m, chance ((stock H expandA L).sign sk m) (fun o => ∃ σ, o = some σ ∧ 55 < weight σ.h) = 0
/-- The triples that the stock signer can give, told from public values: with `r = A z - c t`, the response is short, the low
bits of `r` keep `β` from the edge of their cell, the point is the cell of `r`, and there are at most 55 hints. -/
def InStockSet (k : Key) (σ : Sig) : Prop :=
  let r := k.1.2.app σ.z - scale (sampleInBall (H σ.ct)) k.2
  size (centred σ.z) < 524288 - 196 ∧ size (lowBits r) < 261888 - 196 ∧ point H k σ = highBits r ∧ weight σ.h ≤ 55
/-- Each answer of the signer lies in this set. -/
def StockSet : Prop :=
  ∀ H expandA L, ∀ k ∈ (stock H expandA L).keygen.support, ∀ m,
    chance ((stock H expandA L).sign k.2 m) (fun o => ∃ σ, o = some σ ∧ ¬ InStockSet H k.1 σ) = 0
/-- An answer lies near the nonce that made it. So a set `E` of pairs of a response `z` and low bits `r₀` of `A z - c t` holds
an answer with probability at most `L` times the chance that a uniform nonce `y`, with the low bits of `A y`, lies within
`β = 196` of `E`. -/
def NearNonce : Prop :=
  ∀ H expandA L (E : Vec 5 ℤ → Vec 6 ℤ → Prop), ∀ k ∈ (stock H expandA L).keygen.support, ∀ m,
    chance ((stock H expandA L).sign k.2 m) (fun o => ∃ σ, o = some σ ∧
      E (centred σ.z) (lowBits (k.1.1.2.app σ.z - scale (sampleInBall (H σ.ct)) k.1.2))) ≤
    L * chance (boxInt 5 (-524287) 1048575) fun y => ∃ z r, E z r ∧ size (y - z) ≤ 196 ∧
      size (lowBits (k.1.1.2.app (modq y)) - r) ≤ 196
/-- At most 128 of the 1,280 coefficients of the response lie in the outer half of their range. A Gaussian response of
deviation 124,000 has about 44 there. -/
def Narrow (σ : Sig) : Prop := #{i | 2 ^ 18 < (centred σ.z i).natAbs} ≤ 128
/-- An answer of the signer is narrow with probability at most `L 2^(-550)`. -/
def WideResponses : Prop :=
  ∀ H expandA L, ∀ k ∈ (stock H expandA L).keygen.support, ∀ m,
    chance ((stock H expandA L).sign k.2 m) (fun o => ∃ σ, o = some σ ∧ Narrow σ) ≤ L / 2 ^ 550

/-! ## The lower bounds -/

/-- The common premises: a plain reduction to the stock signer that proves the bound `φ, δ`, a watcher whose only
randomness is its coins, and a way to forge, which short keys give. -/
structure Plain (P : Protocol Key Msg Rep) (ν : PMF Coins) (n : ℕ) (φ : ℝ≥0∞ →o ℝ≥0∞)
    (δ : Adversary Key Sig Msg Rep Coins → ℝ≥0∞) (R : Reduction Key Sig Msg Rep) (W : Watcher Key Sig Msg Rep Coins)
    (forge : Key → Transcript Msg Rep → Bytes × Sig) : Prop where
  proves : R.Proves P (stock H expandA L) ν n φ δ
  test : W.test.Fixed
  follow : W.follow.Fixed
  forges : Forges P (stock H expandA L) forge

/-- **Sessions that end on a list.** Let a coalition list `K` points when it draws the message. It watches for a session that
ends on its list. The chance of that is at most `φ` of the chance of one explicit forger in the strong game, up to `δ`,
the chance of a matrix that is not regular, and a term that is negligible while the message is fresh and `K` stays well below `2^6142 / L`. That a coalition can list in
each unforgeable protocol with one round after the message, where any one of two or more signers may be corrupt and signers call `H` as a random oracle, is a
separate result. If the reduction sets an
oracle that the signers read after the message, the list runs over its answers, and the bound is empty once they reach
about `2^6142 / L` points. -/
def OneRound : Prop :=
  ∀ H expandA L (Msg Rep Coins : Type) (P : Protocol Key Msg Rep) (ν : PMF Coins) (n : ℕ) φ δ
    (R : Reduction Key Sig Msg Rep) (C : Lister (stock H expandA L) Msg Rep Coins) forge
    (list : Key → Transcript Msg Rep → Coins → Finset (Vec 6 (ZMod 16))) (Q N b K : ℕ) (κ : ℝ≥0∞),
    Plain H expandA L P ν n φ δ R C.watcher forge → R.Makes Q N → C.follow.Reads b → (∀ k v g, #(list k v g) ≤ K) →
    (∀ k v g σ, C.kind k v g σ → point H k σ ∈ list k v g) →
    (∀ k v m, chance ν (fun g => C.message k v g = m) ≤ κ) →
    C.watcher.finds P ν n ≤ φ ((stock H expandA L).strong (stock H expandA L).valid (C.watcher.forger ν R) +
      (chance (stock H expandA L).keygen (¬ Regular ·.1.1.2) + Q * (N * (b + 1)) * (κ + K * (L / 2 ^ 6142)))) +
      δ (C.watcher.forcing forge)

/-- **Sessions with few possible outputs.** Let the view at which the message is drawn fix a set of `K` signatures that holds
the output of each session that the coalition watches for. If honest parties send at most `ℓ` bits after the message and
the coalition reads no other oracle then, the outputs over all such strings form a set with `K < 2^(ℓ+1)`. Nobody writes it
out. Answers of another oracle that arrive after the draw count among the `ℓ` bits, unless it is a fixed function. The set reads no
earlier coin, so the coalition's secrets from preprocessing are fixed by averaging, or sent to itself through the view. -/
def FewOutputs : Prop :=
  ∀ H expandA L (Msg Rep Coins : Type) (P : Protocol Key Msg Rep) (ν : PMF Coins) (n : ℕ) φ δ
    (R : Reduction Key Sig Msg Rep) (C : Lister (stock H expandA L) Msg Rep Coins) forge
    (outs : Key → Transcript Msg Rep → Coins → Finset Sig) (Q N b K : ℕ) (κ : ℝ≥0∞),
    Plain H expandA L P ν n φ δ R C.watcher forge → R.Makes Q N → C.follow.Reads b → (∀ k v g, #(outs k v g) ≤ K) →
    (∀ k v g σ, C.kind k v g σ → σ ∈ outs k v g) → (∀ k v m, chance ν (fun g => C.message k v g = m) ≤ κ) →
    C.watcher.finds P ν n ≤ φ ((stock H expandA L).strong (stock H expandA L).valid (C.watcher.forger ν R) +
      Q * (N * (b + 1)) * (κ + K * (L / 2 ^ 25600))) + δ (C.watcher.forcing forge)

/-- **At most 3,159 bytes after the message.** Let the coalition compute the output of a session from the view at the draw,
its coin, and a string of at most 3,159 bytes. For messages of 32 fresh bytes, at most `2^64` passes and `2^128` pairs of a
call and a coin, the term beside the forger's chance is at most `2^(-127)`. -/
def ShortMessages : Prop :=
  ∀ H expandA L (Msg Rep Coins : Type) (P : Protocol Key Msg Rep) (ν : PMF Coins) (n : ℕ) φ δ
    (R : Reduction Key Sig Msg Rep) (C : Lister (stock H expandA L) Msg Rep Coins) forge
    (out : Key → Transcript Msg Rep → Coins → List Bool → Sig) (Q N b : ℕ),
    Plain H expandA L P ν n φ δ R C.watcher forge → R.Makes Q N → C.follow.Reads b → L ≤ 2 ^ 64 →
    Q * (N * (b + 1)) ≤ 2 ^ 128 → (∀ k v g σ, C.kind k v g σ → ∃ x, x.length ≤ 8 * 3159 ∧ σ = out k v g x) →
    (∀ k v m, chance ν (fun g => C.message k v g = m) ≤ 1 / 2 ^ 256) →
    C.watcher.finds P ν n ≤ φ ((stock H expandA L).strong (stock H expandA L).valid (C.watcher.forger ν R) +
      1 / 2 ^ 127) + δ (C.watcher.forcing forge)

/-- **Too many hints.** The chance that the protocol shows a triple with more than 55 hints that is valid in all else is
at most `φ` of the chance of one explicit forger in the strong game against the lenient verifier, up to `δ`. The signer
of that game keeps its limit of 55. `Lenient` reduces the form of this game with a random oracle to the lattice problems. -/
def HintGate : Prop :=
  ∀ H expandA L (Msg Rep Coins : Type) (P : Protocol Key Msg Rep) (ν : PMF Coins) (n : ℕ) φ δ
    (R : Reduction Key Sig Msg Rep) (W : Watcher Key Sig Msg Rep Coins) forge, Plain H expandA L P ν n φ δ R W forge →
    W.Only (fun k m σ => lenient H expandA L k m σ ∧ 55 < weight σ.h) →
    W.finds P ν n ≤ φ ((stock H expandA L).strong (lenient H expandA L) (W.forger ν R)) + δ (W.forcing forge)

/-- **Outside the stock set.** Let `V` be the stock verifier or a more lenient one. The chance that the protocol shows a triple
that `V` accepts and that lies outside the stock set is at most `φ` of the chance of one explicit forger in the strong game
against `V`, up to `δ`. -/
def OutsideStockSet : Prop :=
  ∀ H expandA L (Msg Rep Coins : Type) (P : Protocol Key Msg Rep) (ν : PMF Coins) (n : ℕ) φ δ
    (R : Reduction Key Sig Msg Rep) (W : Watcher Key Sig Msg Rep Coins) forge (V : Key → Bytes → Sig → Prop),
    Plain H expandA L P ν n φ δ R W forge → (∀ k m σ, (stock H expandA L).valid k m σ → V k m σ) →
    W.Only (fun k m σ => V k m σ ∧ ¬ InStockSet H k σ) →
    W.finds P ν n ≤ φ ((stock H expandA L).strong V (W.forger ν R)) + δ (W.forcing forge)

/-- **Narrow responses.** The chance that the protocol shows a valid signature with a narrow response is at most `φ` of the
chance of one explicit forger in the strong game, up to `δ` and `Q L 2^(-550)`. -/
def NarrowResponses : Prop :=
  ∀ H expandA L (Msg Rep Coins : Type) (P : Protocol Key Msg Rep) (ν : PMF Coins) (n : ℕ) φ δ
    (R : Reduction Key Sig Msg Rep) (W : Watcher Key Sig Msg Rep Coins) forge (Q N : ℕ),
    Plain H expandA L P ν n φ δ R W forge → R.Makes Q N →
    W.Only (fun k m σ => (stock H expandA L).valid k m σ ∧ Narrow σ) →
    W.finds P ν n ≤ φ ((stock H expandA L).strong (stock H expandA L).valid (W.forger ν R) + Q * (L / 2 ^ 550)) +
      δ (W.forcing forge)

end LowerBounds.Reductions

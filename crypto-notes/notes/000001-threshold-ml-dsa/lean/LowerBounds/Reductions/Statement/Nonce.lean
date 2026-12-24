import LowerBounds.Reductions.Statement.Stock
/-! # What a plain reduction demands of the nonce

The stock distribution dominates what a protocol with a plain reduction shows, even for tests that depend on the view and
the coin at the draw of the message. Earlier coins of the coalition are fixed by averaging, which takes a concave bound.
The second part counts how often one nonce can end in the stock set. With the claim `OutsideStockSet`, it bounds the pass
rate of one attempt on a fresh message. -/
noncomputable section
namespace LowerBounds.Reductions
open Common
open scoped ENNReal

/-- **Domination.** Let the view and the coin at the draw of the message fix a set `E` of pairs of a response `z` and low bits
of `A z - c t`. Under each good key, let a uniform nonce `y`, with the low bits of `A y`, lie within `β = 196` of `E` with probability
at most `ε`, in the mean over the coin. Then a session shows a valid signature in `E` with probability at most `φ` of the chance
of one explicit forger, plus the chance of a key that is not good and `Q N (b + 1)(κ + L ε)`, up to `δ`. The claim has content
when the last term is small. At `2^128` pairs of a call and a coin this asks for `ε` below `2^(-139)`, so a box that is narrower
than the stock one by a few `β` is not touched. -/
def Domination : Prop :=
  ∀ H expandA L (Msg Rep Coins : Type) (P : Protocol Key Msg Rep) (ν : PMF Coins) (n : ℕ) φ δ
    (R : Reduction Key Sig Msg Rep) (C : Lister (stock H expandA L) Msg Rep Coins) forge
    (E : Key → Transcript Msg Rep → Coins → Vec 5 ℤ → Vec 6 ℤ → Prop) (good : Key → Prop) (Q N b : ℕ) (κ ε : ℝ≥0∞),
    Plain H expandA L P ν n φ δ R C.watcher forge → R.Makes Q N → C.follow.Reads b →
    (∀ k v g σ, C.kind k v g σ → E k v g (centred σ.z) (lowBits (k.1.2.app σ.z - scale (sampleInBall (H σ.ct)) k.2))) →
    (∀ k v m, chance ν (fun g => C.message k v g = m) ≤ κ) →
    (∀ k, good k → ∀ v, chance (ν.bind fun g => (boxInt 5 (-524287) 1048575).map (g, ·)) (fun (g, y) => ∃ z r,
      E k v g z r ∧ size (y - z) ≤ 196 ∧ size (lowBits (k.1.2.app (modq y)) - r) ≤ 196) ≤ ε) →
    C.watcher.finds P ν n ≤ φ ((stock H expandA L).strong (stock H expandA L).valid (C.watcher.forger ν R) +
      (chance (stock H expandA L).keygen (¬ good ·.1) + Q * (N * (b + 1)) * (κ + L * ε))) + δ (C.watcher.forcing forge)

/-- The nonce `y` can end in a signature of the stock set for the digest `μ`, under some hint. -/
def EndsInside (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (mu : Bytes) (y : Vec 5 Fq) : Prop :=
  ∃ σ : Sig, σ.z = y + scale (sampleInBall (H σ.ct)) (modq s.1) ∧
    σ.ct = take 48 (H (mu ++ w1Encode (point H (a, image a.2 s) σ))) ∧ InStockSet H (a, image a.2 s) σ
/-- The vector lies within `B` of `2 γ₂ w₁ + c s₂` for some point `w₁` and the challenge that this point gives. -/
def NearSomePoint (H : Bytes → Out) (s : Pair) (mu : Bytes) (B : ℕ) (x : Vec 6 Fq) : Prop :=
  ∃ w : Vec 6 (ZMod 16), size (centred (x - ((fun i => 523776 * ((w i).val : Fq)) +
    scale (sampleInBall (H (take 48 (H (mu ++ w1Encode w))))) (modq s.2)))) ≤ B

/-- **One nonce ends inside in under one case of three.** Fix the key and the digest. Let `A y` give each product of arcs of 523,383 residues at most `1 + ε` times its
share. Then, for every hash function and every rule that picks the point or tests the attempt, the nonce ends in the stock
set with probability at most `0.3157 (1 + ε)`. A nonce that a filter kept before the message does not meet the premise, so
the count runs over all nonces drawn. A nonce that is tried again on another message lies outside. -/
def ThreeNonces : Prop :=
  ∀ H a s mu (Y : PMF (Vec 5 Fq)) (ε : ℝ≥0∞),
    (∀ x, chance Y (fun y => size (centred (a.2.app y - x)) ≤ 261691) ≤ (1 + ε) * (523383 / 8380417) ^ 1536) →
    chance Y (EndsInside H a s mu) ≤ (1 + ε) * (3157 / 10000)

/-- The stock nonce meets the premise, with `ε` at most 3.2 times the irregularity of the matrix, whose mean is at most `2^(-395)`. -/
def StockSpread : Prop :=
  ∀ A x, chance (modq <$> boxInt 5 (-524287) 1048575) (fun y => size (centred (Mat.app A y - x)) ≤ 261691) ≤
    (1 + .ofReal (3.2 * Regularity.fine A)) * (523383 / 8380417) ^ 1536

/-- **A test for the step under MLWE.** The game, the reduction and the cost of the test are left out. One test, which a
holder of the key runs, accepts `A y + x` for each short `x` if `y` ends in the
stock set, and it accepts a uniform vector with probability at most 0.3232. -/
def ThreeNoncesTest : Prop :=
  ∀ H a s mu, (∀ y x, EndsInside H a s mu y → size (centred x) ≤ 4 → NearSomePoint H s mu 261695 (a.2.app y + x)) ∧
    chance (unif (Vec 6 Fq)) (NearSomePoint H s mu 261695) ≤ 3232 / 10000

end LowerBounds.Reductions

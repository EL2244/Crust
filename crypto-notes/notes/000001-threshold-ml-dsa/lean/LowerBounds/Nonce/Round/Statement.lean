import Common.Dist
import LowerBounds.Reductions.Statement.Stock
/-! # Round nonces miss the stock signer's box

Let the nonce be a known offset plus a Gaussian, or plus any term whose mass falls with its length. A ball round the offset
is a test set. The stock signer's uniform nonce seldom comes near it, so a plain reduction cannot show responses in it. And
the round nonce seldom lies in the box and outside the ball. One radius serves all widths.

The adversary sees all of `t`. The bound comes in two halves, and that a session of a protocol is an attempt of the second half
is argued in `proofs/lower-bounds/plain-nonce.md` (Corollary 1 and the proof of Theorem 3). The budget is that of a loss `φ x = F x`. For a root, apply `φ` to
the same sum, which gives weaker figures.
A sum of discrete Gaussian shares is neither Gaussian nor radial. A nonce near the class adds its distance to the bound,
which is not stated here. -/
noncomputable section
namespace LowerBounds.Nonce.Round
open Common LowerBounds.Reductions
open scoped ENNReal

/-- The squared distance from the offset `o`. -/
def sqDist (o z : Vec 5 ℤ) : ℤ := ∑ i, (z i - o i) ^ 2
/-- The test set: the ball round `o` whose radius is `r` per coefficient, in the root mean square. -/
def Inside (r : ℕ) (o z : Vec 5 ℤ) : Prop := sqDist o z ≤ 1280 * r ^ 2
/-- The chance that a stock nonce lies within `β = 196` of the test set. -/
def stockMass (r : ℕ) (o : Vec 5 ℤ) : ℝ≥0∞ :=
  chance (boxInt 5 (-524287) 1048575) fun y => ∃ z, Inside r o z ∧ size (y - z) ≤ 196
/-- A response within `β` of the nonce that passes the verifier's bound. -/
def Fits (y z : Vec 5 ℤ) : Prop := size (z - y) ≤ 196 ∧ size z < 524288 - 196
/-- The chance that the nonce allows such a response outside the test set. -/
def missMass (r : ℕ) (o : Vec 5 ℤ) (μ : PMF (Vec 5 ℤ)) : ℝ≥0∞ := chance μ fun y => ∃ z, Fits y z ∧ ¬ Inside r o z

/-- Independent discrete Gaussian coefficients of one width `s` round the offset. -/
def gaussian (s : ℝ) (o : Vec 5 ℤ) : PMF (Vec 5 ℤ) := each _ fun i => gauss s (o i)
/-- The mass does not grow with the distance from the offset. Gaussians and uniform points of a ball are of this kind. -/
def Radial (o : Vec 5 ℤ) (μ : PMF (Vec 5 ℤ)) : Prop := ∀ y y', sqDist o y ≤ sqDist o y' → μ y' ≤ μ y

/-- **The stock signer stays away from both balls,** for each offset. -/
def StockMass : Prop := ∀ o, stockMass 245000 o ≤ 1 / 2 ^ 151 ∧ stockMass 245815 o ≤ 1 / 2 ^ 148
/-- **A Gaussian nonce of any width** lies in the box and outside the first ball with chance at most `2^(-87)`. -/
def GaussianMass : Prop := ∀ s o, 0 < s → missMass 245000 o (gaussian s o) ≤ 1 / 2 ^ 87
/-- **A radial nonce** lies in the box and outside the second ball with chance at most `2^(-84)`. -/
def RadialMass : Prop := ∀ o μ, Radial o μ → missMass 245815 o μ ≤ 1 / 2 ^ 84

/-- **A plain reduction seldom shows a response in either ball,** round an offset that the view and the coin fix when the
message is drawn. With a loss factor `F` for `φ`, this is the domination below at the budget `B = F Q N (b + 1) L`. -/
def BallShown : Prop :=
  ∀ H expandA L (Msg Rep Coins : Type) (P : Protocol Key Msg Rep) (ν : PMF Coins) (n : ℕ) φ δ
    (R : Reduction Key Sig Msg Rep) (C : Lister (stock H expandA L) Msg Rep Coins) forge
    (o : Key → Transcript Msg Rep → Coins → Vec 5 ℤ) (r Q N b : ℕ) (κ ε : ℝ≥0∞),
    Plain H expandA L P ν n φ δ R C.watcher forge → R.Makes Q N → C.follow.Reads b →
    (∀ k v g σ, C.kind k v g σ → Inside r (o k v g) (centred σ.z)) →
    (∀ k v m, chance ν (fun g => C.message k v g = m) ≤ κ) → (∀ o, stockMass r o ≤ ε) →
    C.watcher.finds P ν n ≤ φ ((stock H expandA L).strong (stock H expandA L).valid (C.watcher.forger ν R) +
      Q * (N * (b + 1)) * (κ + L * ε)) + δ (C.watcher.forcing forge)

/-- One attempt. The view fixes the offset and the distribution of the nonce. Any rule, secret or public, then shows a
response or nothing. -/
structure Attempt (View : Type) where
  view : PMF View
  offset : View → Vec 5 ℤ
  nonce : View → PMF (Vec 5 ℤ)
  outcome : View → Vec 5 ℤ → PMF (Option (Vec 5 ℤ))
  fits : ∀ v y z, some z ∈ (outcome v y).support → Fits y z
variable {View : Type} (A : Attempt View)
/-- The chance that the attempt shows a response of the kind `E`. -/
def Attempt.shows (E : View → Vec 5 ℤ → Prop) : ℝ≥0∞ :=
  chance (A.view.bind fun v => ((A.nonce v).bind (A.outcome v)).map (v, ·)) fun x => ∃ z, x.2 = some z ∧ E x.1 z
/-- What a plain reduction with the budget `B` and the small terms `ε` gives for the ball of radius `r`. -/
def Attempt.Dominated (r : ℕ) (B ε : ℝ≥0∞) : Prop :=
  ∀ κ, (∀ o, stockMass r o ≤ κ) → A.shows (fun v => Inside r (A.offset v)) ≤ B * κ + ε

/-- **Round nonces.** At a budget of `2^64` an attempt passes with chance at most `2^(-86) + ε` if the nonce is Gaussian, of a
width that may depend on the view, and at most `2^(-83) + ε` if it is radial. -/
def RoundNonce : Prop :=
  ∀ (View : Type) (A : Attempt View) (B ε : ℝ≥0∞), B ≤ 2 ^ 64 →
    ((∀ v, ∃ s, 0 < s ∧ A.nonce v = gaussian s (A.offset v)) → A.Dominated 245000 B ε →
      A.shows (fun _ _ => True) ≤ 1 / 2 ^ 86 + ε) ∧
    ((∀ v, Radial (A.offset v) (A.nonce v)) → A.Dominated 245815 B ε → A.shows (fun _ _ => True) ≤ 1 / 2 ^ 83 + ε)

end LowerBounds.Nonce.Round

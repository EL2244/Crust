import Common.Dist
import LowerBounds.Reductions.Statement.Stock
/-! # Two independent pieces cannot both fill the box

Let the nonce be a sum of two independent pieces and a rest, modulo `q`. Two coalitions may be corrupt, one at a time. Each
knows the rest and one piece, and not the other piece. If a piece puts much mass on a small box, the coalition that lacks it
can test this, and a stock signer's response seldom passes that test. If neither does, the sum seldom lies in the
verifier's box.

The claims take from a plain reduction only what `LowerBounds.Reductions.Domination` gives for these two tests. They leave out a
jointly secret term, a rest that depends on the pieces, offsets that are fixed after the message, and pieces whose masses
nobody can estimate. Efficiency is no part of the model. With additive pieces one of the two coalitions holds half of the signers or more, so such
designs with an honest majority among the signers lie outside.

The adversary sees all of `t`. The bound comes in two halves, and that a session of a protocol is an attempt of the second half
is argued in `proofs/lower-bounds/plain-nonce.md` (Corollary 1 and the proof of Theorem 4). The budget is that of a loss `φ x = F x`. For a root, apply `φ` to
the same sum, which gives weaker figures. -/
noncomputable section
namespace LowerBounds.Nonce.Pieces
open Common LowerBounds.Reductions Finset
open scoped ENNReal NNReal

/-- Each coefficient of `x` lies among the `s` residues `0, …, s - 1`. -/
def Within {N n : ℕ} (s : ℕ) (x : Fin n → ZMod N) : Prop := ∀ i, (x i).val < s

open Classical in
/-- **Two spread parts seldom add into a box.** Let two measures on `(ℤ/N)^n` have mass at most 1 and give each point at most
`h`. If `15 w ≤ N`, the mass of the pairs whose sum lies in a box of side `W = 2 w` is at most `0.65^(n/4) (W^n h)^(1/2)`. -/
def TwoParts : Prop :=
  ∀ (N n w : ℕ) [NeZero N] (f g : (Fin n → ZMod N) → ℝ) (h : ℝ) (o : Fin n → ZMod N), 15 * w ≤ N →
    (∀ x, 0 ≤ f x ∧ f x ≤ h) → (∀ x, 0 ≤ g x ∧ g x ≤ h) → ∑ x, f x ≤ 1 → ∑ x, g x ≤ 1 →
    (∑ x, ∑ y, if Within (2 * w) (x + y - o) then f x * g y else 0) ^ 4 ≤ (13 / 20) ^ n * ((2 * w) ^ n * h) ^ 2

/-- One attempt. The data are known to both coalitions and fix the rest. Given the data, the two pieces are independent. Any
rule, secret or public, then shows a response or nothing. A response passes the verifier's bound and lies within `β = 196`
of the nonce, as it does for a key with coefficients in `[-4, 4]`. -/
structure Attempt (Data : Type) where
  data : PMF Data
  first : Data → PMF (Vec 5 Fq)
  second : Data → PMF (Vec 5 Fq)
  rest : Data → Vec 5 Fq
  outcome : Data → Vec 5 Fq → Vec 5 Fq → PMF (Option (Vec 5 ℤ))
  fits : ∀ d y y' z, some z ∈ (outcome d y y').support →
    size z < 524288 - 196 ∧ size (centred (modq z - (y + y' + rest d))) ≤ 196
variable {Data : Type} (A : Attempt Data)

/-- The mean of `g` over the data and the two pieces. -/
def Attempt.avg (g : Data → Vec 5 Fq → Vec 5 Fq → ℝ≥0∞) : ℝ≥0∞ :=
  mean A.data fun d => mean (A.first d) fun y => mean (A.second d) fun y' => g d y y'
/-- The chance of a pass. -/
def Attempt.rate : ℝ≥0∞ := A.avg fun d y y' => chance (A.outcome d y y') fun o => ∃ z, o = some z

/-- A vector that a coalition draws for itself, uniform on `[0, u)` in each coefficient. -/
def blur (u : ℕ) [NeZero u] : PMF (Vec 5 Fq) := (unif (Fin (5 * 256) → Fin u)).map fun v i => (v i).val
/-- The mass of the box of side `s` whose upper corner is `x`. -/
def mass (μ : PMF (Vec 5 Fq)) (s : ℕ) (x : Vec 5 Fq) : ℝ≥0∞ := chance μ fun y => Within s (x - y)
/-- The test `big` estimates the mass of a box of side `u + 2 β` within a factor of 2 either way, round `m / 2`. -/
def Estimates (μ : Data → PMF (Vec 5 Fq)) (big : Data → Vec 5 Fq → Prop) (u : ℕ) (m : ℝ≥0∞) : Prop :=
  ∀ d x, (m ≤ mass (μ d) (u + 392) (x + fun _ => 196) → big d x) ∧ (big d x → m ≤ 4 * mass (μ d) (u + 392) (x + fun _ => 196))
/-- The chance that a stock nonce lies within `β` of a set of responses. -/
def stockMass (E : Vec 5 ℤ → Prop) : ℝ≥0∞ :=
  chance (boxInt 5 (-524287) 1048575) fun y => ∃ z, E z ∧ size (y - z) ≤ 196
/-- What a plain reduction with the budget `B` and the small terms `ε` gives for the coalition that knows the piece `known y y'`.
It subtracts this piece and the rest from the response, adds its own vector, and runs the test. -/
def Attempt.Dominated (known : Vec 5 Fq → Vec 5 Fq → Vec 5 Fq) (big : Data → Vec 5 Fq → Prop) (u : ℕ) [NeZero u]
    (B ε : ℝ≥0∞) : Prop :=
  ∀ κ, (∀ d t, stockMass (fun z => big d (modq z + t)) ≤ κ) →
    (A.avg fun d y y' => mean (blur u) fun v => chance (A.outcome d y y') fun o =>
      ∃ z, o = some z ∧ big d (modq z + (v - known y y' - A.rest d))) ≤ B * κ + ε
/-- **A plain reduction seldom shows a response that passes such a test,** if the view and the coin fix the test and the shift
when the message is drawn. With a loss factor `F` for `φ`, this is the domination above at the budget `B = F Q N (b + 1) L`. -/
def TestShown : Prop :=
  ∀ H expandA L (Msg Rep Coins : Type) (P : Protocol Key Msg Rep) (ν : PMF Coins) (n : ℕ) φ δ
    (R : Reduction Key Sig Msg Rep) (C : Lister (stock H expandA L) Msg Rep Coins) forge
    (big : Key → Transcript Msg Rep → Coins → Vec 5 Fq → Prop) (t : Key → Transcript Msg Rep → Coins → Vec 5 Fq)
    (Q N b : ℕ) (κ ε : ℝ≥0∞), Plain H expandA L P ν n φ δ R C.watcher forge → R.Makes Q N → C.follow.Reads b →
    (∀ k v g σ, C.kind k v g σ → big k v g (modq (centred σ.z) + t k v g)) →
    (∀ k v m, chance ν (fun g => C.message k v g = m) ≤ κ) →
    (∀ k v g, stockMass (fun z => big k v g (modq z + t k v g)) ≤ ε) →
    C.watcher.finds P ν n ≤ φ ((stock H expandA L).strong (stock H expandA L).valid (C.watcher.forger ν R) +
      Q * (N * (b + 1)) * (κ + L * ε)) + δ (C.watcher.forcing forge)
/-- Both coalitions can estimate masses, and the reduction covers both. -/
def Attempt.Covered (u : ℕ) [NeZero u] (m B ε : ℝ≥0∞) : Prop :=
  ∃ big big', Estimates A.first big u m ∧ Estimates A.second big' u m ∧
    A.Dominated (fun _ y' => y') big u B ε ∧ A.Dominated (fun y _ => y) big' u B ε

/-- **Two pieces.** For each width `u ≤ 34,000` and each level `m > 0`, with `W = 2 γ₁ + 2 u` and `n = 1280`, an attempt passes with
chance at most `2 ε + (8 B / m) ((u + 4 β) / 2 γ₁)^n + 0.65^(n/4) (W^n m / u^n)^(1/2)`. The last term is `r`. -/
def TwoPieces : Prop :=
  ∀ (Data : Type) (A : Attempt Data) (u : ℕ) [NeZero u] (m r : ℝ≥0) (B ε : ℝ≥0∞), u ≤ 34000 → 0 < m → A.Covered u m B ε →
    (13 / 20) ^ 1280 * ((1048576 + 2 * u) ^ 1280 * (m / u ^ 1280)) ^ 2 ≤ r ^ 4 →
    A.rate ≤ 2 * ε + 8 * B / m * ((u + 784) / 1048576) ^ 1280 + r

/-- **The rows.** At `u = 20,000` and in each row `(b, k, e)`, a budget of `2^b` and the level `2^(-k)` give a pass with chance at
most `2 ε + 2^(-e)`. -/
def Rows : Prop :=
  ∀ (Data : Type) (A : Attempt Data) (B ε : ℝ≥0∞),
    ∀ r ∈ ([(32, 7131, 73), (64, 7110, 62), (128, 7067, 41), (192, 7024, 19)] : List (ℕ × ℕ × ℕ)),
    B ≤ 2 ^ r.1 → A.Covered 20000 (1 / 2 ^ r.2.1) B ε → A.rate ≤ 2 * ε + 1 / 2 ^ r.2.2

end LowerBounds.Nonce.Pieces

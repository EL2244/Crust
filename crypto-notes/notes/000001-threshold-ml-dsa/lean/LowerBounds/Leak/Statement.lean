import Common.Hardness
/-! # A key that shows every response

FROST's response `z = y + c s mod p` hides the key because it wraps around the group order. An ML-DSA response is
short, so `x = y + c s` holds over the integers, and a response that is shown with no rejection test is a noisy linear
equation in the key. This file states how fast such equations give the key away, with no heuristic and no hardness
assumption.

**The model.** In each attempt a signer fixes a nonce `y`, then a challenge `c` is drawn, and the attacker sees `c` and
`x = y + c s`. The signer may keep any state. So its nonces may read the key, earlier nonces and earlier challenges, and
may have any distribution. The challenge is drawn afresh, as a random oracle answers at a new point `(μ, w₁)`, and its
distribution need only be *fair*: turning the sign of one coefficient keeps it.

**Who sees such equations.** A response `z` is `y + c s₁`. If the commitment `w = A y + y'` is open and `t` is known, then
`w - (A z - c t)` is `y' + c s₂`. How the key is shared plays no part, since the sum of the parties' responses is short and
is read over the integers. For a commitment that opens in full, `Open` takes the step from the messages to this model.
Dropped bits of `w`, partial responses and the hash that makes `c` fresh stay outside. `Statement/Affine` gives the form
of a response.

**The attack** takes the mean of `c* x / τ` and rounds it, where `c*(X) = c(1/X)`. The signs of `c` are fair and come after
`y`, so `c* y` has mean 0 and `c* c` has mean `τ`. The mean square of the nonce sets the error. A bound `B` on its size enters
as a small term, and the claims speak of runs that stay within `B`: the chance of passing `B` is to be added. -/
noncomputable section
namespace LowerBounds.Leak
open Classical Finset Common
open scoped ENNReal NNReal

/-! ## Challenges -/

/-- A ring element of `ℤ[X]/(X^256 + 1)`, by its coefficients. -/
abbrev Poly := Fin 256 → ℤ
/-- The conjugate `c*(X) = c(1/X)`. Since `X^256 = -1`, `X^(-k) = -X^(256 - k)`. -/
def conj (c : Poly) : Poly := fun k => if k = 0 then c 0 else -c (-k)
/-- The challenges of weight `τ`: `τ` coefficients are `±1`, and the others 0. `Ball 49` is `Common.Ball`. -/
def Ball (τ : ℕ) : Finset Poly := (Fintype.piFinset fun _ => {-1, 0, 1}).filter fun c => #{i | c i ≠ 0} = τ
/-- The challenge `c` with the sign of coefficient `e` turned. -/
def flip (e : Fin 256) (c : Poly) : Poly := Function.update c e (-c e)
/-- A fair distribution of challenges: turning the sign of one coefficient keeps it. So the signs are fair coins, given
the places of the nonzero coefficients. The uniform distribution on `Ball τ` is fair. -/
def Fair (ν : PMF Poly) : Prop := ∀ e c, ν (flip e c) = ν c

/-! ## A signer that keeps any state -/

/-- From its state the signer draws the data `a : α` of one attempt. Then a value `c : C` is drawn from outside (here the
challenge), and the next state may depend on it and on all that came before. -/
structure Signer (St α C : Type) where
  draw : St → PMF (α × St)
  learn : St → C → St

variable {St α C : Type} {ℓ : ℕ}

/-- `n` attempts from the state `st`, with outside values drawn from `ν`. -/
def Signer.run (P : Signer St α C) (ν : PMF C) : ℕ → St → PMF (List (α × C))
  | 0, _ => pure []
  | n + 1, st => do
    let (a, st') ← P.draw st
    let c ← ν
    let L ← P.run ν n (P.learn st' c)
    pure ((a, c) :: L)

/-- From each state, each coefficient of the vector `y a` has mean square at most `v`. -/
def Signer.MeanSq (P : Signer St α C) (y : α → Vec ℓ ℤ) (v : ℝ≥0) : Prop :=
  ∀ st i, mean (P.draw st) (fun p => ENNReal.ofReal ((y p.1 i : ℝ) ^ 2)) ≤ v

/-- In each attempt the challenge has weight `τ` and the coefficients of `y a` are at most `B`. -/
def Regular (τ B : ℕ) (y : α → Vec ℓ ℤ) (L : List (α × Poly)) : Prop := ∀ p ∈ L, p.2 ∈ Ball τ ∧ size (y p.1) ≤ B

/-! ## The mean, rounded -/

/-- The estimate from pairs `(c, x)`: the mean of `c* x / τ`, rounded in each coefficient. -/
def average (τ : ℕ) (V : List (Poly × Vec ℓ ℤ)) : Vec ℓ ℤ :=
  fun i => round (((V.map fun p => scale (conj p.1) p.2 i).sum : ℤ) / (τ * V.length : ℝ))

/-- What the attacker sees: each challenge `c`, and `y + c s` over the integers. -/
def shown (y : α → Vec ℓ ℤ) (s : Vec ℓ ℤ) (L : List (α × Poly)) : List (Poly × Vec ℓ ℤ) :=
  L.map fun p => (p.2, y p.1 + scale p.2 s)

/-- The chance of failure after `Q` attempts, for `256 ℓ` coefficients, nonces of mean square `v` and size `B`, and a key
of size `S`. The term `8 v` leads, so about `8 v ln(1024 ℓ) / τ` attempts bring it to 1/2. -/
def bound (ℓ τ Q : ℕ) (v : ℝ) (S B : ℕ) : ℝ :=
  2 * (ℓ * 256) * Real.exp (-(τ * Q) / (8 * v + 16 * τ * S ^ 2 + 2 * τ * (B + τ * S)))

/-- **The averaging bound.** With fair challenges, a key of size at most `S` and nonces of mean square at most `v`, the
rounded mean is the key, but for the chance `bound` and the chance that the run is not regular. -/
def Averaging : Prop :=
  ∀ (ℓ τ Q S B : ℕ) (v : ℝ≥0) (St α : Type) (P : Signer St α Poly) (st : St) (ν : PMF Poly) (y : α → Vec ℓ ℤ)
    (s : Vec ℓ ℤ), 0 < τ → 0 < Q → 0 < v → Fair ν → size s ≤ S → P.MeanSq y v →
    (P.run ν Q st).toOuterMeasure {L | average τ (shown y s L) ≠ s ∧ Regular τ B y L}
      ≤ ENNReal.ofReal (bound ℓ τ Q v S B)

/-! ## Insiders -/

/-- The nonce is the sum of `T` pieces. All parties but `h` see `c` and `∑ y_i + c s`, and subtract their own pieces. -/
def shownToInsiders {T : ℕ} (h : Fin T) (y : α → Fin T → Vec ℓ ℤ) (s : Vec ℓ ℤ) (L : List (α × Poly)) :
    List (Poly × Vec ℓ ℤ) :=
  L.map fun p => (p.2, (∑ i, y p.1 i + scale p.2 s) - ∑ i ∈ univ.erase h, y p.1 i)

/-- **Insiders gain a factor `T`.** If the mean squares `w i` of the `T` pieces sum to at most `v`, then some `T - 1`
parties recover the key as if the nonce had mean square `v / T`. -/
def Insiders : Prop :=
  ∀ (ℓ τ Q S B T : ℕ) (v : ℝ≥0) (w : Fin T → ℝ≥0) (St α : Type) (P : Signer St α Poly) (st : St) (ν : PMF Poly)
    (y : α → Fin T → Vec ℓ ℤ) (s : Vec ℓ ℤ), 0 < τ → 0 < Q → 0 < T → 0 < v → Fair ν → size s ≤ S →
    (∀ i, P.MeanSq (y · i) (w i)) → ∑ i, w i ≤ v →
    ∃ h, (P.run ν Q st).toOuterMeasure {L | average τ (shownToInsiders h y s L) ≠ s ∧ Regular τ B (y · h) L}
      ≤ ENNReal.ofReal (bound ℓ τ Q (v / T) S B)

/-! ## Nonces of any size

A signer could blind the plain mean with a few huge nonces. Such attempts give no signature, and a clipped mean
ignores them. -/

/-- The value `x` cut to `[-K, K]`. -/
def clip (K x : ℝ) : ℝ := max (-K) (min K x)
/-- Each nonzero term `c_e X^e` of a challenge gives one look `(c_e X^e)* x` at the key. The score of a guess `u` for
coefficient `i` sums the clipped gaps between the looks and the guess. It falls as `u` grows. -/
def score (K : ℝ) (V : List (Poly × Vec ℓ ℤ)) (i : Fin (ℓ * 256)) (u : ℝ) : ℝ :=
  (V.map fun p => ∑ e with p.1 e ≠ 0, clip K ((scale (conj (Pi.single e (p.1 e))) p.2 i : ℤ) - u)).sum
/-- The integer in `[-S, S]` at which the score changes sign. -/
def clipped (K : ℝ) (S : ℕ) (V : List (Poly × Vec ℓ ℤ)) : Vec ℓ ℤ :=
  fun i => -S + #{a ∈ (Ico (-S) S : Finset ℤ) | 0 < score K V i ((a : ℤ) + 1 / 2)}

/-- **The bound for any nonces.** Nothing is asked of the nonces. If a fraction `g` of them have size at most `B`, the
clipped estimate is the key, but for the chance on the right. An attempt that the verifier can accept has
`B = γ₁ - β + τ S`. -/
def AnyNonce : Prop :=
  ∀ (ℓ τ Q S B : ℕ) (g : ℝ) (St α : Type) (P : Signer St α Poly) (st : St) (ν : PMF Poly) (y : α → Vec ℓ ℤ)
    (s : Vec ℓ ℤ), 0 < g → Fair ν → size s ≤ S →
    (P.run ν Q st).toOuterMeasure {L | clipped (B + τ * S + 1) S (shown y s L) ≠ s ∧ (∀ p ∈ L, p.2 ∈ Ball τ) ∧
        g * Q ≤ L.countP fun p => size (y p.1) ≤ B}
      ≤ ENNReal.ofReal (2 * (ℓ * 256) * Real.exp (-(τ * Q * g ^ 2) / (8 * (B + 2 * τ * S + 1) ^ 2)))

/-! ## From `s₂` to the whole key -/

/-- The solution `s₁` of `A s₁ = t - s₂` modulo `q`, which linear algebra finds. -/
def solve (A : Mat) (t : Vec 6 Fq) (s2 : Vec 6 ℤ) : Vec 5 ℤ := centred (Function.invFun A.app (t - modq s2))
/-- If `A` has full column rank, then `t` and `s₂` give `s₁`. -/
def WholeKey : Prop :=
  ∀ (A : Mat) (s : Pair), Function.Injective A.app → size s.1 ≤ (q - 1) / 2 → solve A (image A s) s.2 = s.1

/-! ## At the sizes of ML-DSA-65 -/

/-- An observer of `y' + c s₂` (an open `w`, and `t` with its low bits), with nonces of root mean square 24,500, holds `s₂` after `2^30` attempts. -/
def Observer65 : Prop :=
  ∀ (Q : ℕ) (St α : Type) (P : Signer St α Poly) (st : St) (ν : PMF Poly) (y : α → Vec 6 ℤ) (s : Vec 6 ℤ),
    2 ^ 30 ≤ Q → Fair ν → size s ≤ 4 → P.MeanSq y (24500 ^ 2) →
    (P.run ν Q st).toOuterMeasure {L | average 49 (shown y s L) ≠ s ∧ Regular 49 (2 ^ 18) y L} ≤ 1 / 16

/-- With `T ≤ 100` pieces of that nonce, some `T - 1` insiders hold `s₂` after `2^31 / T` attempts. -/
def Insiders65 : Prop :=
  ∀ (Q T : ℕ) (w : Fin T → ℝ≥0) (St α : Type) (P : Signer St α Poly) (st : St) (ν : PMF Poly)
    (y : α → Fin T → Vec 6 ℤ) (s : Vec 6 ℤ), T ≤ 100 → 2 ^ 31 ≤ T * Q → Fair ν → size s ≤ 4 →
    (∀ i, P.MeanSq (y · i) (w i)) → ∑ i, w i ≤ 24500 ^ 2 →
    ∃ h, (P.run ν Q st).toOuterMeasure
      {L | average 49 (shownToInsiders h y s L) ≠ s ∧ Regular 49 (2 ^ 18) (y · h) L} ≤ 1 / 256

/-- The signer with the stock nonce, uniform on `[-γ₁ + 1, γ₁]` and fresh in each attempt. -/
def stockNonce : Signer Unit (Vec 5 ℤ) Poly :=
  ⟨fun _ => (fun y => (y, ())) <$> boxInt 5 (-524287) 1048575, fun _ _ => ()⟩
/-- The stock signer with its rejection test removed shows `z = y + c s₁`. After `2^37` attempts the rounded mean is
`s₁` with chance at least 2/3. -/
def Stock65 : Prop :=
  ∀ (Q : ℕ) (ν : PMF Poly) (s : Vec 5 ℤ), 2 ^ 37 ≤ Q → Fair ν → (∀ c ∈ ν.support, c ∈ Ball 49) → size s ≤ 4 →
    (stockNonce.run ν Q ()).toOuterMeasure {L | average 49 (shown id s L) ≠ s} ≤ 1 / 3

/-- Whatever the nonces: if a fraction `g` of them have size at most `γ₁ = 2^19`, as each nonce has that can give a valid
signature, then `2^39 / g²` shown responses `z` give `s₁`. -/
def AnyNonce65 : Prop :=
  ∀ (Q : ℕ) (g : ℝ) (St α : Type) (P : Signer St α Poly) (st : St) (ν : PMF Poly) (y : α → Vec 5 ℤ) (s : Vec 5 ℤ),
    0 < g → 2 ^ 39 ≤ Q * g ^ 2 → Fair ν → size s ≤ 4 →
    (P.run ν Q st).toOuterMeasure {L | clipped (2 ^ 19 + 197) 4 (shown y s L) ≠ s ∧ (∀ p ∈ L, p.2 ∈ Ball 49) ∧
        g * Q ≤ L.countP fun p => size (y p.1) ≤ 2 ^ 19} ≤ 1 / 64

end LowerBounds.Leak

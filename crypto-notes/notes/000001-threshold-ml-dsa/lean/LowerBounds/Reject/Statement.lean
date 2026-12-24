import Common.Dist
/-! # Local nonces and the rejection test: the model and the claims

`T` parties sign under one key. Each holds a key part, draws a nonce piece of its own and, once the challenge is known,
has a response: its piece plus the challenge times its key part. A test then passes or rejects the attempt. It may be
anything that reads the parties' states: a coin that each party flips alone, a secret joint computation, or something
between. A pass shows each party's response to the others, and the signature's response is the sum.

The usual security proof simulates an honest party's response on a pass without reading its key part or the public key. We call such a
proof *key-free*. The first three groups of claims bound the pass rate of tests that have such a proof: they bind proofs,
and give no attack. The last group speaks of attacks.

**The class.** The parties' states are independent. Each response is seen alone, as it is when all parties but one are
corrupt. Ways out: a nonce term that no `T - 1` parties know, sums of several honest responses under masks, key parts
that are not independent (Shamir shares), and proofs that are not key-free.

* `LocalIsBest`: if the simulation is exact, no test whose passes meet a public check beats the tests that parties run alone, followed by that check.
* `Box..` and `FipsIsBest`: nonce pieces uniform on boxes, as in FIPS 204, with exact simulation and the test on `z`
  alone. The best pass rate has an exact formula, and one party's best test is FIPS 204's own, up to one end point. The size `η` of the key
  parts is a parameter (4 for parts as long as a stock key), and shorter parts lower the constants.
* `FreeInputs`: with an error, and corrupt parties that feed the test any possible state, bounds for one party multiply.
  `Quantile` supplies such a bound for the `L¹` distance, and `Chain` is the step on bare numbers, through which
  `LowerBounds.Reject.Gauss` treats Gaussian pieces. `LowerBounds.Reject.Check` joins an error with the verifier's check.
* `MeanShift`: the attack side. `RefusalsDoNotName`: accept flags do not identify cheaters.

The challenge is fixed, except in `FreeInputs`; a random challenge follows by averaging. -/
noncomputable section
namespace LowerBounds.Reject
open Classical Common Function Finset
open scoped ENNReal

/-! ## One party -/

/-- One party under a fixed challenge: the distribution of its key part, the distribution of its nonce piece (with any
coins) given the key part, and the response that a pass shows. -/
structure Party (U R Z : Type) where
  key : PMF U
  nonce : U → PMF R
  resp : U → R → Z

variable {U R Z : Type} {T : ℕ}

namespace Party
variable (A : Party U R Z)

/-- The party's state: a key part and a nonce piece. -/
def state : PMF (U × R) := A.key.bind fun u => (A.nonce u).map (Prod.mk u)

/-- Let a state `x` be kept with chance `ψ x`. Given the key part `u`, this is the chance that the state is kept and
shows the response `z`. At `ψ = 1` it is the distribution of the response under the key part `u`. -/
def shown (ψ : U × R → ℝ≥0∞) (u : U) (z : Z) : ℝ≥0∞ :=
  ∑' r, if A.resp u r = z then A.nonce u r * ψ (u, r) else 0

/-- The lower envelope: the least chance of the response `z` under any key part that the party may hold. -/
def envelope (z : Z) : ℝ≥0∞ := ⨅ u : A.key.support, A.shown 1 u z

/-- The party's best test of its own: keep the state with chance envelope over the chance of the response it shows. -/
def bestBit (x : U × R) : ℝ≥0∞ := min 1 (A.envelope (A.resp x.1 x.2) / A.shown 1 x.1 (A.resp x.1 x.2))

end Party

/-! ## Tests -/

/-- The chance that a test `acc` passes when the parties' states are drawn independently from `σ`. -/
def passUnder (σ : Fin T → PMF (U × R)) (acc : (Fin T → U × R) → ℝ≥0∞) : ℝ≥0∞ := mean (each T σ) acc

/-- The chance that a test passes when every party is honest. -/
def passRate (A : Fin T → Party U R Z) (acc : (Fin T → U × R) → ℝ≥0∞) : ℝ≥0∞ :=
  passUnder (fun j => (A j).state) acc

/-- Every party holds a state that an honest party could hold. -/
def Possible (A : Fin T → Party U R Z) (x : Fin T → U × R) : Prop := ∀ i, x i ∈ (A i).state.support

/-- The responses that the states `x` show. -/
def responses (A : Fin T → Party U R Z) (x : Fin T → U × R) : Fin T → Z := fun j => (A j).resp (x j).1 (x j).2

/-- Exact key-free simulation. Fix possible states of the other parties. Then the chance that the test passes with party
`j`'s response at `z` is the same for every possible key part of `j`. A simulator that is given the other parties'
states and errs with chance 0 in honest play has this property, since each possible state occurs in honest play. -/
def KeyFree (A : Fin T → Party U R Z) (acc : (Fin T → U × R) → ℝ≥0∞) : Prop :=
  ∀ j x, Possible A x → ∃ G : Z → ℝ≥0∞, ∀ u ∈ (A j).key.support, (A j).shown (fun y => acc (update x j y)) u = G

/-- A pass shows responses in `V`, for instance responses whose sum the verifier accepts. -/
def Lands (A : Fin T → Party U R Z) (acc : (Fin T → U × R) → ℝ≥0∞) (V : Set (Fin T → Z)) : Prop :=
  ∀ x, Possible A x → acc x ≠ 0 → responses A x ∈ V

/-- The bound: the mass of the product of the lower envelopes on `V`. -/
def ceiling (A : Fin T → Party U R Z) (V : Set (Fin T → Z)) : ℝ≥0∞ :=
  ∑' z : Fin T → Z, if z ∈ V then ∏ j, (A j).envelope (z j) else 0

/-- Each party runs its best test alone; then anyone checks that the responses lie in `V`. -/
def localTest (A : Fin T → Party U R Z) (V : Set (Fin T → Z)) (x : Fin T → U × R) : ℝ≥0∞ :=
  if responses A x ∈ V then ∏ j, (A j).bestBit (x j) else 0

/-- **Local tests are best under exact key-free simulation.** A test whose passes land in `V` and whose simulation
is exact and key-free passes at most as often as `ceiling A V`, and the local test with a public check reaches it. -/
def LocalIsBest : Prop :=
  ∀ (U R Z : Type) (T : ℕ) (A : Fin T → Party U R Z) (V : Set (Fin T → Z)),
    (∀ acc, (∀ x, acc x ≤ 1) → KeyFree A acc → Lands A acc V → passRate A acc ≤ ceiling A V) ∧
    (∀ x, localTest A V x ≤ 1) ∧ KeyFree A (localTest A V) ∧ Lands A (localTest A V) V ∧
    passRate A (localTest A V) = ceiling A V

/-- With no check on the responses, the bound is the product of the envelopes' masses. -/
def CeilingProduct : Prop :=
  ∀ (U R Z : Type) (T : ℕ) (A : Fin T → Party U R Z), ceiling A Set.univ = ∏ j, ∑' z, (A j).envelope z

/-! ## Boxes, as in FIPS 204 -/

/-- A challenge: 49 coefficients are 1 or -1, the rest 0. -/
def IsChallenge (c : Fin 256 → ℤ) : Prop := (∀ k, c k = 0 ∨ c k = 1 ∨ c k = -1) ∧ #{k | c k ≠ 0} = 49

/-- Key parts of size `η`: coefficients lie in `[-η, η]`, and under each challenge some possible key part shifts a given
coefficient by `49 η` and some by `-49 η`. The uniform `s₁` has size 4, as has a random table of `2^256` such keys, but for a chance of `2^-256`. -/
def HasSize (κ : PMF (Vec 5 ℤ)) (η : ℕ) : Prop := (∀ s ∈ κ.support, ∀ i, |s i| ≤ η) ∧
  ∀ c, IsChallenge c → ∀ i, (∃ s ∈ κ.support, scale c s i = 49 * η) ∧ ∃ s ∈ κ.support, scale c s i = -(49 * η)

/-- A party with key parts drawn from `κ` and a nonce piece with coefficients uniform on `[-a + 1, a]`, as FIPS 204's
nonce is at `a = γ₁ = 2^19`. Its response is `y + c s`. -/
def boxParty (c : Fin 256 → ℤ) (κ : PMF (Vec 5 ℤ)) (a : ℕ) : Party (Vec 5 ℤ) (Vec 5 ℤ) (Vec 5 ℤ) where
  key := κ
  nonce _ := boxInt 5 (-(a : ℤ) + 1) (2 * a - 1)
  resp s y := y + scale c s

/-- The summed response passes the verifier's bound `‖z‖∞ < γ₁ - β = 524092`. -/
def Verifies : Set (Fin T → Vec 5 ℤ) := {z | size (∑ j, z j) < 524288 - 196}

/-- One coefficient of the exact formula: the chance that `T` independent values, value `j` uniform on
`[-a_j + 1, a_j]`, each lie `49 η_j` inside their intervals, and that their sum passes the verifier's bound. -/
def boxFactor (a η : Fin T → ℕ) : ℝ≥0∞ :=
  ∑' w : Fin T → ℤ, if (∀ j, -(a j : ℤ) + 1 + 49 * η j ≤ w j ∧ w j ≤ a j - 49 * η j) ∧ |∑ j, w j| < 524092
    then ∏ j, ((2 * a j : ℕ) : ℝ≥0∞)⁻¹ else 0

/-- **The envelope of a box.** The shift `c s` moves a coefficient by at most `49 η`, and by exactly that for some key
part, so for `a ≥ 49 η` the envelope keeps the fraction `1 - 49 η / a` of each of the 1,280 coefficients. -/
def BoxEnvelope : Prop :=
  ∀ c κ η a, IsChallenge c → HasSize κ η → 1 ≤ a → 49 * η ≤ a →
    ∑' z, (boxParty c κ a).envelope z = (((a - 49 * η : ℕ) : ℝ≥0∞) / a) ^ 1280

/-- **The exact formula.** With the verifier's check, the bound is `boxFactor` to the power 1,280. -/
def BoxExact : Prop :=
  ∀ (T : ℕ) c (κ : Fin T → PMF (Vec 5 ℤ)) (η a : Fin T → ℕ), IsChallenge c →
    (∀ j, HasSize (κ j) (η j)) → (∀ j, 1 ≤ a j) →
    ceiling (fun j => boxParty c (κ j) (a j)) Verifies = boxFactor a η ^ 1280

/-- One party with a uniform `s₁` and FIPS 204's own nonce. -/
def fipsParty (c : Fin 256 → ℤ) : Fin 1 → Party (Vec 5 ℤ) (Vec 5 ℤ) (Vec 5 ℤ) :=
  fun _ => boxParty c (boxInt 5 (-4) 8) 524288

/-- FIPS 204's test on `z`: pass exactly if the response meets the verifier's bound. -/
def fipsTest (c : Fin 256 → ℤ) (x : Fin 1 → Vec 5 ℤ × Vec 5 ℤ) : ℝ≥0∞ :=
  if responses (fipsParty c) x ∈ Verifies then 1 else 0

/-- **FIPS 204's test on `z` is the best one for its nonce, up to one end point.** It is exactly key-free and passes with chance
`(1048183/1048576)^1280`, about 0.6189. No exactly key-free test passes with chance over `(1048184/1048576)^1280`, about 0.6196. -/
def FipsIsBest : Prop :=
  ∀ c, IsChallenge c → KeyFree (fipsParty c) (fipsTest c) ∧
    passRate (fipsParty c) (fipsTest c) = ((1048183 : ℝ≥0∞) / 1048576) ^ 1280 ∧
    ∀ acc, (∀ x, acc x ≤ 1) → KeyFree (fipsParty c) acc →
      passRate (fipsParty c) acc ≤ ((1048184 : ℝ≥0∞) / 1048576) ^ 1280

/-- **Widths that add up: `exp(-c T²)`.** If every sum of accepted pieces meets the verifier's bound
(`Σ (a_j - 49 η_j) ≤ 524091`), an exactly key-free test passes with chance at most
`exp(-1280 (Σ √(49 η_j))² / (524091 + Σ 49 η_j))`. With all `η_j = 4` the exponent is about `0.48 T²`. -/
def BoxSquare : Prop :=
  ∀ (T : ℕ) c (κ : Fin T → PMF (Vec 5 ℤ)) (η a : Fin T → ℕ)
    (acc : (Fin T → Vec 5 ℤ × Vec 5 ℤ) → ℝ≥0∞), IsChallenge c → (∀ j, HasSize (κ j) (η j)) →
    (∀ j, 1 ≤ a j ∧ 49 * η j ≤ a j) → ∑ j, (a j - 49 * η j) ≤ 524091 →
    (∀ x, acc x ≤ 1) → KeyFree (fun j => boxParty c (κ j) (a j)) acc →
    (passRate (fun j => boxParty c (κ j) (a j)) acc).toReal ≤
      Real.exp (-(1280 * (∑ j, √(49 * η j)) ^ 2 / (524091 + ∑ j, (49 * η j : ℝ))))

/-- **Any widths: `exp(-c T^1.5)`, up to a cap.** Let all key parts have size at least `η₀ ≤ 4`, and let `T ≤ 1000`. For any widths,
an exactly key-free test whose passes verify passes with chance at most `exp(-min (η₀ T √T / 16) 17.5)`. With `η₀ = 4`
this is `exp(-T^1.5 / 4)` up to `T = 16`. The constant is not tight: `BoxExact` gives about 3.5 times the exponent. -/
def BoxAnyWidths : Prop :=
  ∀ (T : ℕ) c (κ : Fin T → PMF (Vec 5 ℤ)) (η a : Fin T → ℕ) (η₀ : ℕ)
    (acc : (Fin T → Vec 5 ℤ × Vec 5 ℤ) → ℝ≥0∞), IsChallenge c → T ≤ 1000 →
    η₀ ≤ 4 → (∀ j, HasSize (κ j) (η j) ∧ η₀ ≤ η j) → (∀ j, 1 ≤ a j) → (∀ x, acc x ≤ 1) →
    KeyFree (fun j => boxParty c (κ j) (a j)) acc → Lands (fun j => boxParty c (κ j) (a j)) acc Verifies →
    (passRate (fun j => boxParty c (κ j) (a j)) acc).toReal ≤ Real.exp (-min (η₀ * T * √T / 16) (35 / 2))

/-! ## An error, and free inputs -/

/-- A measure of a simulation's error for one party. It rates a family `F u z` (the chance of a pass with response
`z`, given the key part `u`) against the best simulation that does not read `u`: the `L¹` or the Hellinger
distance to the best such simulation, weighted by the key's distribution, are examples. It must not grow under
mixing, which lets a proof forget what it averages over. -/
structure ErrorMeasure (U Z : Type) where
  err : (U → Z → ℝ≥0∞) → ℝ≥0∞
  mix : ∀ (O : Type) (w : PMF O) (F : O → U → Z → ℝ≥0∞),
    err (fun u z => ∑' o, w o * F o u z) ≤ ∑' o, w o * err (F o)

/-- A bound for one party alone: if a test keeps each possible state with chance at most `M`, it keeps at most
`ρ M` of the mass, plus `λ` times the error of its simulation. `Quantile` gives such bounds. -/
def OneParty (A : Party U R Z) (E : ErrorMeasure U Z) (ρ lam : ℝ≥0∞) : Prop :=
  ∀ (ψ : U × R → ℝ≥0∞) (M : ℝ≥0∞), (∀ x ∈ A.state.support, ψ x ≤ M) →
    mean A.state ψ ≤ ρ * M + lam * E.err (A.shown ψ)

/-- A game: public data with the challenge, the parties under each value of them, and the test. -/
structure Game (D U R Z : Type) (T : ℕ) where
  chal : PMF D
  party : D → Fin T → Party U R Z
  acc : D → (Fin T → U × R) → ℝ≥0∞
  acc_le : ∀ d x, acc d x ≤ 1

namespace Game
variable {D : Type} (g : Game D U R Z T)

/-- The chance of a pass when the parties feed states drawn from `σ d` under the public data `d`. -/
def passWith (σ : D → Fin T → PMF (U × R)) : ℝ≥0∞ := mean g.chal fun d => passUnder (σ d) (g.acc d)

/-- The chance of a pass when every party is honest. -/
def pass : ℝ≥0∞ := g.passWith fun d j => (g.party d j).state

/-- *Free inputs*: a corrupt party may feed the test any state that an honest party could hold under the same data. -/
def Free (σ : D → Fin T → PMF (U × R)) : Prop := ∀ d i, (σ d i).support ⊆ (g.party d i).state.support

/-- Key-free simulation with error `ε` for each accepted response, under free inputs: whatever the other parties feed,
party `j`'s simulation errs, in the mean, by at most `ε` times the chance of a pass, counted either for honest play or
for the play at hand (the larger, so that both readings of "for each response" are covered). -/
def KeyFreeWithin (E : D → Fin T → ErrorMeasure U Z) (ε : ℝ≥0∞) : Prop :=
  ∀ j σ, g.Free σ → (∀ d, σ d j = (g.party d j).state) →
    mean g.chal (fun d => mean (each T (σ d)) fun x =>
        (E d j).err ((g.party d j).shown fun y => g.acc d (update x j y)))
      ≤ ε * max g.pass (g.passWith σ)

end Game

/-- **Free inputs pay the product of one-party bounds.** If each party obeys a one-party bound `(ρ_j, λ_j)` under every
value of the data, and the proof is key-free with error `ε` for each response under free inputs, the test passes with
chance at most `∏ ρ_j / (1 - λ_j ε)`. -/
def FreeInputs : Prop :=
  ∀ (D U R Z : Type) (T : ℕ) (g : Game D U R Z T) (E : D → Fin T → ErrorMeasure U Z) (ρ lam : Fin T → ℝ≥0∞)
    (ε : ℝ≥0∞), (∀ d j, OneParty (g.party d j) (E d j) (ρ j) (lam j)) → (∀ j, lam j * ε < 1) →
    g.KeyFreeWithin E ε → g.pass ≤ ∏ j, ρ j / (1 - lam j * ε)

/-- The error in `L¹` distance, twice the statistical distance: its mean over key parts `u` from `F u` to the best `G`. -/
def l1Error (κ : PMF U) (F : U → Z → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ G : Z → ℝ≥0∞, mean κ fun u => ∑' z, ((F u z - G z) + (G z - F u z))

/-- **A bound for one party, in `L¹` distance.** `l1Error` is an error measure. If at each response `z` the key
parts that give `z` a chance of at most `g z` have mass at least `π`, the party obeys the bound `(Σ g, 1 + 1/π)`. So an
error `ε` lets a test ignore only key parts of mass about `ε`. -/
def Quantile : Prop :=
  ∀ (U R Z : Type) (A : Party U R Z), ∃ E : ErrorMeasure U Z, E.err = l1Error A.key ∧
    ∀ (g : Z → ℝ≥0∞) (π : ℝ≥0∞), π ≠ 0 → (∀ z, π ≤ mean A.key fun u => if A.shown 1 u z ≤ g z then 1 else 0) →
      OneParty A E (∑' z, g z) (1 + π⁻¹)

/-- **Boxes with an error.** If the shift of each coefficient reaches `b`, and `-b`, for key parts of mass at least `π`,
a party with a box of half-width `a` obeys the bound `((1 - b/a)^1280, 1 + 1/π)` in `L¹` distance. -/
def BoxQuantile : Prop :=
  ∀ c κ (a b : ℕ) (π : ℝ≥0∞) (E : ErrorMeasure (Vec 5 ℤ) (Vec 5 ℤ)), E.err = l1Error κ → π ≠ 0 → 1 ≤ a → b ≤ a →
    (∀ i, π ≤ mean κ (fun s => if (b : ℤ) ≤ scale c s i then 1 else 0) ∧
      π ≤ mean κ fun s => if scale c s i ≤ -(b : ℤ) then 1 else 0) →
    OneParty (boxParty c κ a) E ((((a - b : ℕ) : ℝ≥0∞) / a) ^ 1280) (1 + π⁻¹)

/-- **The chain on bare numbers.** `P k x` is the chance of a pass when parties `i < k` feed the states `x i` and the
others play honestly. If each party's step obeys a one-party bound with error `e`, and `e` is at most `ε` times the
pass rate at hand, the honest pass rate is at most `∏ ρ_j / (1 - λ ε)`. One `λ` serves all parties (take the largest).
This form needs no discrete model, so a bound for Gaussian pieces on the reals can enter it. -/
def Chain : Prop :=
  ∀ (T : ℕ) (X : Type) (A : Fin T → Set X) (P : ℕ → (Fin T → X) → ℝ) (ρ : Fin T → ℝ)
    (e : Fin T → (Fin T → X) → ℝ) (lam ε : ℝ), (∀ j, (A j).Nonempty) → (∀ k x, 0 ≤ P k x ∧ P k x ≤ 1) →
    (∀ j, 0 ≤ ρ j) → 0 ≤ lam → lam * ε < 1 →
    (∀ (j : Fin T) x, (∀ i, x i ∈ A i) →
      P j x ≤ ρ j * (⨆ y : A j, P (j + 1) (update x j y)) + lam * e j x) →
    (∀ (j : Fin T) x, (∀ i, x i ∈ A i) → e j x ≤ ε * P j x) →
    ∀ x, (∀ i, x i ∈ A i) → P 0 x ≤ ∏ j, ρ j / (1 - lam * ε)

/-! ## The attack side -/

/-- **A test that passes often cannot recentre the pieces.** On a finite probability space `w`, let party `j`'s nonce
piece have `n` centred coordinates of variance `v j`, all uncorrelated, with `Σ v j ≤ V`. Let any test pass with chance
`acc`, of mean `p`. Then the mean of some party's piece on a pass has squared length at most `V (1/p - 1) / T²`. With
the challenge fixed, the others average that party's accepted responses and hold `c u` up to this error. -/
def MeanShift : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (T n : ℕ) (w acc : Ω → ℝ) (y : Fin T → Fin n → Ω → ℝ) (v : Fin T → ℝ) (V p : ℝ), 0 < T →
    (∀ o, 0 ≤ w o ∧ 0 ≤ acc o ∧ acc o ≤ 1) → ∑ o, w o = 1 → p = ∑ o, w o * acc o → 0 < p →
    (∀ j, 0 < v j) → ∑ j, v j ≤ V → (∀ j k, ∑ o, w o * y j k o = 0) →
    (∀ j k j' k', ∑ o, w o * (y j k o * y j' k' o) = if j = j' ∧ k = k' then v j else 0) →
    ∃ j, ∑ k, ((∑ o, w o * acc o * y j k o) / p) ^ 2 ≤ V * (1 / p - 1) / T ^ 2

/-! ## Refusals do not name cheaters

With local tests an honest party refuses often, by design. Parties in a set `B` pass with chances `a i` by coins of
their own, the others (`O`) with chances `o j`. A party outside `B`, or the coordinator, sees the flags of `n`
attempts and names a cheater. -/

/-- A distribution on a finite type, as masses. -/
def IsDist {α : Type*} [Fintype α] (w : α → ℝ) : Prop := (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1

/-- An honest flag: pass (`true`) with chance `a`. -/
def coin (a : ℝ) (b : Bool) : ℝ := if b then a else 1 - a

section blame
variable {B O : Type} [Fintype B] [DecidableEq B] [Fintype O] [DecidableEq O]

/-- A strategy of the coalition `B - h` that sees `h`'s honest flag `b` first: it draws all flags of `B` from `K b`,
whose flag at `h` is `b`. -/
def IsRushing (h : B) (K : Bool → (B → Bool) → ℝ) : Prop := ∀ b, IsDist (K b) ∧ ∀ x, K b x ≠ 0 → x h = b

/-- The flags of `B` in one attempt when `h` is honest and the coalition `B - h` plays `K`. -/
def oneAttempt (a : B → ℝ) (h : B) (K : Bool → (B → Bool) → ℝ) (x : B → Bool) : ℝ := ∑ b, coin (a h) b * K b x

/-- The flags of `n` attempts. -/
abbrev Flags (B O : Type) (n : ℕ) := Fin n → (B → Bool) × (O → Bool)

/-- World `h`: `h` and the parties of `O` are honest, and `B - h` plays `K` in every attempt. -/
def world (a : B → ℝ) (o : O → ℝ) (h : B) (K : Bool → (B → Bool) → ℝ) (n : ℕ) (x : Flags B O n) : ℝ :=
  ∏ t, (oneAttempt a h K (x t).1 * ∏ j, coin (o j) ((x t).2 j))

/-- The parties that are honest in world `h`. -/
def honestIn (h : B) : B ⊕ O → Prop
  | Sum.inl i => i = h
  | Sum.inr _ => True

/-- A test reads the flags alone and names one party, or nobody (`none`), at random. -/
def IsTest {n : ℕ} (test : Flags B O n → Option (B ⊕ O) → ℝ) : Prop := ∀ x, IsDist (test x)

/-- The chance that the test names a party in `P` when the flags have the distribution `W`. -/
def named {n : ℕ} (W : Flags B O n → ℝ) (test : Flags B O n → Option (B ⊕ O) → ℝ) (P : B ⊕ O → Prop) : ℝ :=
  ∑ x, W x * ∑ s, if P s then test x (some s) else 0

end blame

/-- **Refusals do not name cheaters.** If the refusal chances of the parties in `B` sum to 1 or more, the coalition
`B - h` (at most `f` parties when `B` has `f + 1`) has a strategy, seeing `h`'s flag first, under which no attempt
passes, whichever `h` is honest; the flags then have one distribution in every world; and any test that names some
party with chance `δ` names, in some world, a party honest there with chance at least `δ/|B|`. -/
def RefusalsDoNotName : Prop :=
  ∀ (B O : Type) [Fintype B] [DecidableEq B] [Fintype O] [DecidableEq O] (a : B → ℝ) (o : O → ℝ),
    (∀ i, 0 ≤ a i ∧ a i ≤ 1) → (∀ j, 0 ≤ o j ∧ o j ≤ 1) → 1 ≤ ∑ i, (1 - a i) →
    ∃ K : B → Bool → (B → Bool) → ℝ, (∀ h, IsRushing h (K h)) ∧ ∀ n : ℕ,
      (∀ h x, world a o h (K h) n x ≠ 0 → ∀ t, ∃ i, (x t).1 i = false) ∧
      (∀ h h', world a o h (K h) n = world a o h' (K h') n) ∧
      ∀ test, IsTest test → ∀ h₀ : B, ∃ h : B,
        named (world a o h₀ (K h₀) n) test (fun _ => True) / Fintype.card B ≤
          named (world a o h (K h) n) test (honestIn h)

/-- **The rate condition is needed.** Flags of `B` with the honest pass chances and no attempt in which all pass
exist only if the refusal chances sum to 1 or more. -/
def BlockingNeedsRates : Prop :=
  ∀ (B : Type) [Fintype B] [DecidableEq B] (a : B → ℝ) (w : (B → Bool) → ℝ), IsDist w →
    (∀ i, ∑ x, (if x i = true then w x else 0) = a i) → w (fun _ => true) = 0 → 1 ≤ ∑ i, (1 - a i)

end LowerBounds.Reject

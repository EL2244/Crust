import LowerBounds.Copies.Statement.Weighted
import ShortLived.Ledger
import Mathlib.Analysis.Complex.Norm
/-! # A public test on the challenge

In `Budget` each attempt is answered. A design may also refuse some challenges after it has seen them, by a test that
reads the challenge alone, such as a bound on its values at the roots of `X^256 + 1`. The accepted challenges are then no
longer fair. This file shows that the budget stays shared. Such a process is a process of `Budget` that meets the accepted
challenges alone, and for even challenges, such as uniform ones, the rounded mean is still a ceiling
if the test respects negation and the automorphisms of the ring.
Tests that read the nonce, the key or the response are rejection, and lie outside. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Finset Common LowerBounds.Leak
open scoped ENNReal NNReal
variable {Ω K ι St In Out : Type} {ℓ : ℕ}

/-! ## A ceiling for filtered challenges -/

/-- Coefficient `k` of the result is the coefficient of `X^(u k + a)` in `c`, where `X^256 = -1`. For odd `u` and a multiple `a` of
256, these maps are the automorphisms `X ↦ X^u` of the ring and their negatives. At `u = 1` they are shifts. -/
def turn (a u : ℕ) (c : Poly) : Poly := fun k =>
  (if (u * k + a) % 512 < 256 then 1 else -1) * c ⟨(u * k + a) % 256, Nat.mod_lt _ (by norm_num)⟩

/-- The coefficient of `X^d` in `c* c`. At `d = 0` it is the weight of a challenge. -/
def auto (c : Poly) (d : Fin 256) : ℤ := ∑ e, c e * turn d 1 c e

/-- The distribution `ν'` is a *filtered* form of the fair distribution `ν`: it is at most `κ` times as large at each point,
it gives `c` and `-c` one chance, and the mean of `c* c` is still a constant. -/
structure Filtered (ν ν' : PMF Poly) (τ : ℕ) (κ : ℝ) : Prop where
  fair : Fair ν
  one_le : 1 ≤ κ
  ball : ∀ c ∈ ν'.support, c ∈ Ball τ
  below : ∀ c, (ν' c).toReal ≤ κ * (ν c).toReal
  neg : ∀ c, ν' (-c) = ν' c
  flat : ∀ d, d ≠ 0 → ∑ c ∈ Ball τ, (ν' c).toReal * auto c d = 0

/-- The bound of the averaging attack, with the two terms of variance, for the nonce and for the key, raised by `κ`. -/
def boundAt (κ : ℝ) (ℓ τ Q : ℕ) (v : ℝ) (η B : ℕ) : ℝ := bound ℓ τ Q (κ * v + 2 * (κ - 1) * τ * η ^ 2) η B

/-- **The rounded mean is a ceiling for filtered challenges.** -/
def FilteredIsCeiling : Prop :=
  ∀ (ℓ τ Q η B : ℕ) (v : ℝ≥0) (κ : ℝ) (ν ν' : PMF Poly), 0 < τ → 0 < Q → 0 < v → Filtered ν ν' τ κ →
    Ceiling ν' v η B (average (ℓ := ℓ) τ) Q (.ofReal (boundAt κ ℓ τ Q v η B))

/-- **The shared budget by weight, for filtered challenges.** The code is in the class of `WeightedSure` when it meets `ν`. -/
def FilteredWeightedSure : Prop :=
  ∀ (Ω K ι W St In Out : Type) [Fintype ι] (ℓ τ Q n η B : ℕ) (v : ℝ≥0) (κ : ℝ) (ν : PMF Poly)
    (S : Capped Ω K ι St In Out ℓ) (w : Out → ℝ≥0) (π : Worlds ι W) (A : K → W → List (Option (Seen Out ℓ)) → In)
    (quiet : In) (X : ι → ℝ≥0), ({ S with chal := ν } : Capped Ω K ι St In Out ℓ).Weighted w τ v η B →
    Filtered ν S.chal τ κ → 0 < Q → Q ≤ ∑ i, X i →
    1 ≤ S.winWeighted w π A n τ + ∑ i, (S.loneSeen π A quiet n i).toOuterMeasure {h | S.spent w i h < X i} +
      .ofReal (boundAt κ ℓ τ Q v η B)

/-! ## Tests that respect the ring -/

/-- The distribution is fair on the challenges of weight `τ`, and the automorphisms and their negatives keep it. -/
structure Even (ν : PMF Poly) (τ : ℕ) : Prop where
  fair : Fair ν
  ball : ∀ c ∈ ν.support, c ∈ Ball τ
  turn : ∀ a u c, 256 ∣ a → Odd u → ν (turn a u c) = ν c

/-- The test accepts each image of an accepted challenge under an automorphism or its negative. -/
def Respects (ok : Set Poly) : Prop := ∀ a u, 256 ∣ a → Odd u → ∀ c ∈ ok, turn a u c ∈ ok

/-- The test on the peak: `|c(ζ)|²` is at most `P` at each complex root `ζ` of `X^256 + 1`. -/
def peak (P : ℝ) : Set Poly := {c | ∀ ζ : ℂ, ζ ^ 256 = -1 → ‖∑ k : Fin 256, (c k : ℂ) * ζ ^ (k : ℕ)‖ ^ 2 ≤ P}

/-- The same test as a short-lived key computes it, in integers from a table of cosines. -/
def lowCharge (P : ℕ) : Set Poly := {c | ∀ j, ShortLived.charge c j ≤ P}

/-- **Such a test gives filtered challenges.** If it accepts with chance at least `1 / κ`, the accepted challenges are a filtered
form. The uniform distribution on a ball is even, and both forms of the test on the peak respect the ring. -/
def RespectsFilters : Prop :=
  (∀ (τ : ℕ) (κ : ℝ) (ν : PMF Poly) (ok : Set Poly) (h : ∃ c ∈ ok, c ∈ ν.support), Even ν τ → Respects ok →
    1 ≤ κ * (ν.toOuterMeasure ok).toReal → Filtered ν (ν.filter ok h) τ κ) ∧
  (∀ τ (h : (Ball τ).Nonempty), Even (PMF.uniformOfFinset (Ball τ) h) τ) ∧ (∀ P, Respects (peak P)) ∧
  ∀ P, Respects (lowCharge P)

/-! ## Refusing is a case of the model -/

namespace Capped
variable (S : Capped Ω K ι St In Out ℓ) (ok : Set Poly)

/-- The network in which a process learns the challenge of its attempt, and responds only if the test accepts it. -/
def refusing (s : Vec ℓ ℤ) : Net ι St In (Seen Out ℓ) where
  who := S.who
  step t st m := (S.code.act t st m).bind fun r => match r.2.2 with
    | none => PMF.pure (r.1, r.2.1, none)
    | some y => S.chal.map fun c => (S.code.learn r.1 c, r.2.1, if c ∈ ok then some (c, y + scale c s) else none)

/-- The same parties, recoded. Before an attempt a process draws a challenge of its own, and drops the attempt if the test
refuses it. Else it meets an accepted challenge. -/
def recode (h : ∃ c ∈ ok, c ∈ S.chal.support) : Capped Ω K ι St In Out ℓ :=
  { S with
    code := ⟨fun t st m => (S.code.act t st m).bind fun r => match r.2.2 with
      | none => PMF.pure r
      | some _ => S.chal.map fun c => if c ∈ ok then r else (S.code.learn r.1 c, r.2.1, none), S.code.learn⟩
    chal := S.chal.filter ok h }
end Capped

/-- **Recoding.** The recoded parties form the refusing network, and stay in the classes of `Budget` and `Weighted`. -/
def Recoding : Prop :=
  ∀ (Ω K ι St In Out : Type) (ℓ : ℕ) (S : Capped Ω K ι St In Out ℓ) (ok : Set Poly) (h : ∃ c ∈ ok, c ∈ S.chal.support),
    (∀ s, (S.recode ok h).net s = S.refusing ok s) ∧ (∀ v η B, S.Short v η B → (S.recode ok h).Short v η B) ∧
    ∀ w τ v η B, S.Weighted w τ v η B →
      ({ S.recode ok h with chal := S.chal } : Capped Ω K ι St In Out ℓ).Weighted w τ v η B

/-- **At 17 of 25, with refusals.** For even challenges, such as uniform ones, `ShareAt17Of25` holds for parties that refuse by a test that respects the ring
and accepts at least 99% of all challenges. Only answered attempts count as responses. At this count `boundAt` passes `1/16`
for a test that accepts less than about 97.4% (computed), so the bound needs more responses there. -/
def RefusingAt17Of25 : Prop :=
  ∀ (Ω K W St In Out : Type) (n : ℕ) (δ : ℝ≥0∞) (S : Capped Ω K (Fin 9) St In Out 6) (ok : Set Poly)
    (h : ∃ c ∈ ok, c ∈ S.chal.support) (π : Worlds (Fin 9) W) (A : K → W → List (Option (Seen Out 6)) → In) (quiet : In),
    S.Short (6000 ^ 2) 68 48000 → Even S.chal 49 → Respects ok → 0.99 ≤ (S.chal.toOuterMeasure ok).toReal →
    (∀ i, ((S.recode ok h).lone π A quiet n i).toOuterMeasure {x | x < 7456541} ≤ δ) →
    15 / 16 ≤ (S.recode ok h).win π A n (average 49) (2 ^ 26) + 9 * δ

/-- **The same at any rate.** If the test accepts with chance at least `1 / κ`, the bound holds at `κ 2^26` responses or more, of
which each lone process gives a ninth. -/
def RefusingAtAnyRate : Prop :=
  ∀ (Ω K W St In Out : Type) (n Q X : ℕ) (κ : ℝ) (δ : ℝ≥0∞) (S : Capped Ω K (Fin 9) St In Out 6) (ok : Set Poly)
    (h : ∃ c ∈ ok, c ∈ S.chal.support) (π : Worlds (Fin 9) W) (A : K → W → List (Option (Seen Out 6)) → In) (quiet : In),
    S.Short (6000 ^ 2) 68 48000 → Even S.chal 49 → Respects ok → 1 ≤ κ * (S.chal.toOuterMeasure ok).toReal →
    κ * 2 ^ 26 ≤ Q → Q ≤ 9 * X → (∀ i, ((S.recode ok h).lone π A quiet n i).toOuterMeasure {x | x < X} ≤ δ) →
    15 / 16 ≤ (S.recode ok h).win π A n (average 49) Q + 9 * δ
end LowerBounds.Copies

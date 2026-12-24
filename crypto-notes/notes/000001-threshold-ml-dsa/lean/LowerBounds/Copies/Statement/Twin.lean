import LowerBounds.Copies.Statement.Net
import LowerBounds.Copies.Statement.Nonce
/-! # Twin runs on one prepared nonce

Let the states at some moment fix a nonce `y`: a stored record holds it, or the parties prepared it jointly. Suppose that
two worlds can each finish a signature on it. The attacker runs its own parties twice, once in each world, on two
messages, and gets two responses on `y`. Three bounds are cases of this.

* Two copies of one process, started from a record that fixes its nonce.
* Two signer sets `F` and `F'` that meet only in corrupt parties. The worlds are their honest parts.
* A prepared attempt that still opens when some honest parties restart from their records and others fall silent. The
  old processes of one part stand in one world, and their restarted copies in the other. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common Finset
open scoped ENNReal

/-- A challenge with a response modulo `q`. -/
abbrev Response (ℓ : ℕ) := (Fin 256 → ℤ) × Vec ℓ Fq

/-- A network at the moment of the split. The point `ω` fixes the states, the corrupt parties' record, the key part and
the nonce. `read` finds the finished signature, if there is one, in what a world has heard. It may use the record to
remove nonce terms that the attacker knows. -/
structure Prepared (Ω K ι St In Out : Type) (ℓ : ℕ) where
  start : PMF Ω
  net : Net ι St In Out
  first : Ω → ι → St
  record : Ω → K
  key : Ω → Vec ℓ ℤ
  nonce : Ω → Vec ℓ Fq
  read : K → ι → List (Option Out) → Option (Response ℓ)

namespace Prepared
variable {Ω K ι W St In Out : Type} {ℓ : ℕ} (S : Prepared Ω K ι St In Out ℓ) (π : Worlds ι W)
  (B : K → W → List (Option Out) → In) (quiet : In) (n : ℕ)

/-- What the world of `i` signs when it is played alone, given `ω`. -/
def lone (i : ι) (ω : Ω) : PMF (Option (Response ℓ)) :=
  (S.net.run (π.alone S.net.who (B (S.record ω)) quiet i) n (S.first ω, [])).map fun x =>
    S.read (S.record ω) i (π.heard S.net.who i x.2)

/-- Each signature of the world of `i` has a challenge of absolute sum at most 49, and responds on the prepared nonce. -/
def Uses (i : ι) : Prop := ∀ ω c z, some (c, z) ∈ (S.lone π B quiet n i ω).support →
  ∑ k, |c k| ≤ 49 ∧ z = S.nonce ω + scale c (modq (S.key ω))

/-- The chance that both worlds sign in the run of all worlds, and that division returns the key part. -/
def win (i j : ι) : ℝ≥0∞ := mean S.start fun ω =>
  (S.net.run (π.merged S.net.who (B (S.record ω))) n (S.first ω, [])).toOuterMeasure {x | ∃ c z c' z',
    S.read (S.record ω) i (π.heard S.net.who i x.2) = some (c, z) ∧
    S.read (S.record ω) j (π.heard S.net.who j x.2) = some (c', z') ∧
    extractMod c c' z z' = fun m => (S.key ω m : ℚ)}

/-- The chance that independent lone runs of the two worlds sign under one and the same challenge. No claim bounds it. On
two messages, with a random oracle, it is about `2^-225` for each pair of attempts, by the number of challenges. -/
def clash (i j : ι) : ℝ≥0∞ := mean S.start fun ω =>
  (both (S.lone π B quiet n i ω) (S.lone π B quiet n j ω)).toOuterMeasure
    {r | ∃ c z z', r = (some (c, z), some (c, z'))}
end Prepared

/-- **Twin runs give the key.** Let two worlds be apart from the start and both use the prepared nonce. The attack wins
with the mean product of the two lone chances to sign, less the chance of equal challenges. -/
def Twin : Prop :=
  ∀ (Ω K ι W St In Out : Type) (ℓ n : ℕ) (S : Prepared Ω K ι St In Out ℓ) (π : Worlds ι W)
    (B : K → W → List (Option Out) → In) (quiet : In) (i j : ι),
    π.world 0 i ≠ π.world 0 j → (∀ ω, size (S.key ω) ≤ 42757) → S.Uses π B quiet n i → S.Uses π B quiet n j →
    mean S.start (fun ω => (S.lone π B quiet n i ω).toOuterMeasure {r | r.isSome} *
      (S.lone π B quiet n j ω).toOuterMeasure {r | r.isSome}) ≤ S.win π B n i j + S.clash π B quiet n i j
end LowerBounds.Copies

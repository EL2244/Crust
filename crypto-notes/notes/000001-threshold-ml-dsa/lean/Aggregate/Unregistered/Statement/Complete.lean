import Aggregate.Unregistered.Statement
import Aggregate.Unregistered.Statement.Key.Fill
open Aggregate.Iop.Fields

/-! # The inner proof for unregistered keys: honest tables -/

noncomputable section
namespace Aggregate.Unregistered
open Aggregate.Iop Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Inner (Commits)
open Aggregate.Iop.Inner.Any (pinnedClasses cols₁)
open Common (Bytes)
open Fips204 (real ml65 Bound verifyInternal)

/-- The standard's verifier accepts a signature on the entry within the two cuts: SampleInBall reads at most 264 bytes,
and each entry of ExpandA takes at most 280 draws, below the least bound of 298 that the standard allows. About one key
in 2^127 is left out. -/
def Signed (e : Bytes × Bytes) : Prop :=
  ∃ (sig : Bytes) (b : Bound), b.ball ≤ 264 ∧ b.ntt ≤ 280 ∧ verifyInternal ml65 real b e.1 e.2 sig = some true

/-- **The inner rounds are live.** Such entries exist. For each class, all pairs and each list of such entries that fits,
some table is good for some digest words among the 2,928 that are sent. On each word that commits the table, some prover
passes each round with a chance above 2^-24 and ends with true deferred claims. That honest proofs pass with a chance
near 1, and that the hashed verifier and the outer circuit accept, is not proved. -/
def Complete : Prop := (∃ e, Signed e) ∧ ∀ c ∈ pinnedClasses, ∀ a b (l : List (Bytes × Bytes)), 1 ≤ l.length →
  l.length ≤ 2 ^ c.1.n - 16 → (∀ e ∈ l, Signed e) → ∃ clear t,
    let S := Inner.Any.pinnedInner c cols₁ ⟨a, b, l.map record, clear⟩
    Inner.Any.Fill.Sent clear ∧ S.l.Good (S.slotsOf t) ∧ (∃ f, Commits cm c.1.g₀ cols₁ t f) ∧ ∀ f, Commits cm c.1.g₀ cols₁ t f →
      ¬ Doomed (ENNReal.ofReal (1 / 2 ^ 24 : ℚ)) (fun out => ∀ x ∈ out, x.Holds S.data) (S.parts.tree f)

end Aggregate.Unregistered

import Ml87.Glaze.Joined.Statement.Driven
-- A copy of parts of `Glaze.Joined.Statement.Met` and `SignsKeyed` at the constants of ML-DSA-87.
/-! # The joined form: a key that is not zero passes all tests, and events that name the key

`TestsMet` of `Statement/List` leaves out the test of the specification on the length of the key, and at `T < N` its proof deals the key zero. `KeyTestsMet` adds this test, which acts on the recentred classes 13 of 19
and 17 of 25. The events of `Statement/Driven` name no key, so they also hold the runs in which no deal passes and the key is zero. The events here name the public key. No size of `R` and no rate is shown. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image

/-- The test on the key of a recentred class: on each part the squared length is at least half its mean. -/
def LongKey {ρ : Row} (d : Deal ρ) : Prop := ρ.α₀ ≠ none →
  256 * 7 * ⌊1000 * ρ.width.1⌋ ^ 2 / 20000 ≤ ∑ i, d.secret.1 i ^ 2 ∧ 256 * 8 * ⌊1000 * ρ.width.2⌋ ^ 2 / 20000 ≤ ∑ i, d.secret.2 i ^ 2
/-- The further tests of `Statement/List` with this one. -/
def Listing.allTests {ρ : Row} (L : Listing ρ) (d : Deal ρ) : Prop := L.tests (madeCut ρ) d ∧ LongKey d
/-- **The tests can be met with the test on the key**, which the key zero fails at 13 of 19 and 17 of 25. -/
def KeyTestsMet : Prop := (∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ heavy, ∃ R, (L.setting (madeCut ρ) L.allTests heavy).Sound R) ∧
  ∀ ρ ∈ keys, 10 < ρ.T → ρ.T < ρ.N → ∀ d : Deal ρ, LongKey d → d.secret ≠ 0
/-- **Not the key zero alone.** Some matrix has even cosets, and under each list that passes CheckList a deal passes KeyCheck and all these tests with a key of which neither part is zero. -/
def KeyMet : Prop := (∃ A, Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 A) ∧
  ∀ ρ ∈ keys, ∀ l : Listing ρ, l.Checks → ∃ x ∈ (deal ρ).support, (l.dealer (madeCut ρ) l.allTests).pass x ∧ x.secret.1 ≠ 0 ∧ x.secret.2 ≠ 0

variable {Γ : Setting} {S : Session Γ} (D : S.Driver) (J : Job Γ)
/-- The honest network signs with a positive chance under the key of each matrix with even cosets and each deal that passes the check, in the game with the seeded dealer. -/
def SignsUnderEach (oneKey : Bool) (d Qa Qs : ℕ) (kept : Dig) (last : Party Γ.ρ) : Prop := let M : Model (protocol Γ S oneKey d) := sameModel (model₇ (argued Γ S) Qa Qs)
  ∀ a : Rho × Mat, Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 a.2 → ∀ x ∈ (given (deal Γ.ρ) Γ.Δ.pass).support,
  0 < (Env.random (laws₇ (argued Γ S))).Pr (aside Ora₄.law (M.game ∅ (returns J.M fun ok k => ok ∧ k = (a, image a.2 x.secret)) (seeding (driving D J kept last))))
/-- The same in the game with a dealer that draws directly. -/
def SignsDirect (Qa Qs : ℕ) (kept : Dig) (last : Party Γ.ρ) : Prop :=
  ∀ a : Rho × Mat, Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 a.2 → ∀ x ∈ (given (deal Γ.ρ) Γ.Δ.pass).support,
  0 < (model₇ (argued Γ S) Qa Qs).adv (.random (laws₇ (argued Γ S))) ∅ (returns J.M fun ok k => ok ∧ k = (a, image a.2 x.secret)) (driving D J kept last)

end Glaze.Game.Joined

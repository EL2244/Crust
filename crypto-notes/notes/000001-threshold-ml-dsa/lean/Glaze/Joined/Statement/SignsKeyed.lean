import Glaze.Joined.Statement.Met
/-! # The joined form: the top game signs under each dealt key

The events of `Statement/Driven` name no key, so they also hold the runs in which no deal passes and the key is zero. Here the event names the public key, and not the deal, for each matrix with even cosets and each deal
that passes under a sound dealer. Nobody is corrupt, the draws are exact, and no rate is shown. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {S : Session Γ} (D : S.Driver) (J : Job Γ)

/-- The honest network signs with a positive chance under the key of each such matrix and deal, in the game with the seeded dealer. -/
def SignsUnderEach (oneKey : Bool) (d Qa Qs : ℕ) (kept : Dig) (last : Party Γ.ρ) : Prop := let M : Model (protocol Γ S oneKey d) := sameModel (model₇ (argued Γ S) Qa Qs)
  ∀ a : Rho × Mat, Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 a.2 → ∀ x ∈ (given (deal Γ.ρ) Γ.Δ.pass).support,
  0 < (Env.random (laws₇ (argued Γ S))).Pr (aside Ora₄.law (M.game ∅ (returns J.M fun ok k => ok ∧ k = (a, image a.2 x.secret)) (seeding (driving D J kept last))))
/-- The same in the game with a dealer that draws directly. -/
def SignsDirect (Qa Qs : ℕ) (kept : Dig) (last : Party Γ.ρ) : Prop :=
  ∀ a : Rho × Mat, Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 a.2 → ∀ x ∈ (given (deal Γ.ρ) Γ.Δ.pass).support,
  0 < (model₇ (argued Γ S) Qa Qs).adv (.random (laws₇ (argued Γ S))) ∅ (returns J.M fun ok k => ok ∧ k = (a, image a.2 x.secret)) (driving D J kept last)
/-- **The protocol signs under each dealt key**, over the ideal session, on the engine and on its real messages, with both dealers. -/
def SignsKeyed : Prop := ∀ (Γ : Setting) r oneKey d Qa Qs kept (J : Job Γ) last R, 0 < d → Γ.OnLines → Γ.R = .spec → Γ.Sound R → J.B.file.length = 619072 →
  J.Fits Qa Qs → 0 < J.B.blocks → last ∈ J.S →
  let Both {S : Session Γ} (D : S.Driver) := SignsDirect D J Qa Qs kept last ∧ SignsUnderEach D J oneKey d Qa Qs kept last
  Both (earlyDriver Γ) ∧ (Γ.ρ.N ≤ r → J.B.row < 256 → (OnEngine.request J.B).Accepted →
    Both (OnEngine.driver Γ ∅ r) ∧ ∀ [OnEngine.Cap] (Φ : MoulinUnaided.EngineWire.Suite (OnEngine.setup Γ ∅)), Both (OnEngine.Wire.driver Φ r))
/-- **Such keys exist, and not the key zero alone.** Some matrix has even cosets, and under each list that passes CheckList a deal whose key is not zero passes KeyCheck and all tests of `Statement/Met`. -/
def KeyMet : Prop := (∃ A, Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 A) ∧
  ∀ ρ ∈ rows, ∀ l : Listing ρ, l.Checks → ∃ x ∈ (given (deal ρ) (l.dealer ρ.cut l.allTests).pass).support, (l.dealer ρ.cut l.allTests).pass x ∧ x.secret ≠ 0

end Glaze.Game.Joined

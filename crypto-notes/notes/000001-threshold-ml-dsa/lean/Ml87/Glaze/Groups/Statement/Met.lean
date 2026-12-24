import Ml87.Glaze.Groups.Statement.Wired
import Ml87.Glaze.Groups.Statement.DriverWire
/-! # The joined form on small groups: keys that are not zero, and the premises together

The deal in the proof of `TestsMet` has the key zero, and the events of `Statement/Driven` name no key, so they also hold the runs in which no deal passes and the key is zero. Here the event names the public key, and not the deal.
`KeyMet` gives a passing deal for each key: KeyCheck and the floor read no noise, the tests on shares read it only through `s₁` modulo `p'`, and the exact noise of a part has no bound. `Together` meets the premises of the closed bounds on the setting, for each row. `Statement/Pinned` has the counts of an adversary.
Nobody is corrupt in the runs, the draws are exact, and no size of `R` and no rate of signing is shown. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open MoulinUnaided.EngineWire (Suite)
variable {Γ : Setting} {S : Session Γ} (D : S.Driver) (J : Job Γ)

/-- The honest network signs under the public key `k` with a positive chance, in the game with the dealer that draws directly and in the game with at most `d` deals on seeds. -/
def SignsAs (d Qa Qs : ℕ) (kept : Dig) (last : Party Γ.ρ) (k : Public) : Prop := let M : Model (protocol Γ S d) := sameModel (model₇ (argued Γ S) Qa Qs)
  0 < (model₇ (argued Γ S) Qa Qs).adv (.random (laws₇ (argued Γ S))) ∅ (returns J.M fun ok k' => ok ∧ k' = k) (driving D J kept last) ∧
  0 < (Env.random (laws₇ (argued Γ S))).Pr (aside Ora₄.law (M.game ∅ (returns J.M fun ok k' => ok ∧ k' = k) (seeding (driving D J kept last))))
/-- **The protocol signs under the key of each deal that passes**, over the ideal session, on the engine and on its real messages, for each matrix with even cosets. -/
def SignsKeyed : Prop := ∀ (Γ : Setting) r d Qa Qs kept (J : Job Γ) last R, 0 < d → Γ.OnLines → Γ.R = .spec → Γ.Sound R → J.B.file.length = 619072 →
  J.Fits Qa Qs → 0 < J.B.blocks → last ∈ J.S → ∀ a : Rho × Mat, Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 a.2 → ∀ x ∈ (deal Γ.ρ).support, Γ.Δ.pass x →
  let Signs {S : Session Γ} (D : S.Driver) := SignsAs D J d Qa Qs kept last (a, image a.2 x.secret)
  Signs (earlyDriver Γ) ∧ (Γ.ρ.N ≤ r → J.B.row < 256 → (OnEngine.request J.B).Accepted →
    Signs (OnEngine.driver Γ ∅ r) ∧ ∀ [OnEngine.Cap] (Φ : Suite (OnEngine.setup Γ ∅)), Signs (OnEngine.Wire.driver Φ r))
/-- **Each key can be dealt.** Some matrix has even cosets, and under each list that passes CheckList each vector `s` is the key of a deal that passes KeyCheck and the further tests of the specification. -/
def KeyMet : Prop := (∃ A, Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 A) ∧
  ∀ ρ ∈ keys, ∀ l : Listing ρ, l.Checks → ∀ s, ∃ x ∈ (deal ρ).support, (l.dealer l.tests).pass x ∧ x.secret = s
/-- **The premises hold together.** Each line has a list, a rate, starting values, tables, a set of `T - 1` parties and primitives with tags of 256 bits (constant maps in the proof, and the bounds ask nothing of them), at the caps on attempts and answers. In this setting
a pool of one block on the line signs under each key with a positive chance, on ideal channels and on real messages. -/
def Together : Prop := ∀ L ∈ lines, ∃ ρ ∈ keys, ∃ l : Listing ρ, l.Checks ∧ lineAt ρ L.number = L ∧ ∃ R reciprocal root, Starts reciprocal root ∧
  let Γ := l.written l.tests
  ((deal ρ).toOuterMeasure {x | Γ.Δ.pass x}).toReal * R = 1 ∧ (∀ q qM, Γ.Specified (.proved R (2 ^ 72) (2 ^ 64) q qM)) ∧
  (∃ P, Γ.Tabled P .printed (2 ^ (-44.4 : ℝ)) (2⁻¹ ^ 94) ∧ sampling P .printed = coded Γ.line reciprocal root) ∧ Nonempty (PieceSet ρ) ∧
  (∀ [OnEngine.Cap] C, ∃ Φ : Suite (OnEngine.setup Γ C), Fintype.card Φ.Tag = 2 ^ 256) ∧
  ∃ (J : Job Γ) (last : Party ρ), J.B.row = L.number ∧ J.B.blocks = 1 ∧ ∀ d kept (a : Rho × Mat) s, 0 < d → Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 a.2 →
    SignsAs (OnEngine.driver Γ ∅ ρ.N) J d (2 ^ 72) (2 ^ 64) kept last (a, image a.2 s) ∧
    ∀ [OnEngine.Cap] (Φ : Suite (OnEngine.setup Γ ∅)), SignsAs (OnEngine.Wire.driver Φ ρ.N) J d (2 ^ 72) (2 ^ 64) kept last (a, image a.2 s)

end Glaze.Game.Joined

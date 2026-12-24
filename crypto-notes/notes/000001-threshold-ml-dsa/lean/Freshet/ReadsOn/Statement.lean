import Freshet.Dealing.Statement.Opened
import Freshet.Dealing.Witness.Committee
import Fips204.ReadsOn.Statement
/-! # Freshet where SampleInBall reads on

The bounds hold for each run that agrees with the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace Freshet.ReadsOn
open Common ShortLived Dealing _root_.ReadsOn

/-- The place of H among the game's oracles. -/
def hash (G : Setting) : HashAt (Showing.Point.law (G := G)) :=
  ⟨(· matches .base (.h _)), fun | .base (.h _), o => o | _, _ => 0, fun
    | .base (.h _), _ => PMF.map_id _
    | .base (.g _), e | .base (.commit ..), e | .base (.draw ..), e | .base (.list ..), e | .base (.salt ..), e | .base (.root ..), e
    | .base (.header ..), e | .base (.weights ..), e | .base (.tab ..), e | .base (.coins ..), e | .salt _, e | .leaf .., e => nomatch e⟩
/-- The verifier of identity keys calls H at most w times. `Setting.SchemeCalls` bounds key generation and signing alone. -/
def Verifies (G : Setting) (w : ℕ) : Prop := ∀ k m σ, (G.Γ.verify k m σ).Calls (fun _ => true) w
/-- The step, for each event at the end of a run with qh calls of oracles and qm other moves. Each identity key, move and vouch of the card costs w calls,
and each move and the signature 4 more. -/
def Step : Prop := ∀ (G : Setting) (w : ℕ), G.SchemeCalls w → Verifies G w → ∀ (𝒜 : Showing.Adversary G) (qh qm : ℕ),
  (∀ i, (𝒜 i).Calls Showing.Move.isHash qh) → (∀ i, (𝒜 i).Calls (fun x => !Showing.Move.isHash x) qm) → ∀ E : Ending G → Prop,
  Within (hash G) (E <$> Unnumbered.game 𝒜) (Unnumbered.chance 𝒜 E + (qh + (G.N + qm + G.D) * w + 4 * qm + 4 : ℕ) / 2 ^ 425)
/-- The bound of `Unnumbered.UnforgeableOpened`. -/
def Lead : Prop := ∀ (G : Setting) (w : ℕ), G.Fit → G.SchemeCalls w → Verifies G w → ∀ (W : Widths) (eS μ e δ : ℝ),
  G.views.S.Fit W eS μ → 0 ≤ e → Core.Late.RawNear W e δ → 0 ≤ δ → ∀ (𝒜 : Showing.Adversary G) (m qh qm : ℕ),
  (∀ i, NamesAtMost Showing.Move.session m (𝒜 i) ∅) → (∀ i, (𝒜 i).Calls Showing.Move.isHash qh) →
  (∀ i, (𝒜 i).Calls (fun x => !Showing.Move.isHash x) qm) →
  Within (hash G) (Ending.Forged <$> Unnumbered.game 𝒜)
    (boundOpened w W eS e δ (Showing.toBase (Unnumbered.toNumbered 𝒜)) m (qh + G.D * qm) qm + Unnumbered.added G qh qm +
      (qh + (G.N + qm + G.D) * w + 4 * qm + 4 : ℕ) / 2 ^ 425)
/-- The settings of the witnesses, whose identity scheme is stock ML-DSA-65, meet `Verifies` from 4 calls on. -/
def Met : Prop := ∀ w, 4 ≤ w → (∀ U K pre first, Verifies (Witness.design U K pre first) w) ∧
  ∀ N C U K pre start first, Verifies (Witness.committee N C U K pre start first) w
/-- The answers that count as short are those of H. -/
def Marks : Prop := ∀ (G : Setting) y o, o ∈ (hash G).short (.base (.h y)) ↔ o ∈ Fips204.LongBall.short
end Freshet.ReadsOn

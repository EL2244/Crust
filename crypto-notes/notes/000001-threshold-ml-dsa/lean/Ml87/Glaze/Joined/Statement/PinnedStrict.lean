import Ml87.Glaze.Joined.Statement.Pinned
import Ml87.Glaze.Joined.Statement.Unseeded
-- A copy of a part of `Glaze.Joined.Statement.Pinned` at the constants of ML-DSA-87.
/-! # The joined form: the stricter win and the dealer's hand-out are pinned

`Refused.Swaps` and `SwapsDrawn` would hold as well of the plain win with no swap. `Strict` and `Direct` fix the stricter win over each session, and `Hands` fixes what the dealer on seeds hands out. -/
noncomputable section
namespace Glaze.Game.Joined.Pinned
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Pins Classical
open Finset hiding image
variable {Γ : Setting} {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} {P : Below Γ}

/-- In each state with fewer than `T` corrupt parties, after any commands to move the key, the stricter win is the stock verifier's verdict on a message that no honest party approved. -/
def WinsStrictly (M : Model 𝒮) (hash : Bytes → Prog O RO Out) : Prop := ∀ (g : Config 𝒮) (C : Finset (Party Γ.ρ)) m σ, let k := g.log.pub.1
  (∀ j, g.log.Corrupt j ↔ j ∈ C) → #C < Γ.ρ.T → (M.unapproved 0).voided ⟨holding k, m, σ⟩ g = (· ∧ Unasked g.log (holding k) m) <$> accepts hash 75 k.pk m σ
/-- The stricter chance `strict` is that of the game of `Fixes` under this win. -/
def FixesStrictly (P : Below Γ) (B : Begins (scheme₇ P)) (n : Numbers) (oneKey : Bool) (d : ℕ)
    (strict : Finset (Party Γ.ρ) → Adversary (B.seeded oneKey d) (Forgery (types Γ)) → ℝ) : Prop :=
  let M : Model (B.seeded oneKey d) := sameModel (model₇ P n.Qa n.Qs)
  (∀ C A, strict C A = (Env.random (laws₇ P)).Pr (aside (Ora₄.law (ρ := Γ.ρ)) (M.game C (M.unapproved 0).voided A))) ∧
  WinsStrictly M fun y => call (R := Two (Hashes₇ P) (Ora₄.Ans (ρ := Γ.ρ))) (.inl (.inl (.inl y)))
/-- **The games of `Refused` and of `Wire.StrictWithCode`.** -/
def Strict : Prop := ∀ (Γ : Setting) (S : Session Γ) (n : Numbers) oneKey d, FixesStrictly (argued Γ S) (begins Γ S) n oneKey d (Refused.strict n) ∧
  ∀ D : Draws Γ.R, FixesStrictly (D.argued S) (D.begins S) n oneKey d (Draws.strict n)
/-- **The games of `Unseeded`**: the model of `Fixes` under the stricter win. Caps, counts, probe and dealer are not stated again. -/
def Direct : Prop := ∀ (Γ : Setting) (P : Below Γ) (n : Numbers), let M := model₇ P n.Qa n.Qs
  (∀ C A, Unseeded.strict n C A = M.adv (.random (laws₇ P)) C (M.unapproved 0).voided A) ∧ WinsStrictly M fun y => call (R := Hashes₇ P) (.inl (.inl y))
/-- The public key and `u₀` are those of one deal, which passed or is zero, and each party holds its part of this deal, with one key for each pair. -/
def Shared (pub : (types Γ).Pub) (v : Party Γ.ρ → Vault Γ) : Prop := ∃ d : Deal Γ.ρ, (Γ.Δ.pass d ∨ d = ⟨0, 0⟩) ∧ pub.1.2 = image pub.1.1.2 d.secret ∧ pub.2 = d.estimate ∅ ∧
  ∀ i, (v i).key = d.heldBy i ∧ ∀ j, (v i).pair j = (v j).pair i
/-- **The dealer on seeds hands out the key**, on each path, with exact and with other draws. The seeds beside these states are in no claim here. -/
def Hands : Prop := ∀ (Γ : Setting) (S : Session Γ) (D : Draws Γ.R) oneKey d,
  Leaves (fun y => Shared y.1 fun i => (y.2.1 i).1.1.1.1.2.2) (protocol Γ S oneKey d).setup ∧ Leaves (fun y => Shared y.1 fun i => (y.2.1 i).1.1.1.1.1.2.2) (D.protocol S oneKey d).setup

end Glaze.Game.Joined.Pinned

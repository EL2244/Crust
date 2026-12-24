import Ml87.Glaze.Groups.Statement.Pinned
import Ml87.Glaze.Groups.Statement.Unseeded
/-! # The joined form on small groups: the stricter win and the dealer are pinned

`Refused.Swaps` and `SwapsDrawn` would also hold if the stricter win were the plain one and the swap did nothing. `Strict` and `Direct` fix the stricter win, and `Hands` and `HandsDirect` fix what the two dealers hand out. -/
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
def FixesStrictly (P : Below Γ) (B : Begins (scheme₇ P)) (n : Numbers) (d : ℕ)
    (strict : Finset (Party Γ.ρ) → Adversary (B.seeded d) (Forgery (types Γ)) → ℝ) : Prop :=
  let M : Model (B.seeded d) := sameModel (model₇ P n.Qa n.Qs)
  (∀ C A, strict C A = (Env.random (laws₇ P)).Pr (aside (Ora₄.law (ρ := Γ.ρ)) (M.game C (M.unapproved 0).voided A))) ∧
  WinsStrictly M fun y => call (R := Two (Hashes₇ P) (Ora₄.Ans (ρ := Γ.ρ))) (.inl (.inl (.inl y)))
/-- **The games of `Refused` and of `Wire.StrictWithCode`.** -/
def Strict : Prop := ∀ (Γ : Setting) (S : Session Γ) (n : Numbers) d, FixesStrictly (argued Γ S) (begins Γ S) n d (Refused.strict n) ∧
  ∀ D : Draws Γ.R, FixesStrictly (D.argued S) (D.begins S) n d (Draws.strict n)
/-- **The games of `Unseeded`**: the caps of `Fixes` under the stricter win, with the dealer that draws directly. -/
def Direct : Prop := ∀ (Γ : Setting) (P : Below Γ) (n : Numbers), let M := model₇ P n.Qa n.Qs
  (∀ C A, Unseeded.strict n C A = M.adv (.random (laws₇ P)) C (M.unapproved 0).voided A) ∧ WinsStrictly M fun y => call (R := Hashes₇ P) (.inl (.inl y))
/-- The public key is that of one deal, which passed or is zero, `u₀` is zero, and each party holds its part of this deal, with one key for each pair. The points lie on a polynomial of degree under `T` with the value `s₁` at 0. -/
def Shared (pub : (types Γ).Pub) (v : Party Γ.ρ → Vault Γ) : Prop := ∃ d : Deal Γ.ρ, (Γ.Δ.pass d ∨ d = ⟨0, 0, 0⟩) ∧ pub.1.2 = image pub.1.1.2 d.secret ∧ pub.2 = 0 ∧
  (∃ c : Fin (Γ.ρ.T - 1) → Response, ∀ i, d.point i = modp d.secret.1 + ∑ e, xAt i ^ (e.val + 1) • c e) ∧ ∀ i, (v i).key = d.heldBy i ∧ ∀ j, (v i).pair j = (v j).pair i
/-- **The dealer hands out the key**, on each path of both set-ups. The seeds beside these states are in no claim here. -/
def Hands : Prop := ∀ (Γ : Setting) (S : Session Γ) (D : Draws Γ.R) d,
  Leaves (fun y => Shared y.1 fun i => (y.2.1 i).1.1.1.1.2.2) (protocol Γ S d).setup ∧ Leaves (fun y => Shared y.1 fun i => (y.2.1 i).1.1.1.1.1.2.2) (D.protocol S d).setup
/-- The public key is that of one deal that can be drawn and that passed, and each party holds its part of this deal, with one key for each pair. -/
def Passed (pub : (types Γ).Pub) (v : Party Γ.ρ → Vault Γ) : Prop := ∃ d ∈ (deal Γ.ρ).support, Γ.Δ.pass d ∧ pub = ((pub.1.1, image pub.1.1.2 d.secret), 0) ∧
  ∀ i, (v i).key = d.heldBy i ∧ ∀ j, (v i).pair j = (v j).pair i
/-- **The dealer that draws directly hands out the key**, in both games of `Unseeded`, if some deal passes. -/
def HandsDirect : Prop := ∀ (Γ : Setting) (S : Session Γ) (D : Draws Γ.R) R, Γ.Sound R →
  (∀ y ∈ ((Env.random (laws₇ (argued Γ S))).law (scheme₇ (argued Γ S)).setup).support, Passed y.1 fun i => (y.2.1 i).1.1.1.2.2) ∧
  ∀ y ∈ ((Env.random (laws₇ (D.argued S))).law (scheme₇ (D.argued S)).setup).support, Passed y.1 fun i => (y.2.1 i).1.1.1.1.2.2

end Glaze.Game.Joined.Pinned

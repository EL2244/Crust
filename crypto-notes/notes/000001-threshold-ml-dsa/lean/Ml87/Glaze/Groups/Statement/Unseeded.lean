import Ml87.Glaze.Groups.Statement.Programmed
-- A copy of `Glaze.Joined.Statement.Unseeded` for keys on small groups.
/-! # The joined form on small groups with a dealer that draws directly, up to `2²⁵⁶` calls

The games of `Statement/Secure` and `Statement/Programmed` below the layer of seeds: the protocol with its argument, files and names, on the engine with ideal channels, under the stricter win of `Statement/Refused`. The dealer draws
copies, noises, coefficients, pair keys and the matrix from their distributions and deals until its check passes, so no call makes a solver draw the seeds of a deal and no term pays for a missing deal. The cap on calls is `2²⁵⁶`, past the count at
which the bound reaches 1, and collisions on 384 bits stand as a term of their own. All else that these files and `Statement/Dealt` list stays ideal, `R` is free and work is not counted. -/
noncomputable section
namespace Glaze.Game.Joined.Unseeded
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Joined.OnEngine
variable {Γ : Setting} {S : Session Γ} (n : Numbers) (C : Finset (Party Γ.ρ))

/-- The chance of a forgery, where a command to move the key counts for nothing. -/
def strict {P : Below Γ} (A : Adversary (scheme₇ P) (Forgery (types Γ))) : ℝ :=
  let M := model₇ P n.Qa n.Qs; M.adv (.random (laws₇ P)) C (M.unapproved 0).voided A
/-- The adversary over the board, behind the swap. -/
def lowered (A : Adversary (scheme₇ (argued Γ S)) (Forgery (types Γ))) : Adversary (scheme₂ Γ realTest S) (Forgery (types Γ)) :=
  extracting C n.Qa n.Qs (unnamed C n.Qa n.Qs ((scheme₇ (argued Γ S)).swap.run A))
/-- The same for the draws `D`, beside exact draws. -/
def loweredFrom {D : Draws Γ.R} (A : Adversary (scheme₇ (D.argued S)) (Forgery (types Γ))) : Adversary (scheme₂ Γ realTest S) (Forgery (types Γ)) :=
  extracting C n.Qa n.Qs (D.recast (unnamed C n.Qa n.Qs ((scheme₇ (D.argued S)).swap.run A)))
/-- The bound in print with the term for collisions, where `x` is the sum of the lattice advantages. -/
def wide (x : ℝ) : ℝ := n.inPrint x + 3.1 * (n.total : ℝ) ^ 2 / 2 ^ 384
/-- **On the engine**, for the setting of a list and at most `r` runs of single parties. The solver makes at most `2³⁴ Qa` hash calls beside the total. -/
def OnEngine : Prop := ∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ more,
  let Γ := L.written more
  ∀ r (R : ℝ) Qa Qs q qM C (U : PieceSet ρ) j (A : Adversary (scheme₇ (argued Γ (engine Γ C r))) _), let n := Numbers.proved R Qa Qs q qM
  ((deal ρ).toOuterMeasure {x | Γ.Δ.pass x}).toReal * R = 1 → C ⊆ U.1 → Moves n A → Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → n.total ≤ 2 ^ 256 →
  let n' := n.unnamed.extracted; let A' := lowered n C A; let B := solver n'.delayed C U j (reduce A')
  strict n C A ≤ otherTerms n' A' + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * wide n (hardness U B) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 34 * Qa)
/-- **The same for the programs of the code**, if the starting values of the Newton steps have 21 bits. -/
def WithCode : Prop := ∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ more reciprocal root, Starts reciprocal root →
  let Γ := L.written more
  ∀ r (R : ℝ) Qa Qs q qM C (U : PieceSet ρ) j (A : Adversary (scheme₇ (Draws.argued (Γ := Γ) (coded Γ.line reciprocal root) (engine Γ C r))) _), let n := Numbers.proved R Qa Qs q qM
  ((deal ρ).toOuterMeasure {x | Γ.Δ.pass x}).toReal * R = 1 → C ⊆ U.1 → Moves n A → Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → n.total ≤ 2 ^ 256 →
  let n' := n.unnamed.extracted; let A' := loweredFrom n C A; let B := solver n'.delayed C U j (reduce A')
  strict n C A ≤ nameLoss n + 2⁻¹ ^ 290 + Qa / 2 ^ 204 + 2 ^ (0.58 : ℝ) *
    max (2⁻¹ ^ 192) (otherTerms n' A' + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * wide n (hardness U B)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 34 * Qa)

end Glaze.Game.Joined.Unseeded

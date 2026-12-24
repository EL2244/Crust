import Glaze.Game.Quantum.At228.Statement.Extract
import Glaze.Game.Statement.Seeded

/-! # Glaze with a dealer that reads its draws from seeds, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Statement/Seeded`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and its remarks on the model, on what stays ideal and on cost hold here. -/
noncomputable section
namespace Glaze.Game.At228
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image

/-! ## The dealer -/
variable {ρ : Row} {Γ : Setting}
variable (Γ) (oneKey : Bool) (D : ℕ)
/-- The set-up, with at most `D` deals. -/
def setup₄ : Code₄ Γ.ρ ((types Γ).Pub × (Party Γ.ρ → (scheme₃ Γ).State × SeedList Γ.ρ) × Ideal Γ) := do
  let r ← firstSome ((fun r => if Γ.Δ.pass r.1 then some r else none) <$> dealing Γ.ρ oneKey) D
  let (d, s, _, rho, K) := r.getD (⟨0, 0⟩, 0)
  let A ← ora₄ (.matrix rho); let k : Public := ((rho, A), image A d.secret)
  pure ((k, d.estimate ∅), fun i => (((dealt k d K i, fun _ => none), 0, fun _ => none), handed oneKey s i), {})
/-- Glaze over ideal coins, with this dealer. -/
abbrev scheme₄ := reseeded (scheme₃ Γ) (setup₄ Γ oneKey D)
variable {Γ oneKey D}

/-! ## The reduction -/
variable (C : Finset (Party Γ.ρ))
/-- The adversary of the game with an ideal dealer. -/
def unseeded {α : Type} (A : Adversary (scheme₄ Γ oneKey D) α) : Adversary (scheme₃ Γ) α := fun (pub, st) => do
  let s ← sample (Common.unif _); let κ ← sample (Common.unif _)
  Prod.fst <$> (A (pub, fun i => (st i).map (·, handed oneKey s i))).serve (passing Ora₄.law)
    (written oneKey C pub.1.1 (fun i => (st i).elim ⟨0, 0⟩ (·.1.1.2.2.key)) s κ)

/-! ## The claims -/
variable (n : Numbers) (Qr : ℕ) (A : Adversary (scheme₄ Γ oneKey D) (Forgery (types Γ)))
/-- The chance of a forgery. `aside` answers the oracles of the deal at random, with one table for the dealer and the adversary. -/
def advantage₄ : ℝ := let M : Model (scheme₄ Γ oneKey D) := sameModel (model₃ Γ n.Qa n.Qs Qr)
  (world₃ Γ).Pr (aside Ora₄.law (M.game C (M.unapproved 0) A))
def Counted₄ : Prop := ∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (!·.isOracle) (A x) n.qM
/-- **Seeds cost only their guesses.** -/
def Seeds : Prop := ∀ (Γ : Setting) oneKey D (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (A : Adversary (scheme₄ Γ oneKey D) _),
  Γ.ρ ∈ rows → Γ.Δ.Sound n.R → #C < Γ.ρ.T → Counted₄ n A →
  advantage₄ C n Qr A ≤ advantage₃ C n Qr (unseeded C A) + seedLoss n D Γ.ρ.N ∧ Counted₃ n (unseeded C A)
/-- **The four layers joined.** Forgery against Glaze with this dealer reduces to key-only forgery. -/
def SeededToKeyOnly : Prop :=
  ∀ (Γ : Setting) oneKey D (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j (A : Adversary (scheme₄ Γ oneKey D) _),
  Γ.Fits n → Γ.R.Tame → C ⊆ U.1 → Counted₄ n A → let n' := n.extracted
  advantage₄ C n Qr A ≤ seedLoss n D Γ.ρ.N + proofLoss n Γ.ρ.N + poolLoss n' Qr Γ.ρ.N + n'.realized.bound Γ.ρ.m
    (keyOnly (shownDeal U) (forger n'.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr (unseeded C A)))))
/-- The join, with the claim over an ideal dealer as a hypothesis. -/
def SeededJoin : Prop := WholeToKeyOnly → SeededToKeyOnly

end Glaze.Game.At228

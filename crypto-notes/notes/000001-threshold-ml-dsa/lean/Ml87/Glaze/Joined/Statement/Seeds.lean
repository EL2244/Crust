import Ml87.Glaze.Joined.Statement.Names
-- A copy of `Glaze.Joined.Statement.Seeds` at the constants of ML-DSA-87.
/-! # The joined form: a dealer that reads its draws from seeds

Game 2 of proofs/glaze-joined.md. The dealer, its oracles and the two forms of the deal are those of `Centred/Game/Statement/Seeded`, whose header lists what is
ideal and what differs from the specification. The
reduction draws a whole deal for a call of `whole`, with up to `2^41.9` steps at 17 of 25, and no count sees them. The claim holds for each scheme whose parties start from the dealt key. The own keys of the parties are left out, since the hedge is outside the model. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {O α : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO}

/-- How a scheme starts from the dealt key: the state of a party from its part of the key, this part read back, and the first state of the resource, drawn apart from the key. -/
structure Begins (𝒮 : Scheme (types Γ) O RO) where
  (load : (scheme Γ).State → 𝒮.State) (key : 𝒮.State → Deal Γ.ρ) (first : PMF 𝒮.Shared)
  setup : 𝒮.setup = do let r ← dealing; pure (r.1, fun i => load (r.2 i), ← sample first)
  loads : ∀ s, key (load s) = s.2.2.key
variable (B : Begins 𝒮) (oneKey : Bool) (D : ℕ)
/-- The dealer, with at most `D` deals. If none passes, it hands out the key zero. -/
def Begins.dealer : Code₄ Γ.ρ ((types Γ).Pub × (Party Γ.ρ → 𝒮.State × SeedList Γ.ρ) × 𝒮.Shared) := do
  let r ← firstSome ((fun r => if Γ.Δ.pass r.1 then some r else none) <$> Game.dealing Γ.ρ oneKey) D
  let (d, s, _, rho, K) := r.getD (⟨0, 0⟩, 0)
  let A ← ora₄ (.matrix rho); let k : Public := ((rho, A), image A d.secret)
  pure ((k, d.estimate ∅), fun i => (B.load (dealt k d K i), handed oneKey s i), ← sample B.first)
/-- The scheme with this dealer. -/
abbrev Begins.seeded := reseeded 𝒮 (B.dealer oneKey D)
variable {B oneKey D}
/-- The adversary of the game with an ideal dealer. It makes up the seeds of the corrupt parties and writes the oracles where these seeds lead. -/
def unseeded (C : Finset (Party Γ.ρ)) (A : Adversary (B.seeded oneKey D) α) : Adversary 𝒮 α := fun (pub, st) => do
  let s ← sample (Common.unif _); let κ ← sample (Common.unif _)
  Prod.fst <$> (A (pub, fun i => (st i).map (·, handed oneKey s i))).serve (Game.passing (setup := B.dealer oneKey D) Ora₄.law)
    (written oneKey C pub.1.1 (fun i => (st i).elim ⟨0, 0⟩ B.key) s κ)
/-- The chance of a forgery in the model `M`, where `E` answers the oracles of the scheme and those of the deal are answered at random. -/
def seededAdvantage (M : Model 𝒮) (E : Env O RO) (C : Finset (Party Γ.ρ)) (A : Adversary (B.seeded oneKey D) (Forgery (types Γ))) : ℝ :=
  let M' : Model (B.seeded oneKey D) := sameModel M; E.Pr (aside Ora₄.law (M'.game C (M'.unapproved 0) A))
/-- A call meets a hidden seed or key of one of the deals, whose mean number is at most `R`, or no deal passes. -/
def seedLoss (n : Numbers) (D N : ℕ) : ℝ := n.R * (n.q + D * 2 ^ (N + 2)) / 2 ^ 256 + (1 - 1 / n.R) ^ D
/-- **Seeds cost only their guesses.** -/
def Seeds : Prop := ∀ (Γ : Setting) (O : Type) (RO : O → Type) (𝒮 : Scheme (types Γ) O RO) (B : Begins 𝒮) oneKey D (M : Model 𝒮) E C (n : Numbers) (A : Adversary (B.seeded oneKey D) _),
  Γ.ρ ∈ keys → Γ.Sound n.R → #C < Γ.ρ.T → Moves n A →
  seededAdvantage M E C A ≤ M.adv E C (M.unapproved 0) (unseeded C A) + seedLoss n D Γ.ρ.N ∧ Moves n (unseeded C A)

end Glaze.Game.Joined

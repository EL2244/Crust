import Moulin.Proof.Majority.Link.Net
open Common
noncomputable section
namespace Moulin.Engine.Maj.Full
open Classical Finset Moulin.Engine.Maj.Dig
variable {G : Setup} {F : Face G} {It Pad Share Long σ α : Type}

inductive Later (G : Setup) (It : Type)
  | net (r : ℕ) (j : Party G) (x : It) | relay (r : ℕ) (j : Party G) (L : List It) | turn (c : ℕ) (x : It)
abbrev Sighted (G : Setup) (It : Type) := (ℕ → Party G → List It) × List (Party G × ℕ × List It)
structure Side (F : Face G) (It Pad Share Long σ : Type) where
  (Shown : Type) (free : F.Q → Bool) (step : Later G It → F.Q) (shown : ∀ y, F.R (step y) → Option Shown)
  (look : F.Q) (seen : F.R look → Sighted G It) (rid : Piece → F.W)
  (said : Shown → List ℕ) (padded : Shown → Bool) (near : ℕ → It → It) (wave : It → Option (List ℕ × Bytes))
  (listed : It → Party G → List ℕ) (len : Task G → ℕ) (made : List (Task G) → ℕ → List It → ℕ) (ring : ℕ → ℕ) (key : ℕ → Bytes)
  (regate : Finset (Party G) → Pairs G (Pad × Share) → σ → F.T × σ)
  (pads : σ → ℕ → List It → Option (Pairs G Long)) (repad : ℕ → List It → Party G → Pairs G Long → σ → Shown × σ)
end Moulin.Engine.Maj.Full

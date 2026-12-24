import Ml87.Glaze.MoulinUnaided.Statement.EngineShared
import Ml87.Glaze.Moulin.Proof.Engine.ReductionsSpec
-- A part of `MoulinUnaided.Statement.EngineShared`, with no constant changed.
/-! # The engine's bound under a naming of matrices

This is a step of the proof of `Game.OnWire.ToCoins` and of its form for generated keys, and no claim reads it. -/
open _root_.Common Common.Coin Moulin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
open _root_.Common (Layer Game Nothing)
variable {G : Setup} {F : Face G} {α : Type} (ν : Naming G)

/-- In each task the signers have names of their own, each corrupt signer has a name with a trapdoor, `i₀` has none, and
the names of the corrupt signers lie in one set of the cover, which has at most 127 names. This ranges over every task, so names by index serve only if no first
honest party has an index that a corrupt party has. -/
def Naming.Ok : Prop := (∀ B ∈ ν.cover, #B ≤ 127) ∧ ∀ t : Engine.Task G, t.Ok → Set.InjOn (ν.name t) t.old ∧
  (∀ c ∈ t.old ∩ G.C, ν.name t c ∈ ν.N.C) ∧ (∀ h ∈ (honest t.old).head?, ν.name t h ∉ ν.N.C) ∧
  ∃ B ∈ ν.cover, ∀ c ∈ t.old ∩ G.C, ν.name t c ∈ B
variable (ρ : Rules G) (K : After F α)
/-- The real game. -/
def game : Game (F.I × Crs ν.N) (Move.Reply (F := F)) α :=
  under ν ρ K (fun _ => crs) (fun s => pure (s, real ρ)) fun _ => True
def Realizes : Prop := ∀ (G : Setup) (F : Face G) (α : Type) (ν : Naming G) (K : After F α) (ρ : Rules G) A, G.Ok → ν.Ok → ρ.Ok →
  K.IdealRules ρ.lay → (game ν ρ K).chance A ≤
    trapdoorTerms ν ρ K A + soundnessError ρ.nb + factor ρ.nb * (hidingTerms ν ρ K A + K.ideal.chance ((simulator ν ρ).run A))
end MoulinUnaided.Engine.Shared

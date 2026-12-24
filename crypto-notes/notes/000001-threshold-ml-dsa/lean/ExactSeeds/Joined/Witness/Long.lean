import ExactSeeds.Joined.Statement.WholeLong
/-! # Long streams: the premises can be met -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Function Common Suite
open SeedEngine.Keyed (Parts expanded)

/-- **Each function has a form with long streams.** With one part for each label and the identity as both generators, all labels of
seeds are long, and the function of the protocol is any given one. -/
theorem long_met {Γ : Profile} {G : Shares.Engine Γ} {S : Suite Γ G} (Y : S.Keyring) (P : SeedEngine.Setup.Setting)
    (F : P.Dg → Y.keying.Fn) : ∃ L : Y.Long P 1, L.F = F ∧ ∀ z i, (L.batch (L.π.part z i) ↔ Y.OfBatch z) ∧
      (L.run (L.π.part z i) ↔ Y.OfRun z) ∧ L.π.count z = 1 := by
  let π : Parts (P.Dg × Y.keying.Label) fun z => Y.keying.Ans z.2 :=
    { B := P.Dg × Y.keying.Label, Z := fun z => Y.keying.Ans z.2, count := fun _ => 1, part := fun z _ => z
      apart := fun ⟨_, _⟩ ⟨_, _⟩ e => by cases e; congr 1; exact Subsingleton.elim _ _
      join := fun _ => Equiv.funUnique _ _ }
  exact ⟨{ π := π, Y₀ := π.Z, Y₁ := π.Z, F₀ := fun k z => F z.1 k z.2, first := fun _ => id, second := fun _ => id
           batch := Y.OfBatch, run := Y.OfRun, parts := fun _ _ => ⟨id, id⟩, count := fun _ _ => le_rfl
           plain := fun _ => ⟨fun _ => PMF.map_id _, fun _ => PMF.map_id _⟩ }, rfl, fun _ _ => ⟨Iff.rfl, Iff.rfl, rfl⟩⟩
end ExactSeeds.Joined.Witness

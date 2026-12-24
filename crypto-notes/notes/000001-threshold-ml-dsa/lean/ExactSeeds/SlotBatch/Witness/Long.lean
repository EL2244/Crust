import ExactSeeds.SlotBatch.Statement.WholeLong
/-! # Long streams on slots: the premises can be met -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness
open Classical Function Common Suite
open SeedEngine.Keyed (Parts expanded)

/-- **Each function has a form with long streams.** With one part for each label and the identity as all three generators, all labels of
seeds and of covers are long, and the function of the protocol is any given one. -/
theorem long_met {Γ : Profile} {G : SlotRuns.Engine Γ} {S : Suite Γ G} (Y : S.Keyring) (P : SeedEngine.Setup.Setting)
    (F : P.Dg → Y.keying.Fn) : ∃ L : Y.Long P 1, L.F = F ∧ ∀ z i, (L.batch (L.π.part z i) ↔ Y.OfBatch z) ∧
      (L.run (L.π.part z i) ↔ Y.OfRun z) ∧ (L.cover (L.π.part z i) ↔ Y.OfCover z) ∧ L.π.count z = 1 := by
  let π : Parts (P.Dg × Y.keying.Label) fun z => Y.keying.Ans z.2 :=
    { B := P.Dg × Y.keying.Label, Z := fun z => Y.keying.Ans z.2, count := fun _ => 1, part := fun z _ => z
      apart := fun ⟨_, _⟩ ⟨_, _⟩ e => by cases e; congr 1; exact Subsingleton.elim _ _
      join := fun _ => Equiv.funUnique _ _ }
  exact ⟨{ π := π, Y₀ := π.Z, Y₁ := π.Z, Y₂ := π.Z, F₀ := fun k z => F z.1 k z.2, first := fun _ => id, second := fun _ => id
           third := fun _ => id, batch := Y.OfBatch, run := Y.OfRun, cover := Y.OfCover, parts := fun _ _ => ⟨id, id, id⟩
           count := fun _ _ => le_rfl, plain := fun _ => ⟨fun _ => PMF.map_id _, fun _ => PMF.map_id _, fun _ => PMF.map_id _⟩ },
    rfl, fun _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl, rfl⟩⟩
end ExactSeeds.SlotBatch.Joined.Witness

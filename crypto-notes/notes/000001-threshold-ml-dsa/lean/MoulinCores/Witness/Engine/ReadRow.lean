import MoulinCores.Witness.Engine.Deployed
import MoulinCores.Witness.Engine.ReadRings
import MoulinCores.Witness.Engine.ReadTail

/-! # A deployment on the row 17 of 25 that leaves out rings and reads its coins from the stream alone -/
noncomputable section
namespace MoulinCores.Run.Reading
open Common Finset Function Classical SeedEngine Frame

theorem part_fair {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] :
    (unif (γ × α × β)).map (·.2.1) = unif α ∧ (unif (γ × α × β)).map (·.2.2) = unif β := by
  constructor <;> exact ext_mean fun _ => by simp [mean_unif_prod]
variable {p : Profile} in
/-- The readings that take coins and expansions from the stream. -/
def fromStream (F : Frame p) : Readings (retail F (F.Coins × F.Expansion)) := ⟨fun _ _ a => a.2.1, fun _ _ a => a.2.2⟩
theorem fromStream_fair {p : Profile} (F : Frame p) : (fromStream F).Fair := fun _ _ =>
  ⟨fun _ => by convert (part_fair (α := F.Coins) (β := F.Expansion) (γ := F.Coins)).1 using 2 <;> rfl,
    fun _ => by convert (part_fair (α := F.Coins) (β := F.Expansion) (γ := F.Expansion)).2 using 2 <;> rfl⟩

/-- **Both changes together.** On the row 17 of 25 beside 8, with batches of up to 128, some deployment in bounds never reads the tuple in an answer of
the hash, and its batches of kits test two rings. The proof takes one that reads no reply. -/
theorem streamed_row : ∃ (F : Frame Witness.seventeen) (D : F.Deployment), F.most = 128 ∧ F.rings.Ok (bits 252) ∧ D.Ok (Common.q ^ 11) ∧ ∀ o,
    (∀ r u u' t, (D.plan o).coins r (u, t) = (D.plan o).coins r (u', t)) ∧ (∀ b u u' t, (D.plan o).expand b (u, t) = (D.plan o).expand b (u', t)) ∧
    (o.program = .kits → (D.plan o).rings = some {.two, .more true}) := by
  obtain ⟨F, most, rings, -, all⟩ := Run.Witness.deployed_row
  obtain ⟨plan, ok⟩ := all fun _ _ _ => none
  obtain ⟨ok, named⟩ := least_rings _ _ ok
  obtain ⟨ok, -, z⟩ := carried_ok F _ _ ok _ _ (fromStream_fair F)
  exact ⟨retail F (F.Coins × F.Expansion), _, most, rings, ok, fun o => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun h => (z o).2.2.trans ((named (order o)).1 h)⟩⟩

end MoulinCores.Run.Reading

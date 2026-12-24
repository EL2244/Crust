import MoulinMajority.Witness.PackedControls.GameSpec
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game
variable {G : Setup}

theorem showingC_true (t : Task G) (i : Party G) (r : Broadcast G) (n : ℕ) (l : List SlotRelation) (o : PartyState G) :
    showingC t i true r n l o = covered t i r n l o := rfl
theorem checkG_true (t : Task G) (i : Party G) (l : List SlotRelation) (l' : List OpenedRelation) : checkG t i true l l' = check t i l l' := rfl

theorem engineG_true (t : Task G) (i : Party G) : engineG t i true true = engine t i := by
  simp only [engineG, engine, showingC_true, checkG_true]
  rfl

theorem same : Same := fun _ P t i => by simp only [memberG, Plan.party, engineG_true]; rfl
end MoulinMajority.Packed.Ablation.Game

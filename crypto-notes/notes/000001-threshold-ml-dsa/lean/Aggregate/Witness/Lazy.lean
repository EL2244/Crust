import Aggregate.Main
/-! Controls for tables on demand: the premises hold for the lattice digests, and a read is what a test needs. -/
noncomputable section
namespace Aggregate.Witness
open Classical Common Form Lazy

/-- The lattice digests have the form of one secret with coins for each place. -/
theorem pointwise (Place : Type) [Fintype Place] : (streams Place).Lawful ∧ ∀ p, (family p Place).Lawful :=
  ⟨Lazy.Proof.streams_lawful Digest.Main.moduleAgrees, fun _ => Lazy.Proof.family_lawful⟩

/-- Against entries that are always false, one read gives the advantage 1/2, and a test with no read has none. An
adversary that reads one entry and submits one pair meets the counts. -/
theorem oneRead : Lazy.gap (fun (_ _ : Unit) => false) ((· = true) <$> call (R := fun _ : Unit => Bool) ()) = 1 / 2 ∧
    (∀ v : Prop, Lazy.gap (I := Unit) (fun (_ _ : Unit) => false) (pure v) = 0) ∧
    ∀ X b (addr : Bytes → Bool) S (π : S.Pf), Reader.Reads (F := shownForm X b addr S) (U := 1)
      (fun o => o.1.map fun e => addr e.1) (fun _ _ => .ask (.inl (.inr true)) fun _ => .ret (([([], [])], 0), π)) 1 1 := by
  refine ⟨?_, fun v => ?_, fun _ _ _ _ _ _ _ => ⟨⟨le_rfl, fun _ => trivial⟩, fun _ => le_rfl⟩⟩
  · simp [Lazy.gap, onDemand, chance_eq, aside, keeps, Prog.via, ind]
  · simp [Lazy.gap, onDemand, chance_eq, aside]
end Aggregate.Witness

import MoulinCores.Witness.Engine.Deployed
import MoulinCores.Statement.Engine.Specified

/-! # Strings of rounds can hold each reply with each list of private replies -/
noncomputable section
namespace MoulinCores.Run.Bytewise
open Common Finset Function Classical SeedEngine Run.Frame
open SeedEngine.Specified (Intake)

/-- **An honest string exists.** Let numbers name the strings. Then some way to read replies and some way to take strings give, for each message and each list
of private replies, a string from which a party takes this list and reads this message. The string that it hashes depends on the message alone.
Own lists are sent back here. -/
theorem intake_met {p : Profile} (F : Frame p) (e : F.Str ≃ ℕ) : ∃ read : F.Outline → ℕ → F.Str → Option F.Reply, ∀ plan C C',
    ∃ (I : Intake (F.setting C C')) (common : (F.setting C C').Msg → F.Str), ∀ m l, ∃ s, ∀ P j r sent,
      I.split P j r s = l ∧ I.fill P j r sent s = common m ∧ (Deployment.rules C C' ⟨plan, read⟩).read P r (common m) = some m := by
  obtain ⟨read, h⟩ := Witness.deployed_reads F e
  refine ⟨read, fun plan C C' => ?_⟩
  obtain ⟨write, hw⟩ := h plan C C'
  obtain ⟨g, hg⟩ : ∃ g : ℕ → (F.setting C C').Msg × List ((x : F.Spot) × (F.kind x.sort).V), Surjective g := exists_surjective_nat _
  refine ⟨⟨fun _ _ _ s => (g (e s)).2, fun _ _ _ _ s => write (g (e s)).1⟩, write, fun m l => ?_⟩
  obtain ⟨n, hn⟩ := hg (m, l)
  exact ⟨e.symm n, fun P j r _ => ⟨by simp only [e.apply_symm_apply, hn], by simp only [e.apply_symm_apply, hn], hw P r m⟩⟩

end MoulinCores.Run.Bytewise

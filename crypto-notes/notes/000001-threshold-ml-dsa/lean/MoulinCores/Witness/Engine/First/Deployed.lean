import MoulinCores.Witness.Engine.First.Row
import MoulinCores.Witness.Engine.Deployed

/-! # One deployment with tags -/
noncomputable section
namespace MoulinCores.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame MoulinCores.Witness
attribute [-instance] Slots.primeQ
/-- All premises of `First.DeployedBound` hold together on the row 13 of 25 beside 12. -/
theorem deployed_first : Tagged.chains.Serve (Tagged.row Tagged.chains.dev) ⟨2 ^ 67, 2 ^ 65⟩ ∧
    ∃ F : Frame (Tagged.row Tagged.chains.dev), F.most = 128 ∧ F.tagged ∧ (∀ c, (univ : Finset _) ⊆ F.preparers c) ∧
    Wire.First.Ok F.rings (fun _ => univ) (bits 252) ∧ ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (Common.q ^ 11) := by
  have room := Tagged.roomy Tagged.chains.dev
  obtain ⟨e⟩ : Nonempty ((resize (Tagged.frame Tagged.chains.dev) 13 9000).Row ↪ _ × _) :=
    Embedding.nonempty_of_card_le (Plain.card_rows.trans (room.pairs.trans_eq (Fintype.card_prod _ _).symm))
  have small : Common.q ^ 11 ≤ 2 ^ 260 := le_trans (by norm_num) (pow_le (m := 253) (by norm_num))
  obtain ⟨C', hC⟩ : ∃ C' : Finset (Tagged.row Tagged.chains.dev).Party, #C' = (Tagged.row Tagged.chains.dev).f :=
    ⟨_, (Deploy.widen_spec (C := ∅) (by decide) (Nat.zero_le _)).2⟩
  have s := Tagged.setting_ok Tagged.chains.dev 13 9000 (C := ∅) (C' := ⟨C', hC⟩) (empty_subset _)
  have z := Tagged.sized Tagged.chains.dev 13 9000 ∅ ⟨C', hC⟩
  refine ⟨first_row.2.1, resize (Tagged.frame Tagged.chains.dev) 13 9000, rfl, rfl, fun _ => Subset.rfl, Tagged.rings_ok _ _ _, fun read =>
    ⟨Plain.plan e (fun _ => none, fun _ _ => default), Tagged.met.2, Tagged.frame_ok _ _ _, ⟨s.one, by decide⟩,
    ⟨s.field, s.char, s.order, s.free ()⟩, fun o _ => Plain.plan_ok (Tagged.frame_ok _ _ _) room e _ o nofun, by norm_num, fun c => ?_⟩⟩
  rcases c with _ | _ | b
  · exact le_of_le_of_eq small z.1.two.symm
  · exact (SeedEngine.Witness.residues_galoisField Common.q 11).ge
  · exact le_of_le_of_eq small (z.2 b).symm

end MoulinCores.Run.Witness

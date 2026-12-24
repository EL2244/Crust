import Refine.Frazil.Witness.Options.Adders
import Refine.Frazil.Witness.Options.Rests
/-! # States under the sealed form and the levers -/
noncomputable section
namespace Refine.Frazil.Honest.Witness
open Aeneas Aeneas.Std Script

theorem optionsMet_holds : OptionsMet := fun W aes => by
  obtain ⟨X, hX⟩ := Frazil.Witness.real_met W aes
  obtain ⟨sh, k, P, e, -, -, -, -, fit, rfl, -, -, me, serves, group, -⟩ := party_met hX pulled_loose ⟨rfl, rfl, by unfold SeedEngine.Valid; decide⟩
  obtain ⟨m, b, y, rest⟩ := rest_met P.signer e me
  refine ⟨X, hX, guarded, named, pulled, robust, ⟨guarded_loose, rfl, rfl⟩, ⟨named_loose, ⟨_, rfl⟩, rfl⟩, ⟨pulled_loose, pulls⟩, ⟨robust_loose, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩, ⟨_, m, b, y, fit.signer, e, rest⟩, board_met hX group e serves,
    ⟨Adders.run, Adders.layout, Adders.order, ⟨vec [], vec [], vec [], vec [], vec [], vec []⟩, ⟨vec []⟩, ⟨vec []⟩, 0#u64⟩, Adders.run, Adders.met⟩
  · have taken : Taken guarded := ⟨rfl, rfl, by unfold SeedEngine.Valid; decide⟩
    exact ⟨salt_met hX guarded_loose taken nofun, keygen_met hX guarded_loose taken (fun c => absurd c.2 (by decide)) nofun rfl⟩
  · have taken : Taken named := ⟨rfl, rfl, by unfold SeedEngine.Valid; decide⟩
    exact ⟨salt_met hX named_loose taken nofun, keygen_met hX named_loose taken (fun c => absurd c.1 (by unfold Folds; decide)) nofun rfl⟩

end Refine.Frazil.Honest.Witness

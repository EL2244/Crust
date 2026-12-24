import Refine.Serac.Proof.Terms.SecondEarly
import Refine.Serac.Proof.Terms.Release
/-! # The messages of the second kind are the model's -/
noncomputable section
namespace Refine.Serac.Terms.Proof
open Aeneas.Std Rust serac Refine.SeedEngine Classical Finset
open Refine.NunatakCores (block deg slotE slotOf bar)
open Refine.SeedEngine.Batch (listed)
open Refine.Serac.Terms.Second
open Common (Bytes Vec scale)
open Refine.Mldsa (read)
open _root_.SeedEngine (signed)
open _root_.MoulinCores (Name View Place)
open _root_.MoulinCores.Wire (Table Setting Last Tested Label Rings)
open _root_.MoulinCores.Run (ownSend ownTerm)

theorem second_holds : Second.Sends := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ ha hκ hs =>
  ⟨second_top h hs, fun μ v point hm => ⟨fun s rest => second_stage h hs μ v point hm s rest,
    fun _ _ _ hv hr hk => second_release h ha hs hv hm hr hk hκ.one⟩⟩

end Refine.Serac.Terms.Proof

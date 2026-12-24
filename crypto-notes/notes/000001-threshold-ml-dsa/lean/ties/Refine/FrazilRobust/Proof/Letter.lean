import Refine.FrazilRobust.Proof.Letter.Write
namespace Refine.FrazilRobust.Proof
theorem readers_holds : Readers := readers
theorem letters_holds : Letters := fun W =>
  ⟨fun k => by simp [answered_eq], fun b => ⟨open_spec W b, fun n _ => split_spec W b n⟩, seal_spec W, join_spec W⟩
theorem rereads_holds : Rereads := ⟨split_join, fun l h n c k s => by rw [openUp, parts_seal l 256 h n k s]; simpa using c⟩
end Refine.FrazilRobust.Proof

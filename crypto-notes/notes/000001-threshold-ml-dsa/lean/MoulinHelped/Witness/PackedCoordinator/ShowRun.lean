import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.PostPlan
import MoulinHelped.Witness.Runs.ReadyAll
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Show
open Classical Finset MoulinHelped Moulin.Proof Shared.Games
variable {G : Setup} {t : Task G}

def dig17 (t : Task G) (γ : ℕ → Broadcast G) : Transcript G := ⟨t, ((List.range 17).map fun e => γ (e + 1)).reverse⟩

theorem dig17_reply (γ : ℕ → Broadcast G) (h0 : γ 0 = γ 1) {e : ℕ} (he : e ≤ 17) : (dig17 t γ).reply e = γ e := by
  simp only [Transcript.reply, dig17, List.reverse_reverse, List.getD_eq_getElem?_getD]
  rcases Nat.eq_zero_or_pos e with rfl | h
  · rw [h0]; simp
  · rw [List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some, Nat.sub_add_cancel h]

end MoulinHelped.Packed.CoordinatorWitness.Show

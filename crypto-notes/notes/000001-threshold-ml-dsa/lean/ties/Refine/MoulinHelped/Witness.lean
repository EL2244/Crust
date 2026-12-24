import Refine.MoulinHelped.Proof.Decode.All
import Refine.MoulinHelped.Statement.Game
import Refine.MoulinHelped.Witness.Party
import MoulinHelped.Model.CleanBound
open Refine.Helped MoulinHelped.Clean
namespace Refine.MoulinHelped
open _root_.MoulinHelped Refine.Helped Refine.Helped.Plan

/-- A setup and a scheme meet the premises of the bounds together, with room for one move. No party is corrupt, and the scheme hides nothing. -/
def GameMet : Prop := ∃ (G : Setup) (k : Kit G), k.Ok ∧ Laid G ∧ Sized k.K ∧ Helped.Reach G 1 ∧ Sizes G (2 * 1) ∧ 256 ≤ k.m ∧ 0 < G.maxKeys
theorem gameMet : GameMet :=
  ⟨Witness.parties, ⟨Witness.scheme, id, 256⟩, ⟨Witness.laid.1, fun j => (Witness.laid.point_le (Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩)).2,
    fun _ => rfl, fun _ _ => List.length_replicate⟩, Witness.laid, Witness.sized, by simp [Helped.Reach], by simp [Sizes], le_rfl, Nat.one_pos⟩
/-- The premises of the claims can be met, and runs of the decoder and the selector give known verdicts. -/
theorem met : PartyMet ∧ GameMet ∧ JudgeMet ∧ PlanMet ∧ SilentMet ∧ UnlinkedMet ∧ WideMet ∧ PackedMet := ⟨partyMet, gameMet, selector_met⟩
end Refine.MoulinHelped

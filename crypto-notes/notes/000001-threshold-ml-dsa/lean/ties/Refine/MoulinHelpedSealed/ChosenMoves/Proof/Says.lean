import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Transfer
import Refine.MoulinHelpedSealed.Keys.Proof.Says
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Forks.Proof
/-! # The code gives the words of the game, and few forks lie within the budget -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Refine.Helped (Tables)
open scoped ENNReal
variable {G : Setup} {α : Type} {K : MoulinHelped.Kem}

theorem says_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) : Says := fun G α X e e' seed hedge spare A S hT => by
  intro pk state
  let u : (z : Spare G) → Spare.Ans G z := fun | .inl x => e x | .inr x => e' x
  obtain ⟨At, Mv, l₁, l₂, all⟩ := parts_at us mk mv hT u seed hedge spare
  rw [Keys.outer_avg, Keys.outer_avg, lift_eq, show spared X e e' = tab X u from funext fun z => by rcases z with _ | _ | _ | _ <;> rfl]
  refine le_of_eq_of_le (congrArg (fun u => avg (lawWith _ (A u) _) _) (funext fun i => ?_))
    (simulates (At := At) (Mv := Mv) wp l₁ l₂ (fun i n k m => (all i n k m).1) (fun i n k m => (all i n k m).2) _ (fun y => ?_) (fun a c t => ?_)
      (fun a w c h => ?_) _ _ ⟨⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun i m => ?_⟩, ?_, rfl, rfl, rfl, fun i => ⟨rfl, .nil, fun _ => .none⟩, fun _ => rfl⟩)
  · dsimp only; split_ifs <;> rfl
  · split_ifs <;> simp
  · exact (if_pos (.inr t)).ge
  · split_ifs with v v'
    · exact le_rfl
    · exact (v' (.inl (v.elim (fun b => by rw [h.sound] at b; cases b) fun m => h.log ▸ m))).elim
    all_goals exact zero_le
  · simpa [Log.Corrupt] using m
  · simp [seen, asRead, RealKem.plain, List.map_map, Function.comp_def]

theorem chance_le (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) (r) (hT : Suits G K) {win : Goal (layered (wire K G)) α} (hw : Reads win) (A) :
    chance K r win A ≤ reach K win ((lift K G α).run A) := upper_le K r _ _ fun d u => play_le (X := tablesOf K r d) (win := win) wp us mk mv hT hw A u
theorem borne_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) : Borne := fun G K r e e' hT few =>
  have b := Making.borne_holds G K e e' hT.laid.ok few
  ⟨fun A => (chance_le wp us mk mv r hT (reads_log fun f w => Stored w f.1 ∧ ¬ Excused w f.1 f.2.1 ∧ Forked w e e' ∧ Capped w) A).trans (b.1 _),
    fun A => (chance_le wp us mk mv r hT (reads_found fun w => Forked w e e' ∧ Capped w) A).trans (b.2 _)⟩
end Refine.MoulinHelpedSealed.ChosenMoves

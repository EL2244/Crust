import Refine.MoulinSealedBound.Moves.Proof.Transfer
import Refine.MoulinSealedBound.Keys.Proof.Says
import MoulinMajority.Sealed.OnBytes.Moves.Forks.Proof
/-! # The code gives the words of the game, and few forks lie within the budget -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open Refine.Moulin (Tables)
open scoped ENNReal
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem}

theorem says_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) : Says := fun G α T X e e' seed hedge spare A S hT => by
  intro pk state
  let u : (z : Spare G) → Spare.Ans G z := fun | .inl x => e x | .inr x => e' x
  choose At l₁ h₁ using fun i => mk G (at' T X u seed hedge spare i) hT
  choose Mv l₂ h₃ using fun i => mv G (at' T X u seed hedge spare i) hT
  have all (i) (k) (m : k ∈ [0, 1, 3]) : (at' T X u seed hedge spare i).Opens (At i) (Mv i) k ∧ (at' T X u seed hedge spare i).Feeds (At i) (Mv i) k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    exacts [us G _ hT _ _ (l₁ i) (l₂ i), h₁ i _ (l₂ i), h₃ i _ (l₁ i)]
  rw [Keys.outer_avg, Keys.outer_avg, lift_eq, show spared X e e' = tab X u from funext fun z => by rcases z with _ | _ | _ | _ <;> rfl]
  refine le_of_eq_of_le (congrArg (fun u => avg (lawWith _ (A u) _) _) (funext fun i => ?_))
    (simulates (At := At) (Mv := Mv) wp l₁ l₂ (fun i k m => (all i k m).1) (fun i k m => (all i k m).2) _ (fun y => ?_) (fun a c t => ?_)
      (fun a w c h => ?_) _ _ ⟨⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun i m => ?_⟩, ?_, rfl, rfl, rfl, fun i => ⟨rfl, .nil, fun _ => .none⟩⟩)
  · dsimp only; split_ifs <;> rfl
  · split_ifs <;> simp
  · exact (if_pos (.inr t)).ge
  · split_ifs with v v'
    · exact le_rfl
    · exact (v' (.inl (v.elim (fun b => by rw [h.sound] at b; cases b) fun m => h.log ▸ m))).elim
    all_goals exact zero_le
  · simpa [Log.Corrupt] using m
  · simp [seen, asRead, RealKem.plain, List.map_map, Function.comp_def]

theorem chance_le (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) (r) (hT : Suits T G K) {win : Goal (layered (wire G)) α} (hw : Reads win) (A) :
    chance T K r win A ≤ reach T K win ((lift T K G α).run A) := upper_le K r _ _ fun _ u => play_le wp us mk mv hT hw A u
theorem borne_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) : Borne := fun G T K r e hT few =>
  have b := Making.borne_holds G T K e hT.laid.ok few
  ⟨fun A => (chance_le wp us mk mv r hT (reads_log fun f w => Stored w f.1 ∧ ¬ ExcusedHere w f.1 f.2.1 ∧ Forked w e ∧ Capped w) A).trans (b.2.1 _),
    fun A => (chance_le wp us mk mv r hT (reads_found fun w => Forked w e ∧ Capped w) A).trans (b.2.2 _)⟩
end Refine.MoulinSealedBound.Moves

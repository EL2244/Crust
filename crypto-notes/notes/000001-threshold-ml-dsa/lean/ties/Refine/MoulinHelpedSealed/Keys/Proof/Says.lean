import Refine.MoulinHelpedSealed.Keys.Proof.Forks
/-! # The code gives the words of the game, and few forks lie within the budget -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Keys
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.Keys MoulinHelped.Sealed.OnBytes.Keys.Making
open Refine.Helped (Tables)
open scoped ENNReal
variable {G : Setup} {α : Type} {T : Site} {K : MoulinHelped.Kem}

theorem outer_avg {β : Type} (p : PMF β) (S : Set β) : p.toOuterMeasure S = avg p fun b => if b ∈ S then 1 else 0 := by
  rw [PMF.toOuterMeasure_apply, avg]; exact tsum_congr fun b => by by_cases c : b ∈ S <;> simp [c]
theorem says_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) : Says := fun G α T X e e' seed hedge spare A S hT => by
  intro pk state
  let u : (z : Spare G) → Spare.Ans G z := fun | .inl x => e x | .inr x => e' x
  choose At _ hO hF using fun i => mk G (at' T X u seed hedge spare i) hT
  have hU (i) := us G (at' T X u seed hedge spare i) hT (At i)
  rw [outer_avg, outer_avg, lift_eq, show spared X e e' = tab X u from funext fun z => by rcases z with (_ | _ | _) | _ <;> rfl]
  refine le_of_eq_of_le (congrArg (fun u => avg (lawWith _ (A u) _) _) (funext fun i => ?_))
    (simulates (At := At) wp (fun i k => by cases k; exacts [(hU i).1, hO i]) (fun i k => by cases k; exacts [(hU i).2, hF i]) _ (fun y => ?_) (fun a c t => ?_)
      (fun a w c h => ?_) _ _ ⟨⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun i m => ?_⟩, ?_, rfl, rfl, rfl, fun i => ⟨rfl, .nil, rfl, fun _ => .none⟩⟩)
  · dsimp only; split_ifs <;> rfl
  · split_ifs <;> simp
  · exact (if_pos (.inr t)).ge
  · split_ifs with v v'
    · exact le_rfl
    · exact (v' (.inl (v.elim (fun b => by rw [h.sound] at b; cases b) fun m => h.log ▸ m))).elim
    all_goals exact zero_le
  · simpa [Log.Corrupt] using m
  · simp [seen, asRead, RealKem.plain, List.map_map, Function.comp_def]

theorem chance_le (wp : WishPart) (us : UsingPart) (mk : MakingPart) (r) (hT : Suits T G K) {win : Goal (layered (T.wire (G := G))) α} (hw : Reads win) (A) :
    chance T K r win A ≤ reach T K win ((lift T K G α).run A) := upper_le K r _ _ fun _ u => play_le wp us mk hT hw A u
theorem borne_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) : Borne := fun G T K r e e' hT few => by
  refine ⟨fun A => (chance_le wp us mk r hT (reads_log fun f w => Stored w f.1 ∧ ¬ Excused w f.1 f.2.1 ∧ Forked w e e' ∧ Capped w) A).trans
      (reach_rises hT.laid.ok (fun f c s => ?_) _),
    fun A => (chance_le wp us mk r hT (reads_found fun w => Forked w e e' ∧ Capped w) A).trans (reach_rises hT.laid.ok (fun f c s => ?_) _)⟩
  · exact ⟨(layered T.wire).verify c.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2, Stored c.log f.1 ∧ ¬ Excused c.log f.1 f.2.1 ∧ Forked c.log e e' ∧ Capped c.log,
      Stored c.log f.1 ∧ ¬ Excused c.log f.1 f.2.1 ∧ Budget c.log ∧ Capped c.log, rfl, rfl, fun v => ⟨v.1, v.2.1, budget_of hT.laid.ok few s v.2.2.1, v.2.2.2⟩⟩
  · exact ⟨found f c, Forked c.log e e' ∧ Capped c.log, Budget c.log ∧ Capped c.log, rfl, rfl, fun v => ⟨budget_of hT.laid.ok few s v.1, v.2⟩⟩
end Refine.MoulinHelpedSealed.Keys

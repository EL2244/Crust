-- Counterpart under static corruption: `MoulinMajority.Proof.FlowStMember`.
import MoulinMajority.Adaptive.Static.Proof.FlowStCheck
import MoulinMajority.Adaptive.Static.Proof.FlowStShows
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {P : Plan} {t : Task G} {i : Party G}
attribute [local simp] PartySteps.st_fly_after_cons PartySteps.st_done_after PartySteps.st_fail_after PartySteps.st_after_nil PartySteps.stShape_fly' PartySteps.stShape_fail' PartySteps.stShape_done'

theorem st_engine_eq : P.engine t i = exchange { echo := t.parties, body := fun o =>
      { sum := o.padded t i 3 P.signs fun n => P.eval t i o (cell false n) ^ 2, toCoordinator := P.roundingMessage t i o } } >>= fun y =>
    require (P.Squared t y.1) >>= fun _ =>
    P.openings t i (P.program (signsOf y.1.sum) (candidateOf t y.1)) P.start (squares P y.1) 4
      (fun o => if t.attempts = 0 then {} else P.audit t i o y.1) >>= fun z => P.closing t i z.1 y.1 z.2.1 z.2.2 := rfl

theorem st_engine_shape (γ : List (Got G)) :
    ((P.engine t i).after γ).stShape = (P.engineStage t γ).map (Sum.map (P.sentAt t i (γ.length + 3)) id) := by
  rw [st_engine_eq]
  rcases γ with _ | ⟨g, γ⟩
  · rfl
  simp only [st_flight_bind, PartySteps.st_fly_after_cons, st_require_bind, Plan.engineStage]
  by_cases hs : P.Squared t g.1
  · simp only [if_pos hs]
    obtain ⟨h1, h2, h3⟩ := shows_after (P := P) (t := t) (i := i) (f := fun z => P.closing t i z.1 g.1 z.2.1 z.2.2)
      (P.program (signsOf g.1.sum) (candidateOf t g.1)) P.start (squares P g.1) 4 (fun o => if t.attempts = 0 then {} else P.audit t i o g.1) γ
    rcases e : reach (P.program (signsOf g.1.sum) (candidateOf t g.1)) P.start (squares P g.1) γ with _ | ⟨⟨out, seen, γ'⟩⟩ | ⟨⟨c, cur, s⟩⟩
    · rw [h1 e]; rfl
    · rw [h3 out seen γ' e, closing_after]
      have := reach_length e
      simp only [List.length_cons]
      congr 3; omega
    · obtain ⟨k, hk⟩ := h2 c cur s e
      rw [hk]
      simp only [PartySteps.stShape, Option.map_some, Sum.map_inl, List.length_cons]
      rw [show 4 + γ.length = γ.length + 1 + 3 by omega]
      congr 2
      simp only [showSent, Plan.sentAt]
      congr 1; funext o
      rcases γ with _ | ⟨g', γ⟩ <;> by_cases ht : t.attempts = 0 <;> simp [ht]
  · simp only [if_neg hs, PartySteps.st_fail_after]; rfl

theorem st_member_shape (hk : t.slots = 0) (γ : List (Got G)) :
    ((P.party t i).after γ).stShape = (P.stage t γ).map (Sum.map (P.sentAt t i (γ.length + 1)) id) := by
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, γ⟩⟩
  · rfl
  · simp only [Plan.party, st_flight_bind, PartySteps.st_fly_after_cons, hk, ne_eq, not_true, if_false]; rfl
  simp only [Plan.party, st_flight_bind, PartySteps.st_fly_after_cons, Plan.stage, hk, ne_eq, not_true, if_false]
  by_cases hn : t.receivers = ∅
  · simp only [if_pos hn, st_engine_shape, List.length_cons]
  · simp only [if_neg hn]
    rcases γ with _ | ⟨g, γ⟩
    · rfl
    · simp only [st_flight_bind, PartySteps.st_fly_after_cons, st_pure_bind, PartySteps.st_done_after, reduceCtorEq, if_false]; rfl
end MoulinMajority.Adaptive

-- Counterpart under static corruption: `MoulinMajority.Proof.Redraw.Shape`.
import MoulinMajority.Adaptive.Static.Proof.FlowStage
import MoulinMajority.Adaptive.Static.Proof.Redraw.ShapeCheck
import MoulinMajority.Adaptive.Static.Proof.Redraw.ShapeWalk
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup}
namespace Shape

theorem past_gots (d : Transcript G) : d.past.reverse = d.gots.map (·.1) := by
  simp only [Transcript.gots, List.map_map]; exact (List.map_id _).symm
theorem lead_honest {X : Scene G} (hG : G.Ok) (hE : X.Ended) : X.h ∈ X.d.task.honest :=
  have h := mem_sdiff.1 (leads_mem hG hE.ok hE.leads).1
  mem_sdiff.2 ⟨mem_union_left _ h.1, h.2⟩
def firsts (P : Plan) : List (List (Affine × Affine) × Affine) := (List.range P.signs).map fun n => ([(cell false n, cell false n)], 0)
theorem products_squares (P : Plan) (r : Broadcast G) : products (squares P r) = P.signs := by
  simp [products, squares, Function.comp_def]
theorem body_squares {y : Course} {P : Plan} {d : Transcript G} {j : Party G} {o o' : PartyState G} (h : y.Agree P d j o o')
    (h0 : y.flights[0]? = some (firsts P)) (hl : y.flights.length ≤ 21) (hw : P.signs ≤ 2 ^ 21) (n : ℕ) :
    (P.sentAt d.task j n .squares).body o = (P.sentAt d.task j n .squares).body o' := by
  have lt : 0 < y.flights.length := (List.getElem?_eq_some_iff.1 h0).1
  simp only [Plan.sentAt, h.field]
  rw [padded_of hw _ _ (h.sums 3 (by omega))] <;>
    exact fun k hk => by
      rw [Course.term, if_neg (by omega), if_neg (by omega), List.getD_eq_getElem?_getD, h0]
      simp [firsts, hk, onPoints, read, Plan.eval, sq]
      rfl
end Shape
open MoulinMajority.Adaptive.Shape

theorem shapes : Shapes := by
  intro G X hG hE hnew
  have F := hE.fits
  have done := (member_done F.plain).1 (hE.ends _ (lead_honest hG hE)).1
  have hp := past_gots X.d
  generalize hγ : X.d.gots = γ at done hp
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g, γ⟩⟩⟩
  · simp [Plan.stage] at done
  · simp [Plan.stage] at done
  · simp [Plan.stage, hnew, Plan.engineStage] at done
  have r3 : X.d.reply 3 = g.1 := by simp [Transcript.reply, hp]
  simp only [Plan.stage, if_pos hnew, Plan.engineStage] at done
  by_cases sq : X.P.Squared X.d.task g.1
  swap
  · simp [sq] at done
  rw [if_pos sq] at done
  rcases hr : reach (X.P.program (signsOf g.1.sum) (candidateOf X.d.task g.1)) X.P.start (squares X.P g.1) γ with _ | ⟨out, seen, γ'⟩ | ⟨c, cur, s⟩
  · simp [hr] at done
  swap
  · simp [hr] at done
  simp only [hr] at done
  obtain ⟨r₀, τ₂, r₁, τ₄, r₂, far, hκ, stages⟩ := check_done done
  obtain ⟨⟨w1, w1'⟩, w2, w3, w4, w5, w6⟩ := reach_within (F.within g.1.sum g.1) hr
  have tk := reach_take hr
  generalize flightsOf (X.P.program (signsOf g.1.sum) (candidateOf X.d.task g.1)) X.P.start γ = fl at w2 w3 tk
  have hl : (firsts X.P :: fl).length ≤ 21 := by simp only [List.length_cons]; omega
  refine ⟨⟨out, seen, firsts X.P :: fl, r₀, τ₂, r₁, τ₄, r₂⟩, ⟨γ'.map (·.1), ?_⟩, by rw [hκ]; rfl, fun j o x k => by rw [hκ, r3]; rfl,
    r3 ▸ sq.2, far, ⟨hl, fun l hl c hc => ?_⟩, fun c hc => ?_, ?_, w1, r3 ▸ w1', fun j _ o o' A s hs => ?_⟩
  · have len : 3 ≤ X.d.past.length := by rw [← List.length_reverse, hp]; simp
    have e := walk_reach (X.P.program (signsOf g.1.sum) (candidateOf X.d.task g.1)) X.P.start (squares X.P g.1) γ
    rw [hr] at e
    simp only [Plan.trace, if_pos len, r3, hp, List.map_cons, List.drop_succ_cons, List.drop_zero]
    exact e
  · rcases List.mem_cons.1 hl with rfl | hl
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hc
      exact ⟨_, w4 _ (List.mem_map.2 ⟨n, hn, rfl⟩)⟩
    · exact (w3 l hl).2 c hc
  · rcases w5 c hc with e | e
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 e
      have lt : n < X.P.top false := by have := List.mem_range.1 hn; simp only [Plan.top]; simp; omega
      exact ⟨below_zero _, fun z hz => by rw [List.mem_singleton.1 hz]; exact ⟨below_cell lt, below_cell lt⟩⟩
    · exact e
  · rw [products_squares] at w6
    have := F.counts.2.1
    show products seen ≤ _
    omega
  rw [hγ] at hs
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hs
  obtain ⟨hn', hk⟩ := PartySteps.sent_get.1 hn
  obtain ⟨σ, hσ, rfl⟩ := (member_fly F.plain).1 hk
  rw [List.length_take, min_eq_left hn']
  rcases n with _ | _ | _ | m
  · cases hσ; rfl
  · cases hσ
    simp only [Plan.sentAt]
    exact congrArg (fun z => ({ deal := z } : Message G)) (funext A.entry)
  · simp only [List.take_succ_cons, List.take_zero, Plan.stage, if_pos hnew, Plan.engineStage] at hσ
    cases hσ
    exact body_squares A rfl hl F.counts.1 _
  simp only [List.take_succ_cons, Plan.stage, if_pos hnew, Plan.engineStage, if_pos sq] at hσ
  obtain ⟨t1, t2⟩ := tk m
  by_cases hm : m < fl.length
  · obtain ⟨c, cur, s', e, e'⟩ := t1 hm
    simp only [e] at hσ
    cases hσ
    have hw := (w3 _ (List.mem_of_getElem? e')).1
    have hs := padded_flight (n := m + 1 + 1 + 1 + 1) A (l := bare c cur) e' hl hw
    simp only [Plan.sentAt]
    rw [hs]
    split_ifs with b
    · rw [← r3, A.audit b.2]
    · rfl
  · simp only [t2 (not_lt.1 hm)] at hσ
    rcases stages _ σ hσ with rfl | ⟨e, rfl⟩ | rfl | ⟨e, rfl⟩ | rfl | rfl | ⟨e, κ', rfl⟩
    · exact body_c1 A _
    · exact body_c2 A F.sized hl (by simp only [List.length_cons]; omega)
    · exact body_c3 A _ seen r₀ τ₂
    · exact body_c4 A F.sized hl (by simp only [List.length_cons]; omega)
    · exact body_c5 A _ seen r₀ τ₂ r₁ τ₄
    · exact body_c6 A _
    · rfl
end MoulinMajority.Adaptive

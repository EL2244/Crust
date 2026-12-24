import MoulinMajority.Adaptive.Counted.Proof.HistoryBase
/-! # The runs after the commit point, as a fall leaves them -/
open Common Cost Moulin Moulin.Proof
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Fall
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup}

/-- The run ends if it belongs to j. -/
def stopped (j : Party G) (a : OnlineRun G) : OnlineRun G := if a.party = j then { a with wait := none, result := none } else a
theorem halt_made (G : Setup) : Made 64 fun c => ∀ E β (a : OnlineRun G) w, lateRun β a w →
    Ev E w { a with wait := none, result := none } (lateRun β) c 64 :=
  ⟨_, fun E β a w h => by
    have H := ev_id (E := E) h
    exact (ev_running (x := { a with wait := none, result := none }) h.1.1 (by simp) (inferInstance : Ev E w a.party _ _ _)
      (inferInstance : Ev E w a.transcript _ _ _) (inferInstance : Ev E w a.own _ _ _) (inferInstance : Ev E w a.log.head? _ _ _) evNone
      (evEnd.as fun _ e => ⟨e, by simp⟩)).le (by decide), Sized.out.trans (by decide +kernel)⟩
theorem stopped_made (G : Setup) : Made (2 ^ 9) fun c => ∀ E β [Fair G] (l : List (OnlineRun G)) (j : Party G) w, lates β l w →
    l.length < 2 ^ 300 → Ev E (pair (code j) w) (l.map (stopped j)) (lates β) c ((l.countP (·.party = j) + 1) * 2 ^ 11) :=
  ⟨_, fun E β _ l j w ⟨adds, h₀, h₁, h₂, h₃, h₄, h₅⟩ lt => by
    have keeps (a : OnlineRun G) : placeOf (stopped j a) = placeOf a ∧ lastStep (stopped j a) = lastStep a ∧ (stopped j a).party = a.party := by
      unfold stopped; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
    have hj : Ev E (pair (code j) w) j seat .fst 1 := ⟨_, _, rfl, ⟨rfl, seat_size j⟩, le_rfl⟩
    have T := ev_touch (r := maybe (lateRun β)) (f := fun i => (l.map (stopped j))[i]?.map (less adds))
      ((table.get ((ev_part 5).holds h₅) hj).as fun _ g => g.le (numbers_length (i := inferInstance) ..).le) ((ev_part 1).holds .start) fun i e u q =>
        (table.get ((ev_part 1).holds h₁).inRound (ev_snd q)).comp (c' := .pair (.num 1) (.comp (halt_made G).code .snd)) (m' := 69) fun y g => by
          obtain ⟨a, (o : l[i]? = _), rfl⟩ := mem_numbers.1 e
          simp only [List.getElem?_map, o, Option.map_some, stopped, if_true] at g ⊢
          exact ((⟨_, _, rfl, g.2, le_rfl⟩ : Ev E y _ (lateRun β) .snd 1).comp ((halt_made G).spec E β _)).tag 1 fun _ p => ⟨rfl, p⟩
    have := Nat.size_le.2 ((List.countP_le_length (p := fun a => decide (a.party = j))).trans_lt lt)
    refine (ev_six (ev_part 0) T (ev_part 2) (ev_part 3) (ev_part 4) (ev_part 5) ?_).le (by nlinarith)
    rintro _ t _ _ _ _ rfl g rfl rfl rfl rfl
    refine ⟨adds, h₀.trans (by simp), g.table fun i e => ?_, ?_, h₃, fun i => ?_, ?_⟩
    · have := h₁ i
      cases q : l[i]? <;> simp only [List.getElem?_map, q, Option.map_some, Option.map_none] at this ⊢
      · exact this
      · rwa [stopped, if_neg fun o => e (.inr (mem_numbers.2 ⟨_, q, o⟩))]
    · exact indexed.congr placeOf (by simp [keeps]) h₂
    · have := h₄ i
      cases q : l[i]? <;> simp only [List.getElem?_map, q, Option.map_some, Option.map_none, Option.elim, keeps] at this ⊢ <;> exact this
    · exact indexed.congr Run.party (by simp [keeps]) h₅,
  Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.Fall

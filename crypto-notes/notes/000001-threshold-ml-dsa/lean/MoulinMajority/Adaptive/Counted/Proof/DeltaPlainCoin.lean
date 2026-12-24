import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyCheckStep
import MoulinMajority.Adaptive.Counted.Proof.Code.GameRel
import MoulinMajority.Adaptive.Model.Solver
import MoulinMajority.Adaptive.Static.Proof.FlowStage
/-! # The replies of a transcript and the challenges that they open -/
open Cost Moulin MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Plain
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Adaptive.Code.Early
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v w : Val} {c c' : Code} {m m' n β : ℕ}

abbrev got (β : ℕ) : _root_.Cost.Rep (Got G) := _root_.Cost.both (common β) (sparse 0 vals)
theorem gots_made : Made 300 fun g => ∀ (G : Setup) E β (d : Transcript G) w, digest β d w → Ev E w d.gots (many (got β) 44) g (2 ^ 13) := by
  apply Exists.intro; refine ⟨fun G E β d w h => ?_, ?_⟩
  · have := (ev_id (E := E) h).place (y := d.past) (r' := many (common β) 44) 1 fun _ u => u.2.1
    have := fun z : Held (common (G := G) β) => (ev_snd (E := E) (v := w) z.ok).place (y := z.a.list) (r' := sparse 0 vals) 2
      fun _ ⟨_, _, _, _, _, _, _, _, _, e, u⟩ => e ▸ u.2.2.1
    have h1 := seekAs E w (d.past.reverse.map fun r => (r, r.list)) (many (got β) 44)
    exact h1.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem coin_made : Made 18000 fun g => ∀ (G : Setup) E β (t : Task G) (x : Got G) u₁ u₂, view t u₁ → got β x u₂ →
    Ev E (pair u₁ u₂) ((t.coinOf x).getD 0) broad g (50 * 2 ^ 40) := by
  apply Exists.intro; refine ⟨fun G E β t x u₁ u₂ p q => ?_, ?_⟩
  · have := p.fair
    have : Has view t u₁ := ⟨p⟩
    have : Has (got β) x u₂ := ⟨q⟩
    have : _root_.Cost.Sub (seatOf t) cnt := ⟨fun _ _ u => sized_le (by decide) u.1⟩
    have h0 := seekAs E (pair u₁ u₂) ((t.dealers.toFinset.sort (· ≤ ·)).map fun a => ((a, G.point a), x.2 a)) (many (_root_.Cost.both node cellsT) 128)
    have h1 := ev_quick (n := 2 ^ 22) ((dealers_subset t).trans p.ok.1)
      (by have := (dealers_card p.fair.ok p.ok).1; have := dealers_ge p.fair.ok p.ok; omega)
      (fun a _ => let ⟨_, _, _, u, _⟩ := q.2; (u a).2) h0 (seek E _ t.f) le_rfl
    exact (h1.caseOption (fun o => (o.map fun c : ℕ → Vals => wide (c 0)).getD 0) (Ev.blank (r := broad) (x := 0))
      fun z => seek E _ (wide (z.a 0))).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
/-- A plain run that has passed its commit point has square openings, ends its program, and has five more replies. -/
theorem course_of {d : Transcript G} {i κ} (hk : d.task.slots = 0) (hn : d.task.receivers = ∅)
    (h : (d.task.plan.party d.task i).after d.gots = .done κ) : ∃ g₁ g₂ g γ out seen g₄ g₅ g₆ g₇ g₈ γ', d.gots = g₁ :: g₂ :: g :: γ ∧
      d.reply 3 = g.1 ∧ Squared d.task g.1 ∧ Adaptive.reach (d.task.plan.program (signsOf g.1.sum) (candidateOf d.task g.1)) d.task.plan.start
        (squares d.task.plan g.1) γ = some (.inl (out, seen, g₄ :: g₅ :: g₆ :: g₇ :: g₈ :: γ')) := by
  have done := (member_done hk).1 h
  have hp : d.past.reverse = d.gots.map (·.1) := by simp [Transcript.gots, Function.comp_def]
  generalize d.gots = γ at done hp
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g, γ⟩⟩⟩ <;> simp only [Plan.stage, hn, Plan.engineStage, if_true] at done <;> try cases done
  split_ifs at done with sq
  split at done <;> try cases done
  obtain ⟨g₄, g₅, g₆, g₇, g₈, g₉, γ', rfl, -⟩ := checkStage_inr done
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, by simp [Transcript.reply, hp], sq, ‹_›⟩
end MoulinMajority.Adaptive.Code.Plain

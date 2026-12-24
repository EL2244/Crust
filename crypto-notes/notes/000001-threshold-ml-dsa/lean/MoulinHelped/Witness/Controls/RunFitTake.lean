import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinHelped.Proof.FlowBase
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.PostPlan
import MoulinHelped.Witness.Controls.RunFitDefs
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem take_go (a : PrepRun G3) (tags : List (Tag G3)) (apart : Party G3 → Prop) (r : Broadcast G3) (p : Private G3)
    {k : Broadcast G3 → (Party G3 → MoulinMajority.Vals) → PreCommit G3 (PrepResult G3)} {s : Outgoing G3 (PartyState G3)} {b : Message G3}
    (hw : a.wait = some k) (hl : a.log.head? = some (s, b)) (hsp : s.spread = false) (hbad : p.spoiled = ∅)
    (hap : ∀ j, ¬ apart j) (hls : s.lists → r.list a.party = b.entry a.party)
    (htag : ∀ j ∈ s.echo.erase a.party, ∃ τ ∈ tags, τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = r.list j) :
    a.take tags apart r p = some (.inr (k r r.list)) := by
  have hf : ((s.echo.erase a.party).filter fun j => j ∈ p.spoiled ∨ j ∉ G3.corrupt ∧ (apart j ∨ ∀ τ ∈ tags,
      ¬ (τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = r.list j))) = ∅ := by
    refine Finset.filter_false_of_mem fun j hj => ?_
    obtain ⟨τ, hτ, h1, h2, h3⟩ := htag j hj
    intro h
    rcases h with h | ⟨-, h | h⟩
    · rw [hbad] at h; exact Finset.notMem_empty _ h
    · exact hap j h
    · exact h τ hτ ⟨h1, h2, h3⟩
  have hq : ¬ (s.lists = true ∧ r.list a.party ≠ b.entry a.party) := fun h => h.2 (hls h.1)
  simp only [Run.take, hw, hl, hsp, Bool.false_eq_true, if_false, bind, pure, Option.bind]
  rw [if_neg hq, hf]
  rfl
end MoulinHelped.Ablation.Game.Fit

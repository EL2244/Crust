import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinHelped.Proof.Packed.Base
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup} {H O Q : Type} {R : Q → Type} {β : Type}

theorem take_ok (a : Run G H O Q R β) (tags : List (Tag G)) (apart : Party G → Prop) (r : Broadcast G) (p : Private G)
    {k : Broadcast G → (Party G → MoulinMajority.Vals) → PartySteps G O Q R β} {m : Outgoing G O} {b : Message G} (hw : a.wait = some k)
    (hl : a.log.head? = some (m, b)) (hs : m.spread = false) (hT2 : m.lists → r.list a.party = b.entry a.party)
    (hbad : p.spoiled = ∅) (hT4 : ∀ j ∈ m.echo.erase a.party, j ∉ G.corrupt →
      ¬ apart j ∧ ∃ τ ∈ tags, τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = r.list j) :
    a.take tags apart r p = some (.inr (k r r.list)) := by
  have hf : ((m.echo.erase a.party).filter fun j => j ∈ p.spoiled ∨ j ∉ G.corrupt ∧ (apart j ∨
      ∀ τ ∈ tags, ¬ (τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = r.list j))) = ∅ := by
    rw [filter_eq_empty_iff]
    intro j hj h
    rcases h with h | ⟨hc, h⟩
    · simp [hbad] at h
    · obtain ⟨h1, τ, hτ, h2⟩ := hT4 j hj hc
      rcases h with h | h
      · exact h1 h
      · exact h τ hτ h2
  simp only [Run.take, hw, hl, Option.bind_eq_bind]
  dsimp only [Option.bind]
  simp only [hs, Bool.false_eq_true, if_false]
  rw [if_neg (fun h => h.2 (hT2 h.1)), hf]
  rfl
end MoulinHelped.Witness

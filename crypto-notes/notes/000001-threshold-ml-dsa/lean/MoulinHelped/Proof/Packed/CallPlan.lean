import MoulinHelped.Proof.LinkPureField
import MoulinHelped.Proof.Packed.CallStage
open MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking
variable {G : Setup}

def Batch (t : Task G) : Prop := t.Ok ∧ t matches .batch ..
def ListsFit : Prop := ∀ (G : Setup) (t : Task G) j γ s f, G.Ok → Batch t → j ∈ t.parties → (t.plan.party t j).after (heardOf γ) = .send s f → s.lists →
  ∃ F ∈ t.rounds.getD γ.length [], Pure.Lists F ∧ j ∈ F.senders t ∧ ∀ o, MoulinMajority.cut (Form.span (F.entry t j)) ((s.body o).entry j) = (s.body o).entry j
def Filled (t : Task G) (i : Party G) (n : ℕ) (b : Bool) (j : Party G) (e : ℕ) : Prop := if t.slots = 0 then 2 ≤ n else j = i ∧ e < place t b (n + 1)
structure Near' (t : Task G) (i : Party G) (n : ℕ) (o o' : PartyState G) : Prop where
  keys : ∀ j ∈ t.partners i, ∀ u ≠ Use.online, (o.streams j).1 u = (o'.streams j).1 u ∧ (o.streams j).2 u = (o'.streams j).2 u
  handed : ∀ b j e, Filled t i n b j e → o.received b j e = o'.received b j e
  dith : 2 ≤ n → ∀ c < t.candidates, i ∈ t.rounders → o.dither c = o'.dither c
def Blind : Prop := ∀ (G : Setup) (t : Task G) i γ s f o o', G.Ok → Batch t → i ∈ t.parties → (t.plan.party t i).after (heardOf γ) = .send s f →
  Near' t i γ.length o o' → s.body o = s.body o'
def lockAt (t : Task G) : ℕ := if t.slots = 0 then 16 else 17
def wordAt (t : Task G) : ℕ := if t.slots = 0 then 4 else 7
structure Flows (t : Task G) : Prop where
  same : ∀ i j γ s f, (t.plan.party t i).after (heardOf γ) = .send s f → ∃ s' f', (t.plan.party t j).after (heardOf γ) = .send s' f'
  fly : ∀ i γ s f, (t.plan.party t i).after (heardOf γ) = .send s f → s.spread = false ∧ γ.length ≤ lockAt t ∧
    (s.step matches .commit ↔ γ.length = lockAt t) ∧ (t.slots = 0 → γ.length = 1 → ∀ o, (s.body o).entry = 0)
  lock : ∀ γ, γ.length = lockAt t → ∃ κ : PrepResult G, ∀ j s f, (t.plan.party t j).after (heardOf γ) = .send s f →
    s.lists = false ∧ (∀ τ, κ.revealed τ ≠ none → τ < t.attempts) ∧ (j ∈ t.holders → ∀ r, f r r.list = .done κ)
  done : ∀ i γ κ, (t.plan.party t i).after (heardOf γ) = .done κ → lockAt t < γ.length
  fail : ∀ i γ, (t.plan.party t i).after (heardOf γ) = .fail → 3 ≤ γ.length
def Staged : Prop := ∀ (G : Setup) (t : Task G), G.Ok → Batch t → Flows t
end MoulinHelped.ByteBlame.Road

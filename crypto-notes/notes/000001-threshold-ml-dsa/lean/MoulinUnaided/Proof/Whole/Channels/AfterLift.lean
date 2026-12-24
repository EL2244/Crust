import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Whole.Commit.Check
noncomputable section
namespace MoulinUnaided.Whole.CheckLayer
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (β : Reading G) {s : State G} {r : ℕ} {j : Party G} {u : Run G}

theorem up_up (y : Item G) : up (-β) (up β y) = y := by cases y <;> simp [up, valued]
theorem up_up' (y : Item G) : up β (up (-β) y) = y := by cases y <;> simp [up, valued]
theorem up_zero (y : Item G) : up 0 y = y := by cases y <;> simp [up, valued]
theorem ups_ups (L : Seen G) : (L.map (up β)).map (up (-β)) = L := by simp [Function.comp_def, up_up]
theorem ups_ups' (L : Seen G) : (L.map (up (-β))).map (up β) = L := by simp [Function.comp_def, up_up']
theorem ups_zero (L : Seen G) : L.map (up 0) = L := by simp [show up (0 : Reading G) = id from funext up_zero]
theorem ups_inj : Injective (List.map (up β)) := LeftInverse.injective (ups_ups β)
theorem upTag_inj : Injective (upTag β) := fun a b e => by
  simp only [upTag, Prod.mk.injEq] at e
  exact Prod.ext e.1 (Prod.ext e.2.1 (Prod.ext (ups_inj β e.2.2.1) e.2.2.2))
def Agrees (s : State G) (r : ℕ) (j : Party G) (u : Run G) (y : Item G) : Prop := ∀ l yq, y = .opens l yq →
  ∃ c L, (s.place r j).seen = .coms c :: L ∧ (∀ i ∈ u.parties ∩ G.C, l i = valued β c i) ∧
    ∀ y c k, (s.place r j).stage = .opens y c k → c = l
end MoulinUnaided.Whole.CheckLayer

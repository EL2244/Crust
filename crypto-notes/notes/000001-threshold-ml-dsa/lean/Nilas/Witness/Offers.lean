import Nilas.Statement.Game
/-! # Nilas's game takes each Offer -/
noncomputable section
namespace Nilas.Witness
open Common

/-- In each state an uncorrupted party makes an Offer on each fit list that holds its key, whoever else is corrupt and however many runs exist. -/
def OffersTaken : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) a (g : State P I) p k (L : Committee I.PK) i, g.keys[p]? = some k →
  p ∉ g.corrupt → L.Ok → L.t = P.T → L.key i = some k.1 → Leaves (fun y => (∃ x, y.1 = .ok x) ∧ y.2.next = g.next + 1) (host P I a (.offer p L i) g)

theorem offersTaken : OffersTaken := fun P I a g p k L i hk hp h1 h2 h3 => by
  simp only [host, hk]
  rw [if_pos ⟨hp, h1, h2, h3⟩]
  intro s op
  show Leaves _ (Prog.bind (lift P I (offer P a p L i s op)) _)
  generalize lift P I (offer P a p L i s op) = c
  induction c with
  | ret x => exact ⟨⟨_, rfl⟩, rfl⟩
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
end Nilas.Witness

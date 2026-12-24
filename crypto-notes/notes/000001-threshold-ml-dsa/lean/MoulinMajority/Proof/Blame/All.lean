import MoulinMajority.Proof.AlgShift
import MoulinMajority.Proof.Blame.Join
import MoulinMajority.Proof.EndAll
import MoulinMajority.Proof.Programs.All
import MoulinMajority.Proof.Selection.All
import MoulinMajority.Proof.Soundness.All
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
theorem names_of (stops : CheckSound) (ends : Ends) (whole : KeyConsistent) (planned : Planned) (sure : SelectionSound) : NoHonestBlamed := fun G B n ok =>
  odds_le stops ends whole planned ok B n _ fun g ⟨⟨key, p, l, missed⟩, z⟩ hr kept good told => by
    obtain ⟨-, lived, h⟩ := beside_rule ok (planned G ok) B n g hr kept good told
    obtain ⟨h1, h2⟩ := sure G key.committee G.corrupt _ p ok (by rw [inter_comm]; exact (ok.2 _).2.1)
      (lived.life .start fun x hx => (h x hx).2.grow (subset_univ _))
    rintro (⟨i, hi, e⟩ | ⟨e, he, d⟩ | ⟨y, hy, e⟩)
    exacts [e (h1 i hi), h2 e he d, e (h y hy).2]
theorem lasts_of (stops : CheckSound) (ends : Ends) (whole : KeyConsistent) (planned : Planned) (bounded : SelectionBound) : FailedSetsBounded := fun G B n ok =>
  odds_le stops ends whole planned ok B n _ fun g ⟨⟨key, p, l, missed⟩, z⟩ hr kept good told => by
    obtain ⟨ne, lived, h⟩ := beside_rule ok (planned G ok) B n g hr kept good told
    rintro ⟨few, bad⟩
    have big : G.threshold key.committee ≤ #(G.members key.committee) := ((ok.2 key.committee).2.2.resolve_left ne.ne_empty).2.1
    obtain ⟨-, h1, h2⟩ := bounded G key.committee (G.corrupt ∩ G.members key.committee) ((G.corrupt ∪ missed) ∩ G.members key.committee) _ p ok ne
      (inter_subset_inter subset_union_left (Subset.refl _)) inter_subset_right (by rw [inter_comm]; exact (ok.2 _).2.1)
      (by omega) (lived.life .start fun x hx => (h x hx).2.on (h x hx).1)
    rcases bad with e | ⟨z, e⟩
    · rw [zero_add] at h2; exact absurd h2 (not_le.2 e)
    · have := h1 z; rw [e] at this; cases this
theorem names (whole : KeyConsistent) : NoHonestBlamed := names_of (stops keeps shifts) ends whole planned sure
theorem lasts (whole : KeyConsistent) : FailedSetsBounded := lasts_of (stops keeps shifts) ends whole planned bounded
end MoulinMajority

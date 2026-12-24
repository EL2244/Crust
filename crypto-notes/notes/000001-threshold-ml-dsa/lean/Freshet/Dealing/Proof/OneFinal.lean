import Freshet.Dealing.Statement.OneFinal
import Freshet.Dealing.Proof.Agree
/-! # Two sets of `N - 2f` honest parties meet -/
namespace Freshet.Dealing
open Common Finset

theorem oneFinal : OneFinal := by
  intro G hG same s a pk pk' M M' once hv h h'
  by_contra ne
  have sub : ∀ pk M, s.finalizers a pk M ⊆ G.Cᶜ := fun _ _ l hl => mem_compl.2 (mem_filter.1 hl).2.1
  have apart : Disjoint (s.finalizers a pk M) (s.finalizers a pk' M') := disjoint_left.2 fun l h1 h2 => by
    obtain ⟨-, hl, κ, v, -, -, -, -, e2⟩ := mem_filter.1 h1
    obtain ⟨-, -, κ', v', -, -, -, -, e4⟩ := mem_filter.1 h2
    exact ne (once l hl κ κ' v v' M M' hv e2 e4)
  have c := card_le_card (union_subset (sub pk M) (sub pk' M'))
  rw [card_union_of_disjoint apart, card_compl, Fintype.card_fin, hG.2.2.1] at c
  have := hG.three
  omega
end Freshet.Dealing

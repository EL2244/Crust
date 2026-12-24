import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.Rounds
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.Labels
import MoulinMajority.Sealed.OnBytes.Proof.NodesRounds
/-! # The numbers of the parties of a task differ, and lists by place hold each party -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves
open Classical Finset Function Common
variable {G : Setup} {t : Task G} {s : Finset (Party G)} {j : Party G}

theorem mem_placed : j ∈ placed t s ↔ j ∈ s := by
  simp only [placed, List.mem_append, mem_sort, mem_sdiff, mem_inter]; tauto
theorem length_placed : (placed t s).length = #s := by
  rw [placed, List.length_append, length_sort, length_sort, card_sdiff_add_card_inter]
theorem placed_batch (h : t.receivers = ∅) : placed t s = s.sort (· ≤ ·) := by simp [placed, h]
theorem tagging_sub {d} : tagging t d ⊆ everyone t := by
  cases t with
  | reshare => unfold tagging; dsimp only; split_ifs; exacts [subset_union_right, Subset.refl _]
  | keygen ρ => rw [tagging_keygen, everyone_keygen]
  | batch S key K =>
    refine Subset.trans ?_ subset_union_left
    unfold tagging taggers; dsimp only; split_ifs
    exacts [signers_sub, Subset.refl _]
theorem number_injOn (hG : G.Ok) (ok : t.Ok) : Set.InjOn (number t.receivers) (everyone t : Finset _) := by
  have one (ρ) : Set.InjOn G.point (G.members ρ : Finset _) := (hG.2 ρ).1.injOn
  intro a ma b mb e
  have ra := hG.1 a; have rb := hG.1 b
  unfold number at e
  have old {x} (m : x ∈ everyone t) (n : x ∉ t.receivers) : x ∈ G.members t.committee := ok.1 ((mem_union.1 m).resolve_right n)
  by_cases u : a ∈ t.receivers <;> by_cases v : b ∈ t.receivers <;> simp only [u, v, if_true, if_false] at e
  · cases t with
    | reshare S key ρ => exact one ρ u v (by omega)
    | _ => cases u
  · omega
  · omega
  · exact one _ (old ma u) (old mb v) (by omega)
end MoulinMajority.Sealed.OnBytes.ChosenMoves

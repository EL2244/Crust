import MoulinMajority.Sealed.Adaptive.Moves.Proof.Rounds
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Labels
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.NodesRounds
/-! # The numbers of the parties of a task differ, and lists by place hold each party -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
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
theorem number_injOn' (hG : G.Fit) : Set.InjOn (number t.receivers) (G.members t.committee ∪ t.receivers : Finset _) := by
  have one (ρ) : Set.InjOn G.point (G.members ρ : Finset _) := (hG.2 ρ).1.injOn
  intro a ma b mb e
  have ra := hG.1 a; have rb := hG.1 b
  unfold number at e
  have old {x} (m : x ∈ G.members t.committee ∪ t.receivers) (n : x ∉ t.receivers) : x ∈ G.members t.committee := (mem_union.1 m).resolve_right n
  by_cases u : a ∈ t.receivers <;> by_cases v : b ∈ t.receivers <;> simp only [u, v, if_true, if_false] at e
  · cases t with
    | reshare S key ρ => exact one ρ u v (by omega)
    | _ => cases u
  · omega
  · omega
  · exact one _ (old ma u) (old mb v) (by omega)
theorem everyone_sub (ok : t.Ok) : everyone t ⊆ G.members t.committee ∪ t.receivers := union_subset_union_left ok.1
theorem number_injOn (hG : G.Fit) (ok : t.Ok) : Set.InjOn (number t.receivers) (everyone t : Finset _) := (number_injOn' hG).mono (everyone_sub ok)
/-- Numbers that label a pair with a party of the task keep the other end among the members of its committees. -/
theorem Proper.inside {h : Option (Handle G)} {a b : Party G} (p : Proper h t.receivers a b) (ma : a ∈ G.members t.committee ∪ t.receivers)
    (hb : h.isSome → b ∈ G.members t.committee ∪ t.receivers) : b ∈ G.members t.committee ∪ t.receivers := by
  obtain ⟨c, x, -⟩ | ⟨-, -, -, u, v, -⟩ := p
  · refine mem_union.2 ((mem_union.1 ma).imp (fun m => ?_) x.1)
    simp only [Setup.members, mem_filter, mem_univ, true_and] at m ⊢; exact c ▸ m
  · exact hb (Option.isSome_of_mem v)
/-- Within one task, labels name their pair. -/
theorem nums_inside (hG : G.Fit) {h h' : Option (Handle G)} {a b a' b' : Party G} (U : Finset (Party G)) (eU : U = G.members t.committee ∪ t.receivers)
    (x : a ∈ U ∧ (h.isSome → b ∈ U) ∨ b ∈ U ∧ (h.isSome → a ∈ U)) (x' : a' ∈ U ∧ (h'.isSome → b' ∈ U) ∨ b' ∈ U ∧ (h'.isSome → a' ∈ U))
    (e : nums h t.receivers a b = nums h' t.receivers a' b') : (a, b) = (a', b') := by
  subst eU
  have both {h : Option (Handle G)} {a b} (p : Proper h t.receivers a b)
      (x : a ∈ G.members t.committee ∪ t.receivers ∧ (h.isSome → b ∈ G.members t.committee ∪ t.receivers) ∨
        b ∈ G.members t.committee ∪ t.receivers ∧ (h.isSome → a ∈ G.members t.committee ∪ t.receivers)) : a ∈ G.members t.committee ∪ t.receivers ∧ b ∈ G.members t.committee ∪ t.receivers :=
    Or.elim x (fun x => ⟨x.1, p.inside x.1 x.2⟩) fun x => ⟨p.symm.inside x.1 x.2, x.1⟩
  unfold nums at e; split_ifs at e with p q q <;> simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at e
  · exact Prod.ext (number_injOn' hG (both p x).1 (both q x').1 e.1) (number_injOn' hG (both p x).2 (both q x').2 e.2)
  · exact Prod.ext e.1 e.2
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves

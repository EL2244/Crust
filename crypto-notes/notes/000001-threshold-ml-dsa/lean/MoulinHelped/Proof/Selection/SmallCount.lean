import MoulinHelped.Proof.Packed.Base
import MoulinHelped.Proof.Selection.Pick
noncomputable section
namespace MoulinHelped
open Classical Finset
variable {G : Setup}

theorem count_grow {P Nw : List (Finset (Party G))} {M D S : Finset (Party G)}
    (hSA : Disjoint S ((apart (among P M)).foldr (· ∪ ·) ∅)) (hD : D ⊆ S) (hN : ∀ e ∈ Nw, e ⊆ S) :
    (apart (among P M)).length ≤ (apart (among (P ++ Nw) (M ∪ D))).length ∧
    ((∃ e ∈ Nw, Disjoint e (M ∪ D)) → (apart (among P M)).length < (apart (among (P ++ Nw) (M ∪ D))).length) := by
  set A := apart (among P M) with hA
  have hAD : ∀ d ∈ A, Disjoint d D := fun d hd => by
    rw [disjoint_left]; intro i hid hiD
    exact disjoint_left.1 hSA (hD hiD) (mem_ends.2 ⟨d, hd, hid⟩)
  have h1 : among (P ++ Nw) (M ∪ D) = (among P M).filter (fun e => decide (Disjoint e D)) ++ among Nw (M ∪ D) := by
    rw [among, List.filter_append, ← among, ← among_among]; rfl
  have h2 : apart ((among P M).filter (fun e => decide (Disjoint e D))) = A :=
    apart_filter _ _ fun d hd => by simpa using hAD d hd
  have h3 : apart (among (P ++ Nw) (M ∪ D)) = (among Nw (M ∪ D)).foldl apartStep A := by
    rw [h1, apart_eq, List.foldl_append, ← apart_eq, h2]
  rw [h3]
  refine ⟨?_, fun ⟨e, he, hde⟩ => ?_⟩
  · obtain ⟨r, hr, -⟩ := foldl_apart_prefix (among Nw (M ∪ D)) A
    rw [hr, List.length_append]; omega
  · cases hY : among Nw (M ∪ D) with
    | nil => exact absurd (hY ▸ mem_among.2 ⟨he, hde⟩) (by simp)
    | cons y0 Y =>
      have hy0 : y0 ∈ Nw := (mem_among.1 (hY ▸ List.mem_cons_self : y0 ∈ among Nw (M ∪ D))).1
      have hst : apartStep A y0 = A ++ [y0] := by
        unfold apartStep
        rw [if_pos]
        intro x hx
        rw [disjoint_left]; intro i hiy hix
        exact disjoint_left.1 hSA (hN y0 hy0 hiy) (mem_ends.2 ⟨x, hx, hix⟩)
      rw [List.foldl_cons, hst]
      obtain ⟨r, hr, -⟩ := foldl_apart_prefix Y (A ++ [y0])
      rw [hr]; simp
end MoulinHelped

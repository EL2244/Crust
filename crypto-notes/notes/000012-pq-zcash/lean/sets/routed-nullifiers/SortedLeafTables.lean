import Mathlib
/-! Sorted overlapping leaves, canonical tiles and grand products. -/
namespace RoutedTileTables
open Polynomial

section leaves
variable {α : Type*} [LinearOrder α] (g L : ℕ) (leaf : ℕ → ℕ → α)

/-- Local checks of a certificate: L leaves of g+1 keys, each sorted, neighbours overlapping. -/
def LocalOK : Prop :=
  (∀ i < L, ∀ j < g, leaf i j ≤ leaf i (j+1)) ∧ ∀ i, i + 1 < L → leaf i g = leaf (i+1) 0

variable {g L leaf}
theorem in_leaf (h : LocalOK g L leaf) {i} (hi : i < L) {j j'} (h1 : j ≤ j') (h2 : j' ≤ g) :
    leaf i j ≤ leaf i j' := by
  induction h1 with
  | refl => exact le_rfl
  | step _ ih => exact (ih (by omega)).trans (h.1 i hi _ (by omega))

theorem across (h : LocalOK g L leaf) {i i'} (h1 : i < i') (h2 : i' < L) :
    leaf i g ≤ leaf i' 0 := by
  induction h1 with
  | refl => exact (h.2 i h2).le
  | step _ ih =>
    exact (ih (by omega)).trans ((in_leaf h (by omega) (Nat.zero_le g) le_rfl).trans (h.2 _ h2).le)

theorem nm_sound (h : LocalOK g L leaf) {i j x} (hi : i < L) (hj : j < g)
    (h1 : leaf i j < x) (h2 : x < leaf i (j+1)) : ∀ i' < L, ∀ j' ≤ g, leaf i' j' ≠ x := by
  intro i' hi' j' hj'
  rcases Nat.lt_trichotomy i' i with c | rfl | c
  · exact (((in_leaf h hi' hj' le_rfl).trans ((across h c hi).trans
      (in_leaf h hi (Nat.zero_le j) hj.le))).trans_lt h1).ne
  · by_cases d : j' ≤ j
    · exact ((in_leaf h hi d hj.le).trans_lt h1).ne
    · exact (h2.trans_le (in_leaf h hi (by omega) hj')).ne'
  · exact (h2.trans_le ((in_leaf h hi hj le_rfl).trans ((across h c hi').trans
      (in_leaf h hi' (Nat.zero_le _) hj')))).ne'

theorem gap (k : ℕ → α) (x : α) : ∀ n, k 0 < x → x < k n → (∀ j ≤ n, k j ≠ x) →
    ∃ j < n, k j < x ∧ x < k (j+1)
  | 0, a, b, _ => absurd a b.not_gt
  | n+1, a, b, c => by
      rcases lt_or_gt_of_ne (c n (by omega)) with d | d
      · exact ⟨n, by omega, d, b⟩
      · obtain ⟨j, hj, e⟩ := gap k x n a d (fun j hj => c j (by omega))
        exact ⟨j, by omega, e⟩

theorem nm_complete {x} : ∀ {L}, LocalOK g (L+1) leaf → leaf 0 0 < x → x < leaf L g →
    (∀ i < L+1, ∀ j ≤ g, leaf i j ≠ x) → ∃ i < L+1, ∃ j < g, leaf i j < x ∧ x < leaf i (j+1)
  | 0, _, a, b, c => ⟨0, by omega, gap (leaf 0) x g a b (c 0 (by omega))⟩
  | L+1, h, a, b, c => by
      rcases lt_or_gt_of_ne (c (L+1) (by omega) 0 (Nat.zero_le g)) with d | d
      · exact ⟨L+1, by omega, gap (leaf (L+1)) x g d b (c _ (by omega))⟩
      · rw [← h.2 L (by omega)] at d
        obtain ⟨i, hi, e⟩ := nm_complete (L := L)
          ⟨fun i hi => h.1 i (by omega), fun i hi => h.2 i (by omega)⟩ a d
          (fun i hi => c i (by omega))
        exact ⟨i, by omega, e⟩

/-- A sorted list is determined by its multiset. -/
theorem canonical {l l' : List α} (h : l.Pairwise (· ≤ ·)) (h' : l'.Pairwise (· ≤ ·))
    (e : (l : Multiset α) = l') : l = l' :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b) h h' (Multiset.coe_eq_coe.1 e)
end leaves

/-- Different multisets of at most n keys have equal grand products at no more than n points. -/
theorem grand_product {F κ : Type*} [Field F] (emb : κ → F) (hemb : Function.Injective emb)
    {s t : Multiset κ} (hne : s ≠ t) {n : ℕ} (hs : s.card ≤ n) (ht : t.card ≤ n) (Γ : Finset F)
    (hΓ : ∀ γ ∈ Γ, (s.map (fun k => γ - emb k)).prod = (t.map (fun k => γ - emb k)).prod) :
    Γ.card ≤ n := by
  classical
  let q : Multiset κ → F[X] := fun u => ((u.map emb).map (fun a => X - C a)).prod
  have hq : q s - q t ≠ 0 := by
    intro h
    have := congrArg roots (sub_eq_zero.1 h)
    simp only [q, roots_multiset_prod_X_sub_C] at this
    exact hne (Multiset.map_injective hemb this)
  have hd : ∀ u, (q u).natDegree = u.card := fun u => by
    simp only [q, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]
  have hdeg : (q s - q t).natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (by rw [hd, hd]; exact max_le hs ht)
  refine (card_le_degree_of_subset_roots (p := q s - q t) (fun γ hγ => ?_)).trans hdeg
  rw [mem_roots hq, IsRoot, eval_sub, sub_eq_zero]
  simpa [q, eval_multiset_prod, Function.comp_def] using hΓ γ hγ

#print axioms nm_sound
#print axioms nm_complete
#print axioms canonical
#print axioms grand_product
end RoutedTileTables

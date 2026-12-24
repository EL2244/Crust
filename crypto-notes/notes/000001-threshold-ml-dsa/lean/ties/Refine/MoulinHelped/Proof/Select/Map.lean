import Refine.MoulinHelped.Proof.Select.Bits
import MoulinHelped.Proof.Selection.Text
open MoulinMajority MoulinHelped
/-! # From indices to parties -/
noncomputable section
namespace Refine.Helped.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Finset
variable {G : Setup} {ρ n t : ℕ} {σ : ℕ → Party G}

theorem partiesOf_eq (l : List U8) : partiesOf σ l = (nums l).map σ := by simp [partiesOf]
theorem pairsOf_eq (l : List (U8 × U8)) : pairsOf σ l = l.map fun p => (edge p).image σ := by simp [pairsOf, edge]
theorem partiesOf_toFinset (l : List U8) : (partiesOf σ l).toFinset = (nums l).toFinset.image σ := by
  ext i; simp [partiesOf]
@[simp] theorem partiesOf_append (l l' : List U8) : partiesOf σ (l ++ l') = partiesOf σ l ++ partiesOf σ l' := List.map_append
@[simp] theorem pairsOf_append (l l' : List (U8 × U8)) : pairsOf σ (l ++ l') = pairsOf σ l ++ pairsOf σ l' := List.map_append
@[simp] theorem partiesOf_length (l : List U8) : (partiesOf σ l).length = l.length := List.length_map _
@[simp] theorem pairsOf_length (l : List (U8 × U8)) : (pairsOf σ l).length = l.length := List.length_map _
@[simp] theorem partiesOf_nil : partiesOf σ [] = [] := rfl
@[simp] theorem pairsOf_nil : pairsOf σ [] = [] := rfl
@[simp] theorem partiesOf_eq_nil {l : List U8} : partiesOf σ l = [] ↔ l = [] := List.map_eq_nil_iff
theorem ends_pairsOf (l : List (U8 × U8)) : (pairsOf σ l).foldr (· ∪ ·) ∅ = (endsOf l).image σ := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [show p :: l = [p] ++ l from rfl, endsOf_append, image_union, ← ih, endsOf_one]; simp [pairsOf, edge]
theorem Indexed.nums_subset {l : List U8} (h : Indexed n l) : (nums l).toFinset ⊆ Icc 1 n := fun s hs => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hs); exact mem_Icc.2 (h x hx)
theorem Indexed.mem {l : List U8} (h : Indexed n l) {s : U8} (hs : s ∈ l) : s.val ∈ Icc 1 n := mem_Icc.2 (h s hs)
theorem Plain.edge_subset {l : List (U8 × U8)} (h : Plain n l) {p : U8 × U8} (hp : p ∈ l) : edge p ⊆ Icc 1 n := fun s hs =>
  h.endsOf_subset (mem_endsOf.2 ⟨p, hp, hs⟩)
theorem cover_edges {l : List (U8 × U8)} {U : Finset ℕ} : IsCover (edges l).toFinset U ↔ ∀ p ∈ l, ∃ s ∈ U, s ∈ edge p := by
  simp only [IsCover, List.mem_toFinset, edges, List.forall_mem_map]
  exact forall₂_congr fun p _ => ⟨fun ⟨i, hi⟩ => ⟨i, (mem_inter.1 hi).2, (mem_inter.1 hi).1⟩, fun ⟨i, h1, h2⟩ => ⟨i, mem_inter.2 ⟨h2, h1⟩⟩⟩
theorem cover_up {l : List (U8 × U8)} {U : Finset ℕ} (h : IsCover (edges l).toFinset U) : IsCover (pairsOf σ l).toFinset (U.image σ) := by
  rw [covers_iff, pairsOf_eq, List.forall_mem_map]
  intro p hp
  obtain ⟨s, h1, h2⟩ := cover_edges.1 h p hp
  exact ⟨σ s, mem_image_of_mem _ h1, mem_image_of_mem _ h2⟩

namespace Committee
variable (R : Committee G ρ n t σ)
include R
theorem mem_on {s : ℕ} (h : s ∈ Icc 1 n) : σ s ∈ G.members ρ := R.on ▸ mem_image_of_mem _ h
theorem inj : Set.InjOn σ (Icc 1 n : Finset ℕ) := fun a ha b hb e => by
  rw [← R.point a ha, e, R.point b hb]
theorem eq_iff {a b : ℕ} (ha : a ∈ Icc 1 n) (hb : b ∈ Icc 1 n) : σ a = σ b ↔ a = b := R.inj.eq_iff ha hb
theorem le_iff {a b : ℕ} (ha : a ∈ Icc 1 n) (hb : b ∈ Icc 1 n) : σ a ≤ σ b ↔ a ≤ b := by
  rw [← (R.ok.2 ρ).1.le_iff_le (R.mem_on ha) (R.mem_on hb), R.point a ha, R.point b hb]
theorem card_image {s : Finset ℕ} (h : s ⊆ Icc 1 n) : #(s.image σ) = #s := card_image_of_injOn (R.inj.mono (coe_subset.2 h))
theorem card_on : #(G.members ρ) = n := by rw [R.on, R.card_image subset_rfl]; simp
theorem f_le : 2 * G.f ρ + 1 ≤ t := by rw [← R.t]; exact le_max_right _ _
theorem places_eq : places G ρ = n - t := by rw [places, R.card_on, R.t]
theorem mem_image {s : Finset ℕ} (h : s ⊆ Icc 1 n) {a : ℕ} (ha : a ∈ Icc 1 n) : σ a ∈ s.image σ ↔ a ∈ s :=
  ⟨fun x => by obtain ⟨b, hb, e⟩ := Finset.mem_image.1 x; rwa [← R.inj (h hb) ha e], mem_image_of_mem _⟩
theorem mem_partiesOf {l : List U8} (h : Indexed n l) {a : U8} (ha : a.val ∈ Icc 1 n) : σ a.val ∈ partiesOf σ l ↔ a ∈ l := by
  rw [← List.mem_toFinset, partiesOf_toFinset, R.mem_image h.nums_subset ha, List.mem_toFinset]
  exact List.mem_map_of_injective fun _ _ => UScalar.eq_of_val_eq
theorem disjoint_image {s u : Finset ℕ} (hs : s ⊆ Icc 1 n) (hu : u ⊆ Icc 1 n) : Disjoint (s.image σ) (u.image σ) ↔ Disjoint s u := by
  simp only [disjoint_left, forall_mem_image]
  exact forall₂_congr fun a ha => by rw [R.mem_image hu (hs ha)]
theorem image_inj {s u : Finset ℕ} (hs : s ⊆ Icc 1 n) (hu : u ⊆ Icc 1 n) (h : s.image σ = u.image σ) : s = u := by
  ext a
  exact ⟨fun x => (R.mem_image hu (hs x)).1 (h ▸ mem_image_of_mem _ x), fun x => (R.mem_image hs (hu x)).1 (h ▸ mem_image_of_mem _ x)⟩
theorem sort_image {s : Finset ℕ} (h : s ⊆ Icc 1 n) : (s.image σ).sort (· ≤ ·) = (s.sort (· ≤ ·)).map σ := by
  have hn : ((s.sort (· ≤ ·)).map σ).Nodup := (sort_nodup _ _).map_on fun a ha b hb =>
    R.inj (h ((mem_sort _).1 ha)) (h ((mem_sort _).1 hb))
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (pairwise_sort _ _) ?_ ?_
  · rw [List.pairwise_map]
    exact (pairwise_sort s (· ≤ ·)).imp_of_mem fun ha hb x => (R.le_iff (h ((mem_sort _).1 ha)) (h ((mem_sort _).1 hb))).2 x
  · rw [List.perm_ext_iff_of_nodup (sort_nodup _ _) hn]; intro i; simp
theorem among_pairsOf {l : List (U8 × U8)} (h : Plain n l) {out : Finset ℕ} (ho : out ⊆ Icc 1 n) :
    among (pairsOf σ l) (out.image σ) = pairsOf σ (amongL l out) := by
  rw [among, pairsOf_eq, pairsOf_eq, List.filter_map, amongL]
  congr 1
  exact List.filter_congr fun p hp => by simp [R.disjoint_image (h.edge_subset hp) ho]
theorem apart_pairsOf {l : List (U8 × U8)} (h : Plain n l) : apart (pairsOf σ l) = pairsOf σ (spaced l) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l p ih =>
    have hl := h.sub (List.subset_append_left l [p])
    have hs := hl.sub (spaced_sublist l).subset
    have e : apart (pairsOf σ (l ++ [p])) = if ∀ x ∈ apart (pairsOf σ l), Disjoint ((edge p).image σ) x then
        apart (pairsOf σ l) ++ [(edge p).image σ] else apart (pairsOf σ l) := by
      unfold apart; rw [pairsOf_append, List.foldl_append]; simp [pairsOf, edge]
    rw [e, ih hl, spaced_snoc]
    have : (∀ x ∈ pairsOf σ (spaced l), Disjoint ((edge p).image σ) x) ↔ Disjoint (edge p) (endsOf (spaced l)) := by
      rw [disjoint_endsOf, pairsOf_eq, List.forall_mem_map]
      exact forall₂_congr fun x hx => R.disjoint_image (h.edge_subset (by simp)) (hs.edge_subset hx)
    simp only [this]
    split_ifs
    · simp [pairsOf, edge]
    · rfl
theorem cover_down {l : List (U8 × U8)} (h : Plain n l) {W : Finset (Party G)} (hW : IsCover (pairsOf σ l).toFinset W) :
    ∃ U, IsCover (edges l).toFinset U ∧ #U ≤ #W := by
  refine ⟨(Icc 1 n).filter (σ · ∈ W), cover_edges.2 fun p hp => ?_, ?_⟩
  · obtain ⟨i, hi, he⟩ := covers_iff.1 hW _ (pairsOf_eq l ▸ List.mem_map_of_mem hp)
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 he
    exact ⟨s, mem_filter.2 ⟨h.edge_subset hp hs, hi⟩, hs⟩
  · rw [← R.card_image (filter_subset _ _)]
    exact card_le_card (image_subset_iff.2 fun s hs => (mem_filter.1 hs).2)
theorem least_up {l : List (U8 × U8)} (h : Plain n l) {U : Finset ℕ} (hU : IsLeastCover (edges l).toFinset U) :
    IsLeastCover (pairsOf σ l).toFinset (U.image σ) := ⟨cover_up hU.1, fun W hW => by
  obtain ⟨V, h1, h2⟩ := R.cover_down h hW
  exact card_image_le.trans ((hU.2 V h1).trans h2)⟩
theorem search_some (z : Search G) {l : List (U8 × U8)} (h : Plain n l) (b : ℤ) :
    (z.cover (pairsOf σ l) b).isSome ↔ ∃ U, IsCover (edges l).toFinset U ∧ (#U : ℤ) ≤ b := by
  constructor
  · intro x
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 x
    obtain ⟨h1, h2⟩ := (z.least _ b).1 W hW
    obtain ⟨U, h3, h4⟩ := R.cover_down h h1.1
    exact ⟨U, h3, by omega⟩
  · rintro ⟨U, h1, h2⟩
    exact search_isSome z (cover_up h1) (by have := card_image_le (s := U) (f := σ); omega)
theorem pairwise_up {l : List (U8 × U8)} (h : Plain n l) (hd : (edges l).Pairwise Disjoint) : (pairsOf σ l).Pairwise Disjoint := by
  rw [pairsOf_eq, List.pairwise_map]
  rw [edges, List.pairwise_map] at hd
  exact hd.imp_of_mem fun ha hb x => (R.disjoint_image (h.edge_subset ha) (h.edge_subset hb)).2 x
end Committee
end Refine.Helped.Plan

import Refine.LargeEngine.Proof.Groups.Facts
/-! # All holders list their groups in one order -/
noncomputable section
namespace Refine.LargeEngine.Proof.Threes
open Classical Refine.SeedEngine Pairs
variable {n j l : ℕ} {G : List ℕ}

/-- G comes before H, by the third member, then the second and then the first. -/
def Before (G H : List ℕ) : Prop := G[2]! < H[2]! ∨ G[2]! = H[2]! ∧ (G[1]! < H[1]! ∨ G[1]! = H[1]! ∧ G[0]! < H[0]!)
theorem others_rising (n j : ℕ) : (others n j).Pairwise (· < ·) := List.pairwise_lt_range.filter _
theorem groups_rising (n j : ℕ) : (groupsOf n j).Pairwise Before := by
  refine List.pairwise_flatMap.2 ⟨fun b hb => List.pairwise_map.2 ((others_rising b j).imp_of_mem fun {a a'} h h' c => ?_),
    (others_rising n j).imp_of_mem fun {b b'} hb hb' c x hx y hy => ?_⟩
  · rw [mem_others] at hb h h'
    simp only [Before, triple3, List.getElem!_cons_succ, List.getElem!_cons_zero, true_and]
    omega
  · obtain ⟨a, h, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a', h', rfl⟩ := List.mem_map.1 hy
    rw [mem_others] at hb hb' h h'
    simp only [Before, triple3, List.getElem!_cons_succ, List.getElem!_cons_zero]
    omega
/-- A group of j is a group of each of its members. -/
theorem group_of_member (h : G ∈ groupsOf n j) (hj : j < n) (hl : l ∈ G) : G ∈ groupsOf n l := by
  obtain ⟨x, y, z, rfl, h1, h2, h3, -⟩ := group_shape h hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact mem_groups.2 ⟨y, z, h2, h3, by omega, by omega, by simp only [triple3, List.cons.injEq, and_true]; omega⟩
  · exact mem_groups.2 ⟨x, z, by omega, h3, by omega, by omega, by simp only [triple3, List.cons.injEq, and_true]; omega⟩
  · exact mem_groups.2 ⟨x, y, h1, by omega, by omega, by omega, by simp only [triple3, List.cons.injEq, and_true]; omega⟩
theorem role_mem (h : G ∈ groupsOf n j) (hj : j < n) (i : ℕ) : role G i ∈ G := by
  obtain ⟨x, y, z, rfl, -⟩ := group_shape h hj
  rw [role, getElem!_pos _ _ (by simpa using Nat.mod_lt _ (by omega))]
  exact List.getElem_mem _

/-- The groups of j for which a is the maker and b the third. -/
def sentBy (n j a b : ℕ) : List (List ℕ) := (groupsOf n j).filter fun G => role G 0 = a ∧ role G 2 = b
/-- The maker and the third list the groups that one sends to the other in the same order. -/
theorem sentBy_ends (hj : j < n) (hl : l < n) : sentBy n l j l = sentBy n j j l := by
  refine List.Perm.eq_of_pairwise (le := Before) (fun a b _ _ h h' => by unfold Before at h h'; omega)
    ((groups_rising n l).filter _) ((groups_rising n j).filter _) ?_
  refine (List.perm_ext_iff_of_nodup ((groups_nodup n l).filter _) ((groups_nodup n j).filter _)).2 fun G => ?_
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨h, e⟩ => ⟨group_of_member h hl (e.1 ▸ role_mem h hl 0), e⟩, fun ⟨h, e⟩ => ⟨group_of_member h hj (e.2 ▸ role_mem h hj 2), e⟩⟩
theorem zip_groups (n j : ℕ) : (groupsOf n j).zipIdx = (groupsOf n j).map fun G => (G, (groupsOf n j).idxOf G) :=
  List.ext_getElem (by simp) fun i a b => by simp [(groups_nodup n j).idxOf_getElem]
theorem carried_sent (n j a b : ℕ) : carriedBy n j a b = (sentBy n j a b).map fun G => (groupsOf n j).idxOf G := by
  rw [carriedBy, zip_groups, List.filter_map, List.map_map]; rfl
theorem map_place {α : Type} [Inhabited α] (f : List ℕ → α) (h : G ∈ groupsOf n j) :
    ((groupsOf n j).map f)[(groupsOf n j).idxOf G]! = f G := by
  have := List.idxOf_lt_length_of_mem h
  rw [getElem!_pos _ _ (by simpa using this), List.getElem_map, List.getElem_idxOf]
theorem sent_place {a b : ℕ} (h : G ∈ sentBy n j a b) : (carriedBy n j a b).idxOf ((groupsOf n j).idxOf G) = (sentBy n j a b).idxOf G := by
  have lt := List.idxOf_lt_length_of_mem h
  have := (carried_nodup n j a b).idxOf_getElem ((sentBy n j a b).idxOf G) (by simpa [carried_sent] using lt)
  simpa [carried_sent] using this
theorem triple_ends (j l c : ℕ) : triple3 (min l c) (max l c) j = triple3 (min j c) (max j c) l := by
  simp only [triple3, List.cons.injEq, and_true]; omega
theorem third_member {c : ℕ} (hl : l ∈ others n j) (hc : c ∈ (others n j).filter (· ≠ l)) : triple3 (min l c) (max l c) j ∈ groupsOf n j := by
  simp only [List.mem_filter, mem_others, decide_eq_true_eq] at hl hc
  exact mem_groups.2 ⟨_, _, by omega, by omega, by omega, by omega, rfl⟩
theorem thirds_comm (n j l : ℕ) : (others n j).filter (· ≠ l) = (others n l).filter (· ≠ j) := by
  simp only [others, List.filter_filter, Bool.and_comm]

end Refine.LargeEngine.Proof.Threes

import Rime.Estimates.Repair.Proof.Cover
noncomputable section
namespace Rime.Estimates.Repair
open Classical Finset
variable {G : Setting}

def cvAvoid (C' : PieceSet G) (s : Finset (Party G)) : PieceSet G :=
  if h : ∃ C : PieceSet G, G.W.C ⊆ C.1 ∧ Disjoint C.1 s then h.choose else C'

theorem cvAvoid_sup (C' : PieceSet G) (hC : G.W.C ⊆ C'.1) (s : Finset (Party G)) : G.W.C ⊆ (cvAvoid C' s).1 := by
  unfold cvAvoid; split_ifs with h
  · exact h.choose_spec.1
  · exact hC

theorem cvAvoid_pair (C' : PieceSet G) (ht : G.t < G.n) (hC : G.W.C ⊆ C'.1) (i j : Party G) (hi : Honest i)
    (hj : Honest j) : i ∉ (cvAvoid C' {i, j}).1 ∧ j ∉ (cvAvoid C' {i, j}).1 := by
  have ex : ∃ C : PieceSet G, G.W.C ⊆ C.1 ∧ Disjoint C.1 {i, j} := by
    have h1 : #G.W.C ≤ G.t - 1 := C'.2 ▸ card_le_card hC
    have h2 : #({i, j} : Finset (Party G)) ≤ 2 := (card_insert_le i {j}).trans (by rw [card_singleton])
    have h3 : #({i, j} : Finset (Party G))ᶜ = G.n - #({i, j} : Finset (Party G)) := by rw [card_compl, Fintype.card_fin]
    have h4 : G.W.C ⊆ ({i, j} : Finset (Party G))ᶜ := by
      intro x hx; simp only [mem_compl, mem_insert, mem_singleton, not_or]
      exact ⟨fun e => hi (e ▸ hx), fun e => hj (e ▸ hx)⟩
    obtain ⟨u, hu1, hu2, hu3⟩ := exists_subsuperset_card_eq h4 h1 (by omega)
    exact ⟨⟨u, hu3⟩, hu1, disjoint_left.2 fun x hx hx' => (mem_compl.1 (hu2 hx)) hx'⟩
  unfold cvAvoid; rw [dif_pos ex]
  have hd := ex.choose_spec.2
  exact ⟨fun h => disjoint_left.1 hd h (by simp), fun h => disjoint_left.1 hd h (by simp)⟩

def cvSmall (G : Setting) : Finset (Finset (Party G)) := powersetCard 1 univ ∪ powersetCard 2 univ

theorem card_cvSmall : #(cvSmall G) ≤ G.n * (G.n + 1) / 2 := by
  calc #(cvSmall G) ≤ #(powersetCard 1 (univ : Finset (Party G))) + #(powersetCard 2 (univ : Finset (Party G))) :=
        card_union_le _ _
    _ = G.n.choose 1 + G.n.choose 2 := by simp only [card_powersetCard, card_univ, Fintype.card_fin]
    _ = (G.n + 1).choose 2 := (Nat.choose_succ_succ G.n 1).symm
    _ = G.n * (G.n + 1) / 2 := by rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

def cvFam (C' : PieceSet G) : Finset (PieceSet G) := insert C' ((cvSmall G).image (cvAvoid C'))

theorem covers_cvFam (C' : PieceSet G) (ht : G.t < G.n) (hC : G.W.C ⊆ C'.1) : Covers C' (cvFam C') := by
  refine ⟨mem_insert_self _ _, ?_, ?_⟩
  · intro C hm; rcases mem_insert.1 hm with rfl | h
    · exact hC
    · obtain ⟨s, -, rfl⟩ := mem_image.1 h; exact cvAvoid_sup C' hC s
  · intro i j hi hj
    refine ⟨cvAvoid C' {i, j}, mem_insert_of_mem (mem_image.2 ⟨{i, j}, ?_, rfl⟩), cvAvoid_pair C' ht hC i j hi hj⟩
    by_cases e : i = j
    · subst e; apply mem_union_left; rw [mem_powersetCard]; simp
    · apply mem_union_right; rw [mem_powersetCard]; simp [card_pair e]

theorem covered : Covered := by
  intro G C' ht hC
  have h0 := covers_cvFam C' ht hC
  have ex : ∃ k, ∃ F, Covers C' F ∧ #F = k := ⟨_, _, h0, rfl⟩
  have least : ∃ F, Covers C' F ∧ ∀ F', Covers C' F' → #F ≤ #F' := by
    obtain ⟨F, hF, hk⟩ := Nat.find_spec ex
    exact ⟨F, hF, fun F' hF' => by rw [hk]; exact Nat.find_min' ex ⟨F', hF', rfl⟩⟩
  have hs : Covers C' (cover C') ∧ ∀ F', Covers C' F' → #(cover C') ≤ #F' := epsilon_spec least
  refine ⟨hs.1, hs.2, ?_, ?_⟩
  · exact (hs.2 _ h0).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans card_cvSmall) 1))
  · intro hw
    have heq : G.W.C = C'.1 := eq_of_subset_of_card_le hC (by have := C'.2; omega)
    have h1 : Covers C' {C'} := ⟨mem_singleton_self _, by rintro C h; rw [mem_singleton.1 h]; exact hC,
      fun i j hi hj => ⟨C', mem_singleton_self _, by rw [← heq]; exact hi, by rw [← heq]; exact hj⟩⟩
    exact (eq_of_subset_of_card_le (singleton_subset_iff.2 hs.1.1) ((hs.2 _ h1).trans (card_singleton _).le)).symm

end Rime.Estimates.Repair

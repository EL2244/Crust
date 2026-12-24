import Mathlib
open Finset
namespace SubsetDigestCores
theorem capped_collision {Q M s : ℕ} (D : Finset (Fin Q) → Fin (2^s)) (h : 2^s < Q.choose M) :
    ∃ I J : Finset (Fin Q), I.card = M ∧ J.card = M ∧ I ≠ J ∧ D I = D J := by
  have hc : (univ : Finset (Fin (2^s))).card < (powersetCard M (univ : Finset (Fin Q))).card := by
    simpa using h
  obtain ⟨I, hI, J, hJ, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc (f := D) (fun _ _ => by simp)
  exact ⟨I, J, (mem_powersetCard.1 hI).2, (mem_powersetCard.1 hJ).2, hne, he⟩

/-- Second case of Theorem 1(a): if `1 ≤ s < Q` then two distinct nonempty subsets of `Fin Q` share an `s`-bit digest. -/
theorem small_collision {Q s : ℕ} (hs : 1 ≤ s) (hQ : s < Q) (D : Finset (Fin Q) → Fin (2^s)) :
    ∃ I J : Finset (Fin Q), I.Nonempty ∧ J.Nonempty ∧ I ≠ J ∧ D I = D J := by
  have h1 : 2^s * 2 ≤ 2^Q := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ≤ 2^s := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^s := Nat.pow_le_pow_right (by norm_num) hs
  have hc : (univ : Finset (Fin (2^s))).card < ((univ : Finset (Finset (Fin Q))).erase ∅).card := by
    rw [card_erase_of_mem (mem_univ _)]
    simp only [card_univ, Fintype.card_finset, Fintype.card_fin]
    omega
  obtain ⟨I, hI, J, hJ, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc (f := D) (fun _ _ => by simp)
  exact ⟨I, J, nonempty_iff_ne_empty.2 (ne_of_mem_erase hI), nonempty_iff_ne_empty.2 (ne_of_mem_erase hJ), hne, he⟩

/-- The instance `Q = 257`, `s = 256`: two distinct nonempty subsets of 257 elements collide, well within sets of 8190. -/
theorem collision_257 (D : Finset (Fin 257) → Fin (2^256)) :
    ∃ I J : Finset (Fin 257), I.Nonempty ∧ J.Nonempty ∧ I.card ≤ 8190 ∧ J.card ≤ 8190 ∧
      I ≠ J ∧ D I = D J := by
  obtain ⟨I, J, hI, hJ, hne, he⟩ := small_collision (by norm_num) (by norm_num) D
  have hc : ∀ K : Finset (Fin 257), K.card ≤ 8190 := fun K => by
    have h1 := card_le_card (subset_univ K)
    rw [card_univ, Fintype.card_fin] at h1
    omega
  exact ⟨I, J, hI, hJ, hc I, hc J, hne, he⟩

/-- Swapping `i` for a twin `t` outside `G` gives two `M`-subsets with equal string multisets, both injective. -/
theorem swap_pair {k M : ℕ} {α : Type*} (c : Fin k → α) (G : Finset (Fin k)) {i t : Fin k}
    (hiG : i ∉ G) (htG : t ∉ G) (hti : t ≠ i) (hct : c t = c i) (hcard : G.card + 1 = M)
    (hinj : Set.InjOn c (G.cons i hiG : Set (Fin k)) ∨ Set.InjOn c (G.cons t htG : Set (Fin k))) :
    ∃ I J : Finset (Fin k), I.card = M ∧ J.card = M ∧ Set.InjOn c (I : Set (Fin k)) ∧
      Set.InjOn c (J : Set (Fin k)) ∧ I.val.map c = J.val.map c ∧ i ∈ I ∧ i ∉ J := by
  have hi' : i ∉ (G : Set (Fin k)) := fun h => hiG (Finset.mem_coe.1 h)
  have ht' : t ∉ (G : Set (Fin k)) := fun h => htG (Finset.mem_coe.1 h)
  have hiff : Set.InjOn c (G.cons i hiG : Set (Fin k)) ↔ Set.InjOn c (G.cons t htG : Set (Fin k)) := by
    rw [Finset.coe_cons, Finset.coe_cons, Set.injOn_insert hi', Set.injOn_insert ht', hct]
  have hI : Set.InjOn c (G.cons i hiG : Set (Fin k)) := hinj.elim id hiff.2
  refine ⟨G.cons i hiG, G.cons t htG, by rw [Finset.card_cons, hcard], by rw [Finset.card_cons, hcard],
    hI, hiff.1 hI, ?_, by simp, ?_⟩
  · rw [Finset.cons_val, Finset.cons_val, Multiset.map_cons, Multiset.map_cons, hct]
  · intro h
    rcases Finset.mem_cons.1 h with e | e
    · exact hti e.symm
    · exact hiG e

/-- Given `M ≥ 1` distinct strings on `F`, an index whose string recurs lies in one of two proper colliding `M`-subsets but not the other. -/
theorem twin_dep {k M : ℕ} {α : Type*} (c : Fin k → α) (F : Finset (Fin k)) (hF : F.card = M)
    (hinj : Set.InjOn c (F : Set (Fin k))) (hM : 1 ≤ M) {i j : Fin k} (hij : i ≠ j) (hc : c i = c j) :
    ∃ I J : Finset (Fin k), I.card = M ∧ J.card = M ∧ Set.InjOn c (I : Set (Fin k)) ∧
      Set.InjOn c (J : Set (Fin k)) ∧ I.val.map c = J.val.map c ∧ i ∈ I ∧ i ∉ J := by
  by_cases hiF : i ∈ F
  · have hjF : j ∉ F := fun hjF => hij (hinj (Finset.mem_coe.2 hiF) (Finset.mem_coe.2 hjF) hc)
    have hiG : i ∉ F.erase i := by simp
    have hjG : j ∉ F.erase i := fun h => hjF (Finset.mem_of_mem_erase h)
    have hcard := Finset.card_erase_of_mem hiF
    have hFi : (F.erase i).cons i hiG = F := by rw [Finset.cons_eq_insert, Finset.insert_erase hiF]
    exact swap_pair c (F.erase i) hiG hjG (Ne.symm hij) hc.symm (by omega)
      (Or.inl (by rw [hFi]; exact hinj))
  · by_cases hex : ∃ f ∈ F, c f = c i
    · obtain ⟨f, hfF, hfc⟩ := hex
      have hiG : i ∉ F.erase f := fun h => hiF (Finset.mem_of_mem_erase h)
      have hfG : f ∉ F.erase f := by simp
      have hcard := Finset.card_erase_of_mem hfF
      have hFf : (F.erase f).cons f hfG = F := by rw [Finset.cons_eq_insert, Finset.insert_erase hfF]
      exact swap_pair c (F.erase f) hiG hfG (by rintro rfl; exact hiF hfF) hfc (by omega)
        (Or.inr (by rw [hFf]; exact hinj))
    · push_neg at hex
      obtain ⟨f0, hf0⟩ := Finset.card_pos.1 (show 0 < F.card by omega)
      have hiG : i ∉ F.erase f0 := fun h => hiF (Finset.mem_of_mem_erase h)
      have hjG : j ∉ F.erase f0 := fun h => hex j (Finset.mem_of_mem_erase h) hc.symm
      have hcard := Finset.card_erase_of_mem hf0
      have hj' : j ∉ ((F.erase f0 : Finset (Fin k)) : Set (Fin k)) := fun h => hjG (Finset.mem_coe.1 h)
      refine swap_pair c (F.erase f0) hiG hjG (Ne.symm hij) hc.symm (by omega) (Or.inr ?_)
      rw [Finset.coe_cons, Set.injOn_insert hj']
      refine ⟨hinj.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)), ?_⟩
      rintro ⟨g, hg, hgj⟩
      exact hex g (Finset.mem_of_mem_erase (Finset.mem_coe.1 hg)) (hgj.trans hc.symm)

open Classical in
/-- Theorem 1(c) count: if the first `M` strings are distinct and `2^s < m.choose M`, fewer than `m` indices are not dependent. -/
theorem indep_proper {k s M m : ℕ} {α : Type*} (c : Fin k → α) (Dm : Multiset α → Fin (2^s))
    (hd : ∀ a b : Fin k, a.val < M → b.val < M → c a = c b → a = b) (h : 2^s < m.choose M) :
    (univ.filter (fun i : Fin k => ∀ I J : Finset (Fin k), I.card = M → J.card = M →
      Set.InjOn c (I : Set (Fin k)) → Set.InjOn c (J : Set (Fin k)) →
      Dm (I.val.map c) = Dm (J.val.map c) → i ∉ symmDiff I J)).card < m := by
  suffices H : ∀ N : Finset (Fin k), (∀ i ∈ N, ∀ I J : Finset (Fin k), I.card = M → J.card = M →
      Set.InjOn c (I : Set (Fin k)) → Set.InjOn c (J : Set (Fin k)) →
      Dm (I.val.map c) = Dm (J.val.map c) → i ∉ symmDiff I J) → N.card < m by
    have H' := H (univ.filter (fun i : Fin k => ∀ I J : Finset (Fin k), I.card = M → J.card = M →
      Set.InjOn c (I : Set (Fin k)) → Set.InjOn c (J : Set (Fin k)) →
      Dm (I.val.map c) = Dm (J.val.map c) → i ∉ symmDiff I J)) (fun i hi => (mem_filter.1 hi).2)
    convert H'
  intro N hNp
  have key : ∀ I : Finset (Fin k), I ⊆ N → I.card = M → Set.InjOn c (I : Set (Fin k)) := by
    intro I hIN hIc a ha b hb hab
    by_contra hne
    have ha' : a ∈ I := Finset.mem_coe.1 ha
    have hM : 1 ≤ M := by
      have h1 := Finset.card_pos.2 ⟨a, ha'⟩
      omega
    have hMk : M ≤ k := by
      have h1 := Finset.card_le_card (Finset.subset_univ I)
      rw [card_univ, Fintype.card_fin] at h1
      omega
    have hinjc : Function.Injective (Fin.castLE hMk) := fun x y hxy =>
      Fin.ext (by simpa using congrArg Fin.val hxy)
    have hF : (univ.image (Fin.castLE hMk)).card = M := by
      rw [Finset.card_image_of_injective _ hinjc, card_univ, Fintype.card_fin]
    have hFinj : Set.InjOn c ((univ.image (Fin.castLE hMk) : Finset (Fin k)) : Set (Fin k)) := by
      intro x hx y hy hxy
      obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact hd _ _ (by simpa using x'.isLt) (by simpa using y'.isLt) hxy
    obtain ⟨I', J', cI, cJ, iI, iJ, hmap, haI, haJ⟩ := twin_dep c _ hF hFinj hM hne hab
    exact hNp a (hIN ha') I' J' cI cJ iI iJ (congrArg Dm hmap)
      (mem_symmDiff.2 (Or.inl ⟨haI, haJ⟩))
  have inj : Set.InjOn (fun I : Finset (Fin k) => Dm (I.val.map c))
      (powersetCard M N : Set (Finset (Fin k))) := by
    intro I hI J hJ hIJ
    obtain ⟨hI', cI⟩ := mem_powersetCard.1 (mem_coe.1 hI)
    obtain ⟨hJ', cJ⟩ := mem_powersetCard.1 (mem_coe.1 hJ)
    have iI := key I hI' cI
    have iJ := key J hJ' cJ
    ext i
    constructor
    · intro hi
      have := hNp i (hI' hi) I J cI cJ iI iJ hIJ
      by_contra hn; exact this (mem_symmDiff.2 (Or.inl ⟨hi, hn⟩))
    · intro hi
      have := hNp i (hJ' hi) I J cI cJ iI iJ hIJ
      by_contra hn; exact this (mem_symmDiff.2 (Or.inr ⟨hi, hn⟩))
  have hcard := card_le_card_of_injOn (fun I : Finset (Fin k) => Dm (I.val.map c))
    (s := powersetCard M N) (t := univ) (fun _ _ => by simp) inj
  rw [card_powersetCard, card_univ, Fintype.card_fin] at hcard
  have hlt : N.card < m := by
    by_contra hc
    exact absurd (lt_of_lt_of_le h ((Nat.choose_le_choose M (not_lt.1 hc)).trans hcard)) (lt_irrefl _)
  exact hlt

#print axioms capped_collision
#print axioms small_collision
#print axioms collision_257
#print axioms swap_pair
#print axioms twin_dep
#print axioms indep_proper
end SubsetDigestCores

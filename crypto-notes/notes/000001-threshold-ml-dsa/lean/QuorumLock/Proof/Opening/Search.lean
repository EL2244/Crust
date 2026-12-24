import QuorumLock.Statement.Opening
/-! # The search reaches a set of true rows -/
namespace QuorumLock.Opening
variable {M : Type} [DecidableEq M] (rej : M → M → Prop) [DecidableRel rej] (T r0 : ℕ)

def SearchFinds : Prop := ∀ (W0 Corrupt : Finset M) (wrong : M → Prop) (f : ℕ), Premises rej T r0 W0 Corrupt wrong f → f < 2 * r0 →
  r0 ≤ f + 1 → ∀ L, Run rej T r0 W0 L → L.length + r0 ≤ f + 3 ∧ ∃ J ∈ L, J.card = T ∧ ∀ j ∈ J, ¬ wrong j

def HonestRejected : Prop := ∀ (W0 Corrupt : Finset M) (wrong : M → Prop) (f : ℕ), Premises rej T r0 W0 Corrupt wrong f →
  ∀ j ∈ W0, j ∉ Corrupt → rejecters rej W0 j ⊆ Corrupt ∧ (rejecters rej W0 j).card ≤ f

end QuorumLock.Opening

namespace QuorumLock.Opening
variable {M : Type} [DecidableEq M] {rej : M → M → Prop} [DecidableRel rej] {T r0 : ℕ}
variable {W0 Corrupt : Finset M} {wrong : M → Prop} {f : ℕ}

def Good (W0 Corrupt W : Finset M) : Prop := W0 \ Corrupt ⊆ W ∧ W ⊆ W0

theorem conflicts_corrupt (w : Premises rej T r0 W0 Corrupt wrong f) {W u} (hu : u ∉ Corrupt) : ∀ x ∈ conflicts rej W u, x ∈ Corrupt := by
  intro x hx; by_contra hb
  rcases (Finset.mem_filter.1 hx).2 with h | h
  · exact w.acceptsTrue x u hb (w.honestTrue u hu) h
  · exact w.acceptsTrue u x hu (w.honestTrue x hb) h
theorem good_sdiff {W X : Finset M} (g : Good W0 Corrupt W) (h : ∀ x ∈ X, x ∈ Corrupt) : Good W0 Corrupt (W \ X) :=
  ⟨fun x hx => Finset.mem_sdiff.2 ⟨g.1 hx, fun c => (Finset.mem_sdiff.1 hx).2 (h x c)⟩, Finset.sdiff_subset.trans g.2⟩
theorem good_room (w : Premises rej T r0 W0 Corrupt wrong f) {W X : Finset M} (g : Good W0 Corrupt W) (s : X ⊆ W)
    (h : ∀ x ∈ X, x ∈ Corrupt) : T + X.card ≤ W.card := by
  have := Finset.card_le_card (good_sdiff g h).1
  have := Finset.card_sdiff_add_card_eq_card s; have := w.quorum; omega
theorem good_card (w : Premises rej T r0 W0 Corrupt wrong f) {W : Finset M} (g : Good W0 Corrupt W) : T ≤ W.card :=
  w.quorum.trans (Finset.card_le_card g.1)
theorem trim_good (w : Premises rej T r0 W0 Corrupt wrong f) {W W' : Finset M} (g : Good W0 Corrupt W)
    (k : Relation.ReflTransGen (TrimStep rej T) W W') : Good W0 Corrupt W' := by
  induction k with
  | refl => exact g
  | tail _ st ih =>
    obtain ⟨_, u, hu, c, rfl⟩ := st
    have : u ∈ Corrupt := by
      by_contra hb; rcases c with c | c
      · exact w.acceptsTrue u u hb (w.honestTrue u hb) c
      · have := good_room w ih (Finset.filter_subset _ _) (conflicts_corrupt w hb); unfold conflicts at c; omega
    rw [Finset.erase_eq]; exact good_sdiff ih (by simpa using this)
theorem trim_sub {W W' : Finset M} (k : Relation.ReflTransGen (TrimStep rej T) W W') : W' ⊆ W := by
  induction k with
  | refl => exact subset_rfl
  | tail _ st ih => obtain ⟨_, u, _, _, rfl⟩ := st; exact (Finset.erase_subset _ _).trans ih
theorem rejecters_le (W : Finset M) (u : M) : (rejecters rej W u).card ≤ (conflicts rej W u).card :=
  Finset.card_le_card (fun x hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, .inl (Finset.mem_filter.1 hx).2⟩)
theorem wrong_rejecters (w : Premises rej T r0 W0 Corrupt wrong f) {W : Finset M} {j : M} (g : Good W0 Corrupt W) (hj : j ∈ W)
    (h : wrong j) : r0 ≤ (rejecters rej W j).card := by
  have e := Finset.card_filter_add_card_filter_not (s := W0 \ Corrupt) (fun i => rej i j)
  have t := w.wrongCaught j (g.2 hj) h
  have quorum := w.quorum
  have s : (W0 \ Corrupt).filter (fun i => rej i j) ⊆ rejecters rej W j :=
    fun x hx => Finset.mem_filter.2 ⟨g.1 (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩
  have := Finset.card_le_card s; omega
theorem trimmed_fixed (w : Premises rej T r0 W0 Corrupt wrong f) {W : Finset M} (g : Good W0 Corrupt W) (d : Trimmed rej T W) :
    ∀ u ∈ W, ¬ rej u u ∧ T + (conflicts rej W u).card ≤ W.card :=
  d.resolve_left (not_lt.2 (good_card w g))
theorem leaf_len {W : Finset M} {L : List (Finset M)} (l : Leaf rej T W L) : L.length ≤ 1 := by
  cases l <;> simp
theorem true_leaf (w : Premises rej T r0 W0 Corrupt wrong f) {W : Finset M} {L : List (Finset M)} (g : Good W0 Corrupt W)
    (t : ∀ j ∈ W, ¬ wrong j) (l : Leaf rej T W L) : ∃ J ∈ L, J.card = T ∧ ∀ j ∈ J, ¬ wrong j := by
  have ub : ∀ x ∈ accusers rej W, x ∈ Corrupt := by
    intro x hx; obtain ⟨j, hj, r⟩ := (Finset.mem_filter.1 hx).2
    by_contra hb; exact w.acceptsTrue x j hb (t j hj) r
  have room := good_room w g (Finset.filter_subset _ _) ub
  have big : T ≤ (W \ accusers rej W).card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => ∃ j ∈ W, rej x j) W)
    unfold accusers at room ⊢; omega
  cases l with
  | skip h => omega
  | test J _ hJ hc => exact ⟨J, by simp, hc, fun j hj => t j (Finset.mem_sdiff.1 (hJ hj)).1⟩

theorem loop_good (w : Premises rej T r0 W0 Corrupt wrong f) (hr : f < 2 * r0) {W : Finset M} {L : List (Finset M)}
    (lp : Loop rej T r0 W L) (g : Good W0 Corrupt W) (d : Trimmed rej T W) : ∃ J ∈ L, J.card = T ∧ ∀ j ∈ J, ¬ wrong j := by
  induction lp with
  | stop W L hs l =>
    refine true_leaf w g (fun j hj c => hs ⟨good_card w g, j, hj, wrong_rejecters w g hj c⟩) l
  | step W u W1 W2 L1 L hq hu hr0 k1 l1 k2 _ ih =>
    by_cases b : u ∈ Corrupt
    · obtain ⟨J, a, c⟩ := ih (trim_good w (by rw [Finset.erase_eq]; exact good_sdiff g (by simpa using b)) k2.1) k2.2
      exact ⟨J, List.mem_append_right _ a, c⟩
    · have g1 := trim_good w (good_sdiff g (conflicts_corrupt w b)) k1.1
      have t : ∀ j ∈ W1, ¬ wrong j := by
        intro j hj c
        have h1 := wrong_rejecters w g1 hj c
        have h2 := (trimmed_fixed w g1 k1.2 j hj).2
        have h3 := rejecters_le (rej := rej) W1 j
        have h4 := Finset.card_le_card (trim_sub k1.1)
        have h5 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => rej x u ∨ rej u x) W)
        have h6 := rejecters_le (rej := rej) W u
        have h7 := Finset.card_le_card g.2
        have := w.size; unfold conflicts at *; omega
      obtain ⟨J, a, c⟩ := true_leaf w g1 t l1
      exact ⟨J, List.mem_append_left _ a, c⟩

theorem loop_len {W : Finset M} {L : List (Finset M)} (lp : Loop rej T r0 W L) (d : Trimmed rej T W) :
    L.length ≤ 1 ∨ L.length + T + r0 ≤ W.card + 2 := by
  induction lp with
  | stop W L _ l => exact .inl (leaf_len l)
  | step W u W1 W2 L1 L hq hu hr0 k1 l1 k2 _ ih =>
    right
    have h1 := (d.resolve_left (not_lt.2 hq) u hu).2
    have h2 := rejecters_le (rej := rej) W u
    have h3 := Finset.card_le_card (trim_sub k2.1); rw [Finset.card_erase_of_mem hu] at h3
    have := Finset.card_pos.2 ⟨u, hu⟩
    have h4 := leaf_len l1
    rw [List.length_append]
    rcases ih k2.2 with h | h <;> omega

theorem search_finds : SearchFinds rej T r0 := by
  intro W0 Corrupt wrong f w hr hr1 L run
  cases run with
  | mk J0 W L _ _ k lp =>
    have g := trim_good w ⟨Finset.sdiff_subset, subset_rfl⟩ k.1
    obtain ⟨J, a, c⟩ := loop_good w hr lp g k.2
    refine ⟨?_, J, List.mem_cons_of_mem _ a, c⟩
    have h1 := Finset.card_le_card (trim_sub k.1)
    have := w.size
    simp only [List.length_cons]
    rcases loop_len lp k.2 with h | h <;> omega

theorem honest_rejected : HonestRejected rej T r0 := by
  intro W0 Corrupt wrong f w j _ hj
  have s : rejecters rej W0 j ⊆ Corrupt := by
    intro x hx; by_contra hb
    exact w.acceptsTrue x j hb (w.honestTrue j hj) (Finset.mem_filter.1 hx).2
  exact ⟨s, (Finset.card_le_card s).trans w.few⟩

end QuorumLock.Opening

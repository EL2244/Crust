import MoulinHelped.Proof.Selection.List
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset
variable {G : Setup}

def textCover : ℕ → List (Finset (Party G)) → Option (List (Party G))
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, e :: l => (e.sort (· ≤ ·)).findSome? fun i => (textCover n (among (e :: l) {i})).map (i :: ·)
def textLeast (l : List (Finset (Party G))) (most : ℤ) : Option (List (Party G)) :=
  (List.range (most + 1).toNat).findSome? (textCover · l)
def textMatching : ℕ → List (Party G) → List (Finset (Party G)) → Option (List (Finset (Party G)))
  | _, [], _ => some []
  | 0, _ :: _, _ => none
  | n + 1, i :: s, l => (l.filter (i ∈ ·)).findSome? fun e => (textMatching n ((i :: s).filter (· ∉ e)) (among l e)).map (e :: ·)

theorem textCover_spec : ∀ (n : ℕ) (l : List (Finset (Party G))) (c : List (Party G)), textCover n l = some c →
    (∀ e ∈ l, ∃ i ∈ c, i ∈ e) ∧ c.length ≤ n ∧ c.Nodup ∧ ∀ i ∈ c, ∃ e ∈ l, i ∈ e := by
  intro n
  induction n with
  | zero =>
    intro l c h
    cases l with
    | nil => simp [textCover] at h; subst h; simp
    | cons e l => simp [textCover] at h
  | succ n ih =>
    intro l c h
    cases l with
    | nil => simp [textCover] at h; subst h; simp
    | cons e l =>
      rw [textCover] at h
      obtain ⟨i, hi, hc⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.1 hc
      obtain ⟨h1, h2, h3, h4⟩ := ih _ _ hc'
      have hie : i ∈ e := (Finset.mem_sort _).1 hi
      have hnot : i ∉ c' := fun hm => by
        obtain ⟨d, hd, hid⟩ := h4 i hm
        exact disjoint_singleton_right.1 (mem_among.1 hd).2 hid
      refine ⟨fun d hd => ?_, by simp; omega, List.nodup_cons.2 ⟨hnot, h3⟩, fun j hj => ?_⟩
      · by_cases hid : i ∈ d
        · exact ⟨i, List.mem_cons_self, hid⟩
        · obtain ⟨j, hj, hjd⟩ := h1 d (mem_among.2 ⟨hd, disjoint_singleton_right.2 hid⟩)
          exact ⟨j, List.mem_cons_of_mem _ hj, hjd⟩
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact ⟨e, List.mem_cons_self, hie⟩
        · obtain ⟨d, hd, hjd⟩ := h4 j hj
          exact ⟨d, (mem_among.1 hd).1, hjd⟩

theorem textCover_isSome : ∀ (n : ℕ) (l : List (Finset (Party G))) (U : Finset (Party G)), (∀ e ∈ l, ∃ i ∈ U, i ∈ e) →
    #U ≤ n → (textCover n l).isSome := by
  intro n
  induction n with
  | zero =>
    intro l U hU hn
    cases l with
    | nil => simp [textCover]
    | cons e l =>
      obtain ⟨i, hi, -⟩ := hU e List.mem_cons_self
      have : 0 < #U := card_pos.2 ⟨i, hi⟩
      omega
  | succ n ih =>
    intro l U hU hn
    cases l with
    | nil => simp [textCover]
    | cons e l =>
      rw [textCover, List.findSome?_isSome_iff]
      obtain ⟨i, hiU, hie⟩ := hU e List.mem_cons_self
      refine ⟨i, (Finset.mem_sort _).2 hie, ?_⟩
      rw [Option.isSome_map]
      apply ih _ (U.erase i)
      · intro d hd
        obtain ⟨hd, hdi⟩ := mem_among.1 hd
        obtain ⟨j, hjU, hjd⟩ := hU d hd
        refine ⟨j, mem_erase.2 ⟨fun hji => ?_, hjU⟩, hjd⟩
        subst hji; exact disjoint_singleton_right.1 hdi hjd
      · rw [card_erase_of_mem hiU]; omega

theorem findSome_range {β : Type} (f : ℕ → Option β) : ∀ (N : ℕ) (b : β), (List.range N).findSome? f = some b →
    ∃ s < N, f s = some b ∧ ∀ s' < s, f s' = none := by
  intro N
  induction N with
  | zero => intro b h; simp at h
  | succ N ih =>
    intro b h
    rw [List.range_succ, List.findSome?_append] at h
    cases h' : (List.range N).findSome? f with
    | some b' =>
      rw [h', Option.some_or] at h
      obtain rfl := Option.some.inj h
      obtain ⟨s, hs, h1, h2⟩ := ih b' h'
      exact ⟨s, by omega, h1, h2⟩
    | none =>
      rw [h', Option.none_or] at h
      simp at h
      refine ⟨N, by omega, h, fun s' hs' => ?_⟩
      exact List.findSome?_eq_none_iff.1 h' s' (List.mem_range.2 hs')

theorem textLeast_spec {l : List (Finset (Party G))} {m : ℤ} {c : List (Party G)} (h : textLeast l m = some c) :
    (∀ e ∈ l, ∃ i ∈ c, i ∈ e) ∧ c.Nodup ∧ (c.length : ℤ) ≤ m ∧ ∀ U : Finset (Party G), (∀ e ∈ l, ∃ i ∈ U, i ∈ e) →
      c.length ≤ #U := by
  obtain ⟨s, hs, hc, hfirst⟩ := findSome_range (textCover · l) _ c h
  obtain ⟨h1, h2, h3, -⟩ := textCover_spec s l c hc
  refine ⟨h1, h3, by omega, fun U hU => ?_⟩
  by_contra hlt
  push Not at hlt
  have hsome := textCover_isSome #U l U hU le_rfl
  rw [hfirst #U (by omega)] at hsome
  simp at hsome

theorem textLeast_none {l : List (Finset (Party G))} {m : ℤ} (h : textLeast l m = none) (U : Finset (Party G))
    (hU : ∀ e ∈ l, ∃ i ∈ U, i ∈ e) : m < #U := by
  by_contra hle
  push Not at hle
  have hsome := textCover_isSome #U l U hU le_rfl
  rw [textLeast, List.findSome?_eq_none_iff] at h
  rw [h #U (List.mem_range.2 (by omega))] at hsome
  simp at hsome

theorem textMatching_spec : ∀ (n : ℕ) (s : List (Party G)) (l M : List (Finset (Party G))), textMatching n s l = some M →
    (∀ e ∈ M, e ∈ l) ∧ M.Pairwise Disjoint ∧ ∀ i ∈ s, ∃ e ∈ M, i ∈ e := by
  intro n
  induction n with
  | zero =>
    intro s l M h
    cases s with
    | nil => simp [textMatching] at h; subst h; simp
    | cons i s => simp [textMatching] at h
  | succ n ih =>
    intro s l M h
    cases s with
    | nil => simp [textMatching] at h; subst h; simp
    | cons i s =>
      rw [textMatching] at h
      obtain ⟨e, he, hM⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨M', hM', rfl⟩ := Option.map_eq_some_iff.1 hM
      obtain ⟨h1, h2, h3⟩ := ih _ _ _ hM'
      have hel : e ∈ l := (List.mem_filter.1 he).1
      have hie : i ∈ e := by simpa using (List.mem_filter.1 he).2
      refine ⟨fun d hd => ?_, List.pairwise_cons.2 ⟨fun d hd => (mem_among.1 (h1 d hd)).2.symm, h2⟩, fun j hj => ?_⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact hel
        · exact (mem_among.1 (h1 d hd)).1
      · by_cases hje : j ∈ e
        · exact ⟨e, List.mem_cons_self, hje⟩
        · obtain ⟨d, hd, hjd⟩ := h3 j (List.mem_filter.2 ⟨hj, by simpa using hje⟩)
          exact ⟨d, List.mem_cons_of_mem _ hd, hjd⟩

theorem textMatching_isSome : ∀ (n : ℕ) (s : List (Party G)) (l : List (Finset (Party G))) (M : Finset (Finset (Party G))),
    s.length ≤ n → (∀ e ∈ M, e ∈ l) → (M : Set (Finset (Party G))).PairwiseDisjoint id → (∀ i ∈ s, ∃ e ∈ M, i ∈ e) →
    (textMatching n s l).isSome := by
  intro n
  induction n with
  | zero =>
    intro s l M hn _ _ _
    cases s with
    | nil => simp [textMatching]
    | cons i s => simp at hn
  | succ n ih =>
    intro s l M hn hM hd hs
    cases s with
    | nil => simp [textMatching]
    | cons i s =>
      rw [textMatching, List.findSome?_isSome_iff]
      obtain ⟨e, heM, hie⟩ := hs i List.mem_cons_self
      refine ⟨e, List.mem_filter.2 ⟨hM e heM, by simpa using hie⟩, ?_⟩
      rw [Option.isSome_map]
      apply ih _ _ (M.erase e)
      · have : ((i :: s).filter (· ∉ e)).length ≤ s.length := by
          rw [List.filter_cons_of_neg (by simpa using hie)]; exact List.length_filter_le _ _
        simp at hn; omega
      · intro d hdM
        obtain ⟨hde, hdM⟩ := mem_erase.1 hdM
        exact mem_among.2 ⟨hM d hdM, hd (mem_coe.2 hdM) (mem_coe.2 heM) hde⟩
      · exact hd.subset (by simp)
      · intro j hj
        obtain ⟨hj, hje⟩ := List.mem_filter.1 hj
        obtain ⟨d, hdM, hjd⟩ := hs j hj
        refine ⟨d, mem_erase.2 ⟨fun hde => ?_, hdM⟩, hjd⟩
        subst hde; simp [hjd] at hje

theorem covers_iff {l : List (Finset (Party G))} {U : Finset (Party G)} : IsCover l.toFinset U ↔ ∀ e ∈ l, ∃ i ∈ U, i ∈ e := by
  simp only [IsCover, List.mem_toFinset]
  exact forall₂_congr fun e _ => ⟨fun ⟨i, hi⟩ => ⟨i, (mem_inter.1 hi).2, (mem_inter.1 hi).1⟩,
    fun ⟨i, hiU, hie⟩ => ⟨i, mem_inter.2 ⟨hie, hiU⟩⟩⟩

def textSearch : Search G where
  cover l n := (textLeast l n).map List.toFinset
  pairs U l := (textMatching #U (U.sort (· ≤ ·)) l).getD []
  least l n := by
    refine ⟨fun U hU => ?_, fun h U hU => ?_⟩
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hU
      obtain ⟨h1, h2, h3, h4⟩ := textLeast_spec hc
      rw [List.toFinset_card_of_nodup h2]
      refine ⟨⟨covers_iff.2 fun e he => ?_, fun W hW => ?_⟩, h3⟩
      · obtain ⟨i, hi, hie⟩ := h1 e he; exact ⟨i, List.mem_toFinset.2 hi, hie⟩
      · rw [List.toFinset_card_of_nodup h2]; exact h4 W (covers_iff.1 hW)
    · rw [Option.map_eq_none_iff] at h
      exact textLeast_none h U (covers_iff.1 hU)
  holds l U hl hU := by
    obtain ⟨M, hME, hMd, hUM⟩ := cover_matching l.toFinset (fun e he => hl e (List.mem_toFinset.1 he)) U hU
    have hsome := textMatching_isSome #U (U.sort (· ≤ ·)) l M (by simp) (fun e he => List.mem_toFinset.1 (hME he)) hMd
      (fun i hi => by
        obtain ⟨e, he, hie⟩ := mem_biUnion.1 (hUM ((Finset.mem_sort _).1 hi))
        exact ⟨e, he, hie⟩)
    obtain ⟨M', hM'⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨h1, h2, h3⟩ := textMatching_spec _ _ _ _ hM'
    simp only [hM', Option.getD_some]
    exact ⟨fun e he => h1 e he, h2, fun i hi => h3 i ((Finset.mem_sort _).2 hi)⟩
end MoulinHelped

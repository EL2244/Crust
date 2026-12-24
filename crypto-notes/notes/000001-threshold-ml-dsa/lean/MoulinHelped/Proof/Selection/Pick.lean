import MoulinHelped.Proof.Selection.List
import MoulinHelped.Proof.Selection.Plan
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset
variable {G : Setup} (ρ : ℕ)

/-- n - t, the count of parties that a pick may leave out. -/
def places (G : Setup) (ρ : ℕ) : ℤ := #(G.members ρ) - G.minBatch ρ
/-- The marked parties: those named, those in the queue, and the suspects. -/
def Selector.marked (p : Selector G) : Finset (Party G) := (p.blamed ++ p.queue ++ p.suspects).toFinset
/-- The state of the selector after the first two steps of a pick. -/
def Selector.prep (p : Selector G) : Selector G :=
  let p := if p.suspects ≠ [] ∧ min (G.f ρ : ℤ) (places G ρ) / 2 < #p.marked + (apart (among p.disputes p.marked)).length then
    { p with wide := true, suspects := [] } else p
  { p with wide := p.wide ∧ 2 * p.blamed.length < G.f ρ }
def Selector.cand (z : Search G) (p : Selector G) (out : Finset (Party G)) (j : ℕ) :
    Option (List (Finset (Party G)) × List (Party G)) :=
  let pairs := among p.disputes out
  let whole := (apart pairs).take j; let ends := whole.foldr (· ∪ ·) ∅; let rest := among pairs ends
  (z.cover rest (places G ρ - #out - 2 * j)).map fun U => (whole ++ z.pairs U rest, (G.members ρ \ (out ∪ U ∪ ends)).sort (· ≤ ·))
def Selector.outOf (z : Search G) (p : Selector G) : Finset (Party G) :=
  leave p z (places G ρ) p.queue.reverse (p.blamed ++ p.suspects).toFinset

theorem pick_split (p : Selector G) (z : Search G) : p.pick ρ z =
    let q := p.prep ρ; let out := q.outOf ρ z
    let y := (List.range ((apart (among q.disputes out)).length + 1)).reverse.findSome? (q.cand ρ z out)
    (y.filter fun _ => ¬ q.stuck).elim (q, none) fun y =>
      ({ q with matched := y.1, allowed := y.2 }, some (if q.wide then y.2 else y.2.take (G.minBatch ρ))) :=
  rfl

theorem prep_named (p : Selector G) : (p.prep ρ).blamed = p.blamed := by unfold Selector.prep; split_ifs <;> rfl
theorem prep_queue (p : Selector G) : (p.prep ρ).queue = p.queue := by unfold Selector.prep; split_ifs <;> rfl
theorem prep_pairs (p : Selector G) : (p.prep ρ).disputes = p.disputes := by unfold Selector.prep; split_ifs <;> rfl
theorem prep_stuck (p : Selector G) : (p.prep ρ).stuck = p.stuck := by unfold Selector.prep; split_ifs <;> rfl
theorem prep_suspects (p : Selector G) : (p.prep ρ).suspects = [] ∨ ((p.prep ρ).suspects = p.suspects ∧
    ¬ min (G.f ρ : ℤ) (places G ρ) / 2 < #p.marked + (apart (among p.disputes p.marked)).length) := by
  unfold Selector.prep; split_ifs with h
  · exact Or.inl rfl
  · by_cases hs : p.suspects = []
    · exact Or.inl hs
    · exact Or.inr ⟨rfl, fun h' => h ⟨hs, h'⟩⟩

theorem search_isSome (z : Search G) {l : List (Finset (Party G))} {n : ℤ} {U : Finset (Party G)} (hU : IsCover l.toFinset U)
    (hn : (#U : ℤ) ≤ n) : (z.cover l n).isSome := by
  cases h : z.cover l n with
  | some _ => rfl
  | none => have := (z.least l n).2 h U hU; omega
theorem ends_card (l : List (Finset (Party G))) (h2 : ∀ e ∈ l, #e = 2) : #(l.foldr (· ∪ ·) ∅) ≤ 2 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.length_cons]
    have := card_union_le a (l.foldr (· ∪ ·) ∅)
    have ha := h2 a List.mem_cons_self
    have := ih fun e he => h2 e (List.mem_cons_of_mem _ he)
    omega
theorem mem_ends {l : List (Finset (Party G))} {i : Party G} : i ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ e ∈ l, i ∈ e := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

variable {ρ}
theorem coverable {L K : Finset (Party G)} {p : Selector G} (hLK : L ⊆ K) (hK : #K + G.minBatch ρ ≤ #(G.members ρ))
    (hI : p.Inv ρ L) (hH : p.Held ρ K) {M : Finset (Party G)} (h1 : M ⊆ (p.prep ρ).marked) : ∃ U, IsCover (among (p.prep ρ).disputes M).toFinset U ∧ (#M : ℤ) + #U ≤ places G ρ := by
  rw [prep_pairs]
  rcases prep_suspects ρ p with hs | ⟨hs, hc⟩
  ·
    have hMK : M ⊆ K := fun i hi => by
      have := h1 hi
      simp only [Selector.marked, hs, List.append_nil, List.mem_toFinset, List.mem_append, prep_named, prep_queue] at this
      rcases this with h | h
      · exact hLK (hI.named i h).1
      · exact hH.queue i h
    refine ⟨L \ M, fun e he => ?_, ?_⟩
    · obtain ⟨he, hd⟩ := mem_among.1 (List.mem_toFinset.1 he)
      obtain ⟨i, hie, hiL⟩ := not_disjoint_iff.1 (hI.pairs e he).2.2
      exact ⟨i, mem_inter.2 ⟨hie, mem_sdiff.2 ⟨hiL, disjoint_left.1 hd hie⟩⟩⟩
    · have h3 := card_sdiff_add_card L M
      have h4 : #(L ∪ M) ≤ #K := card_le_card (union_subset hLK hMK)
      unfold places; omega
  ·
    have hm : (p.prep ρ).marked = p.marked := by
      simp only [Selector.marked, prep_named, prep_queue, hs]
    rw [hm] at h1
    set A := apart (among p.disputes p.marked)
    have hA2 : ∀ e ∈ A, #e = 2 := fun e he => (hI.pairs e (mem_among.1 ((apart_sublist _).subset he)).1).1
    refine ⟨(p.marked \ M) ∪ A.foldr (· ∪ ·) ∅, fun d hd => ?_, ?_⟩
    · obtain ⟨hd, hdM⟩ := mem_among.1 (List.mem_toFinset.1 hd)
      by_cases hx : Disjoint d (p.marked \ M)
      · have hdm : Disjoint d p.marked := by
          have : p.marked = M ∪ (p.marked \ M) := (union_sdiff_of_subset h1).symm
          rw [this]; exact disjoint_union_right.2 ⟨hdM, hx⟩
        have hne : d.Nonempty := card_pos.1 (by rw [(hI.pairs d hd).1]; omega)
        obtain ⟨a, ha, hda⟩ := apart_meets (mem_among.2 ⟨hd, hdm⟩) hne
        obtain ⟨i, hid, hia⟩ := not_disjoint_iff.1 hda
        exact ⟨i, mem_inter.2 ⟨hid, mem_union_right _ (mem_ends.2 ⟨a, ha, hia⟩)⟩⟩
      · obtain ⟨i, hid, hi⟩ := not_disjoint_iff.1 hx
        exact ⟨i, mem_inter.2 ⟨hid, mem_union_left _ hi⟩⟩
    · have h3 := card_union_le (p.marked \ M) (A.foldr (· ∪ ·) ∅)
      have h4 := ends_card A hA2
      have h5 := card_sdiff_add_card_eq_card h1
      push Not at hc
      have h6 : min (G.f ρ : ℤ) (places G ρ) ≤ places G ρ := min_le_right _ _
      omega

theorem leave_all (z : Search G) {L K : Finset (Party G)} {p : Selector G} (hLK : L ⊆ K) (hK : #K + G.minBatch ρ ≤ #(G.members ρ))
    (hI : p.Inv ρ L) (hH : p.Held ρ K) : ∀ (l : List (Party G)) (out : Finset (Party G)), out ⊆ (p.prep ρ).marked →
    (∀ i ∈ l, i ∈ (p.prep ρ).queue) → let r := leave (p.prep ρ) z (places G ρ) l out
    out ⊆ r ∧ r ⊆ (p.prep ρ).marked ∧ ∀ i ∈ l, i ∈ r := by
  intro l
  induction l with
  | nil => intro out h1 _; exact ⟨subset_rfl, h1, by simp⟩
  | cons i l ih =>
    intro out h1 hl
    have hi : insert i out ⊆ (p.prep ρ).marked := insert_subset (by
      simp only [Selector.marked, List.mem_toFinset, List.mem_append]; exact Or.inl (Or.inr (hl i List.mem_cons_self))) h1
    obtain ⟨U, hU, hn⟩ := coverable hLK hK hI hH hi
    have hs := search_isSome z hU (by omega : (#U : ℤ) ≤ places G ρ - #(insert i out))
    simp only [leave, hs, if_true]
    obtain ⟨r1, r2, r3⟩ := ih (insert i out) hi fun j hj => hl j (List.mem_cons_of_mem _ hj)
    refine ⟨(subset_insert _ _).trans r1, r2, fun j hj => ?_⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact r1 (mem_insert_self _ _)
    · exact r3 j hj

theorem pickSome : PickSome := by
  intro G ρ L K p hG hne hLK hKon hL hK hI hH z
  have hout := leave_all z hLK hK hI hH (p.prep ρ).queue.reverse ((p.prep ρ).blamed ++ (p.prep ρ).suspects).toFinset
    (by intro i hi; simp only [Selector.marked, List.mem_toFinset, List.mem_append] at hi ⊢; tauto)
    (fun i hi => List.mem_reverse.1 hi)
  obtain ⟨o1, o2, o3⟩ := hout
  rw [pick_split]
  simp only []
  set q := p.prep ρ with hq
  set out := q.outOf ρ z with hout'
  obtain ⟨U, hU, hn⟩ := coverable hLK hK hI hH o2
  have h0 : (q.cand ρ z out 0).isSome := by
    simp only [Selector.cand, List.take_zero, List.foldr_nil, among_empty, Option.isSome_map]
    exact search_isSome z hU (by have : (#out : ℤ) + #U ≤ places G ρ := hn; omega)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.findSome?_isSome_iff.2 ⟨0, by simp, h0⟩ :
    ((List.range ((apart (among q.disputes out)).length + 1)).reverse.findSome? (q.cand ρ z out)).isSome)
  have hst : q.stuck = false := by rw [hq, prep_stuck]; exact hH.stuck
  rw [hy]
  simp only [Option.filter, hst, Bool.false_eq_true, not_false_eq_true, decide_true, if_true, Option.elim]
  refine ⟨_, rfl, fun i hi hS => ?_⟩
  obtain ⟨j, -, hj⟩ := List.exists_of_findSome?_eq_some hy
  simp only [Selector.cand] at hj
  obtain ⟨V, -, rfl⟩ := Option.map_eq_some_iff.1 hj
  have hiq : i ∈ out := o3 i (List.mem_reverse.2 (by rw [hq, prep_queue]; exact hi))
  have hmem : i ∈ (G.members ρ \ (out ∪ V ∪ ((apart (among q.disputes out)).take j).foldr (· ∪ ·) ∅)).sort (· ≤ ·) := hS
  simp [hiq] at hmem
end MoulinHelped

import MoulinMajority.Proof.Selection.MidPick
import MoulinMajority.Proof.Selection.SmallStep
noncomputable section
namespace MoulinMajority.Bound
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem note_shape2 (p1 : Selector G) (S : List (Party G)) (y : Finding G) (hw : p1.wide = false) :
    (Selector.note ρ p1 S y).queue = p1.queue.filter (· ∉ y.silent) ++ y.silent ∧
    ((∃ ex, (Selector.note ρ p1 S y).suspects = p1.suspects ++ ex ∧ (Selector.note ρ p1 S y).wide = false ∧
      (ex = [] ∨ ∃ v c, (noteJ ρ p1 S y).2 = some v ∧ decode ρ v S = some c ∧ ex = off ρ v c S) ∧
      ∀ v, (noteJ ρ p1 S y).2 = some v → ¬ p1.blamed.length < (noteJ ρ p1 S y).1.length →
        ∃ c, decode ρ v S = some c ∧ ex = off ρ v c S) ∨
    ((Selector.note ρ p1 S y).suspects = [] ∧ (Selector.note ρ p1 S y).wide = true)) := by
  unfold Selector.note
  dsimp only
  split
  · rename_i hnone
    refine ⟨rfl, Or.inl ⟨[], by simp, hw, Or.inl rfl, fun v hv _ => ?_⟩⟩
    exfalso; have : (noteJ ρ p1 S y).2 = none := hnone
    rw [hv] at this; simp at this
  · rename_i v hnv
    simp only [hw, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hg
    · exact ⟨rfl, Or.inl ⟨[], by simp, rfl, Or.inl rfl, fun v' _ hng => absurd hg hng⟩⟩
    · split
      · rename_i c hc
        refine ⟨rfl, Or.inl ⟨off ρ v c S, rfl, rfl, Or.inr ⟨v, c, hnv, hc, rfl⟩, fun v' hv' _ => ?_⟩⟩
        have : v' = v := by
          have h' : (noteJ ρ p1 S y).2 = some v := hnv
          rw [hv'] at h'; exact Option.some.inj h'
        subst this; exact ⟨c, hc, rfl⟩
      · exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

def clean (p : Selector G) : Selector G := { p with suspects := [] }

theorem note_narrow {L K : Finset (Party G)} {p : Selector G} {z : Search G} {W S : List (Party G)} {y : Finding G} (b : Bool)
    (hG : G.Ok) (hne : (G.members ρ).Nonempty) (hLK : L ⊆ K) (hK : #K + G.threshold ρ ≤ #(G.members ρ)) (hI : p.Inv ρ L)
    (hH : p.Held ρ K) (hw : p.wide = false) (hnt : ¬ (p.suspects ≠ [] ∧ min (G.f ρ : ℤ) (places G ρ) / 2 < p.count))
    (hfit : #p.marked + 2 * (apart (among p.disputes p.marked)).length ≤ #(G.members ρ) - G.threshold ρ)
    (hD : FailOn ρ z p W S) (hy : y.TrueOn ρ L K W S) :
    ((Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).wide = false ∧
      p.count ≤ (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).count ∧
      (y.Nonempty → p.count < (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).count) ∧
      (p.suspects = [] → (clean p).count ≤ (clean (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y)).count)) ∨
    ((Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).wide = true ∧
      (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).suspects = [] ∧
      (p.suspects = [] → p.count ≤ (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).count)) := by
  have hb := roster_bounds hG hne
  have hpick := pick_flat (ρ := ρ) z hLK hK hI hH hnt hfit
  have hnw : (narrowed ρ p).wide = false := by simp [narrowed, hw]
  set A := apart (among p.disputes p.marked) with hA
  set X := p.marked ∪ A.foldr (· ∪ ·) ∅ with hX
  have hSX : S <+: (G.members ρ \ X).sort (· ≤ ·) := by have h := hD.2.2; rw [hpick] at h; exact h
  have hSmem : ∀ i ∈ S, i ∈ G.members ρ ∧ i ∉ p.marked ∧ i ∉ A.foldr (· ∪ ·) ∅ := by
    intro i hi
    have := (Finset.mem_sort _).1 (hSX.subset hi)
    simp only [hX, mem_sdiff, mem_union, not_or] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hWS : ∀ i ∈ W, i ∈ S := fun i hi => hD.2.1.subset hi
  have hSm : Disjoint S.toFinset p.marked := by
    rw [disjoint_left]; intro i hi; exact (hSmem i (List.mem_toFinset.1 hi)).2.1
  have hSA : Disjoint S.toFinset (A.foldr (· ∪ ·) ∅) := by
    rw [disjoint_left]; intro i hi; exact (hSmem i (List.mem_toFinset.1 hi)).2.2
  have hSP : ∀ e ∈ p.disputes, ¬ e ⊆ S.toFinset := by
    intro e he hsub
    by_cases hd : Disjoint e p.marked
    · obtain ⟨d, hd', hed⟩ := apart_meets (mem_among.2 ⟨he, hd⟩) (card_pos.1 (by rw [(hI.pairs e he).1]; omega))
      obtain ⟨i, hie, hid⟩ := not_disjoint_iff.1 hed
      exact disjoint_left.1 hSA (hsub hie) (mem_ends.2 ⟨d, hd', hid⟩)
    · obtain ⟨i, hie, him⟩ := not_disjoint_iff.1 hd
      exact disjoint_left.1 hSm (hsub hie) him
  rw [hpick]; dsimp only
  set p1 : Selector G := { ({ narrowed ρ p with matched := A ++ z.pairs ∅ [], allowed := (G.members ρ \ X).sort (· ≤ ·) } :
    Selector G) with failed := b } with hp1
  have hw1 : p1.wide = false := hnw
  obtain ⟨hQ, hcases⟩ := note_shape2 (ρ := ρ) p1 W y hw1
  obtain ⟨l, hl, hlS, hlnames, hl0⟩ := noteJ_named (ρ := ρ) p1 W S y hWS (fun i hi => (hy.1 i hi).1) hH.few
    fun e he => (hy.2.1 e he).2.1
  have hN : (Selector.note ρ p1 W y).blamed = p.blamed ++ l := by rw [(note_fields ρ p1 W y).1]; exact hl
  obtain ⟨r, hr, hry⟩ := foldl_addNew_append y.disputes p1.disputes
  have hP : (Selector.note ρ p1 W y).disputes = p.disputes ++ r := by rw [(note_fields ρ p1 W y).2.1]; exact hr
  have hQ' : (Selector.note ρ p1 W y).queue = p.queue ++ y.silent := by
    rw [hQ]; congr 1
    exact List.filter_eq_self.2 fun i hi => by
      have : i ∉ y.silent := fun hs' => (hSmem i (hy.2.2.1.2 i hs').1).2.1 (mem_marked.2 (Or.inr (Or.inl hi)))
      simpa using this
  have hlsil : ∀ i ∈ l ++ y.silent, i ∈ S.toFinset := fun i hi => by
    rcases List.mem_append.1 hi with h | h
    · exact List.mem_toFinset.2 (hlS i h)
    · exact List.mem_toFinset.2 (hy.2.2.1.2 i h).1
  have hrS : ∀ e ∈ r, e ⊆ S.toFinset := fun e he => (hy.2.1 e (hry e he)).2.1
  rcases hcases with ⟨ex, hXs, hW, hex1, hex2⟩ | ⟨hXs, hW⟩
  · left
    have hexS : ∀ i ∈ ex, i ∈ S := by
      rcases hex1 with rfl | ⟨v, c, -, -, rfl⟩
      · simp
      · intro i hi; exact hWS i (List.mem_filter.1 hi).1
    have hcount := count_after (S := S.toFinset) hN hQ' hXs hP
      (fun i hi => by
        simp only [List.mem_append] at hi
        rcases hi with (h | h) | h
        · exact List.mem_toFinset.2 (hlS i h)
        · exact List.mem_toFinset.2 (hy.2.2.1.2 i h).1
        · exact List.mem_toFinset.2 (hexS i h)) hrS hSm hSA
    refine ⟨hW, hcount.1, fun hsome => hcount.2 ?_, fun hs0 => ?_⟩
    · by_contra hcon
      push Not at hcon
      obtain ⟨hnil, hdis⟩ := hcon
      simp only [List.append_eq_nil_iff] at hnil
      obtain ⟨⟨rfl, hsil⟩, rfl⟩ := hnil
      have hJ1 : (noteJ ρ p1 W y).1 = p.blamed := by rw [hl, List.append_nil]; rfl
      have hSf : W.filter (· ∉ p.blamed) = W := List.filter_eq_self.2 fun i hi => by
        have := (hSmem i (hWS i hi)).2.1; simp only [mem_marked, not_or] at this; simpa using this.1
      rcases hsome with hn | hp | hsl | hm
      · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hn
        have := hlnames i hi (fun h' => (hSmem i (hy.1 i hi).1).2.1 (mem_marked.2 (Or.inl h')))
        simp at this
      · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hp
        have heP : e ∈ (Selector.note ρ p1 W y).disputes := by
          rw [(note_fields ρ p1 W y).2.1]; exact ((foldl_addNew y.disputes p1.disputes).2 e).2 (Or.inr he)
        rw [hP] at heP
        rcases List.mem_append.1 heP with h | h
        · exact hSP e h (hy.2.1 e he).2.1
        · exact hdis e h (disjoint_of_subset_left (hy.2.1 e he).2.1 hSm)
      · exact hsl hsil
      · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hm
        have hmis := (hy.2.2.2 x hx).2
        cases hv : (noteJ ρ p1 W y).2 with
        | none =>
          have hnn := hl0 rfl
          have := noteJ_none p1 W y hx hv (by rw [hJ1, hnn]; rfl)
          rw [hnn, show W.filter (· ∉ p1.blamed) = W from hSf, hmis] at this; simp at this
        | some v =>
          obtain ⟨c, hc, hexv⟩ := hex2 v hv (by rw [hJ1]; exact lt_irrefl _)
          obtain ⟨-, -, -, -, hfit'⟩ := noteJ_value p1 W y hv
          rw [hJ1, hSf] at hfit'
          exact off_ne_nil hfit' c hexv.symm
    · have hm0 : (clean p).marked = p.marked := by simp [clean, Selector.marked, hs0]
      have hc := count_after (p := clean p) (p' := clean (Selector.note ρ p1 W y)) (S := S.toFinset) (ex := [])
        (by simpa [clean] using hN) (by simpa [clean] using hQ') (by simp [clean]) (by simpa [clean] using hP)
        (fun i hi => by simp only [List.append_nil] at hi; exact hlsil i hi) hrS (by rw [hm0]; exact hSm)
        (by have : (clean p).disputes = p.disputes := rfl; rw [this, hm0]; exact hSA)
      exact hc.1
  · right
    refine ⟨hW, hXs, fun hs0 => ?_⟩
    have hc := count_after (S := S.toFinset) (ex := []) hN hQ' (by rw [hXs]; simp [hs0]) hP
      (fun i hi => by simp only [List.append_nil] at hi; exact hlsil i hi) hrS hSm hSA
    exact hc.1
end MoulinMajority.Bound

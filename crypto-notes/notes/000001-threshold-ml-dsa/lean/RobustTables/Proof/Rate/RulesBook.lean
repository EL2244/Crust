import RobustTables.Proof.Rate.Plan
import MoulinTables.Proof.Use.Once

/-! # One act of the book: complete lists, marks and revealed items -/
noncomputable section
namespace RobustTables.Rate.Keep
open Common Common.KeyOnly MoulinTables Finset Function Classical Book
variable {p : Profile} {C C' : Finset p.Party} {Q : ℕ} {k : Public} {B : Book p}

/-- The list has a record. -/
def Noted (B : Book p) (l : Listing p) : Prop := ∃ r, B.records l.coin = some r ∧ r.list = l
/-- The record of complete lists after a call. -/
def grown (L : Finset (Listing p)) : Ask p → Finset (Listing p) | .complete l => insert l L | _ => L
/-- Commit and a complete list name no item of `S`, and a complete list has at most 16 positions. -/
def Avoids (S : Set Item) : Ask p → Prop | .commit a .. => .attempt a ∉ S | .complete l => l.positions.length ≤ 16 ∧ ∀ y ∈ l.items, y ∉ S | _ => True
abbrev lister (p : Profile) (S : Set Item) : Monitor p := ⟨Finset (Listing p), fun _ _ => True, fun _ => Avoids S, fun L x _ L' => L' = grown L x⟩
/-- The lists in `L` are those with a record, and each mark lies on an item of `M`. -/
def Both (M : Set Item) (B : Book p) (L : Finset (Listing p)) : Prop := (∀ l, l ∈ L ↔ Noted B l) ∧ ∀ j y, B.mark j y ≠ none → y ∈ M

variable {S M : Set Item} {L : Finset (Listing p)}
theorem Both.marks (h : Both M B L) {B' : Book p} (r : B'.records = B.records) (m : ∀ j y, B'.mark j y ≠ none → B.mark j y ≠ none ∨ y ∈ M) : Both M B' L :=
  ⟨fun l => (h.1 l).trans (by rw [Noted, Noted, r]), fun j y e => (m j y e).elim (h.2 j y) id⟩
theorem Both.leave (h : Both M B L) (j n keep) : Both M (B.leave j n keep) L := h.marks rfl fun l y e => .inl <| by
  rw [leave_mark] at e
  split_ifs at e with a
  · rcases a with ⟨rfl, a | a⟩ <;> simp [a]
  · rcases a with ⟨rfl, a | a⟩ <;> simp [a]
  · exact e
theorem Both.note (h : Both M B L) {n r r'} (hr : B.records n = some r) (e : r'.list = r.list) : Both M (B.note n r') L := by
  refine ⟨fun l => (h.1 l).trans ?_, h.2⟩
  simp only [Noted, note_records]
  split_ifs with z
  · simp [z, hr, e]
  · rfl
theorem pick_still (l : Listing p) (κ i) : Abides (lister p S) (fun _ L' => L' = L) (pick k l κ i) L := by
  unfold pick
  split
  · rfl
  · simp only [digest, Abides.seq_iff, Abides.map_iff, Abides.vault_iff, Abides.hash_iff, Abides.pure_iff]
    refine ⟨trivial, fun y u' e a _ b _ => ?_⟩
    subst e
    refine (Abides.each (M := lister p S) _ (fun _ _ => True) fun j => ?_).mono fun v _ e => e.1
    simp only [challengeOf, Abides.seq_iff, Abides.map_iff, Abides.hash_iff, Abides.pure_iff]
    exact fun _ _ o _ => ⟨trivial, trivial⟩
theorem mapM_still {α β : Type} {f : α → Code p β} (h : ∀ a, Abides (lister p S) (fun _ L' => L' = L) (f a) L) (l : List α) :
    Abides (lister p S) (fun _ L' => L' = L) (l.mapM f) L :=
  Abides.mapM (M := lister p S) f (fun _ _ L' => L' = L) (fun a _ _ _ e => e ▸ h a) l [] L rfl

/-- One act names no revealed item, and keeps the record of lists and the bound on marks. -/
theorem act_lists (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (s : B.Sound C C') (h : Both M B L) (apart : ∀ y ∈ M, y ∉ S) (x : Call p)
    (hold : ∀ j y, x = .hold j y → y ∈ M) (commit : ∀ a u, x = .commit a u → .attempt a ∈ M) :
    Abides (lister p S) (fun o L => Both M o.2 L) (B.act C C' Q k x) L := by
  cases x with
  | key => exact h
  | nonce | kit | coin =>
    simp only [Book.act, Abides.ite_iff, Abides.map_iff, Abides.pure_iff, Abides.vault_iff]
    exact ⟨fun _ => h, fun _ => ⟨trivial, fun _ _ e => e ▸ h⟩⟩
  | commit a u =>
    simp only [Book.act, Abides.ite_iff, Abides.map_iff, Abides.pure_iff, Abides.vault_iff]
    exact ⟨fun _ => ⟨apart _ (commit a u rfl), fun _ _ e => e ▸ h⟩, fun _ => h⟩
  | plus => simp only [Book.act, Abides.map_iff, Abides.vault_iff]; exact ⟨trivial, fun _ _ e => e ▸ h⟩
  | hold j y =>
    simp only [Book.act, Abides.pure_iff]
    split_ifs
    · refine h.marks rfl fun l z e => ?_
      rw [setMarks_mark] at e
      split_ifs at e with a
      · subst a
        by_cases b : z = y
        · exact .inr (b ▸ hold l y rfl)
        · exact .inl (by rwa [update_of_ne b] at e)
      · exact .inl e
    · exact h
  | take j a w =>
    simp only [Book.act, Abides.pure_iff]
    split_ifs with c
    · refine h.marks rfl fun l z e => .inl ?_
      replace e : (B.setMarks j (update (B.mark j) (.attempt a) (some .free))).mark l z ≠ none := e
      rw [setMarks_mark] at e
      split_ifs at e with a'
      · subst a'
        by_cases b : z = .attempt a
        · simp [b, c.1]
        · rwa [update_of_ne b] at e
      · exact e
    · exact h
  | list j l =>
    simp only [Book.act, Abides.ite_iff, Abides.map_iff, Abides.pure_iff, Abides.vault_iff]
    refine ⟨fun e => ?_, fun _ => h⟩
    have t : B.Lists j l := ⟨⟨e.1, e.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.1⟩, e.2.2.1, e.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.1⟩
    have h' : Both M (B.listed j l) L := h.marks rfl fun i z e => .inl <| by
      rw [listed_mark] at e
      split_ifs at e with a b c
      · simp [a, b, t.coin]
      · simp [a, t.items z c]
      · exact a ▸ e
      · exact e
    refine ⟨fun a => ⟨⟨t.valid.2.2.2.1, fun y hy => apart y (h.2 j y (by simp [t.items y hy]))⟩, fun κ _ e => e ▸ ⟨fun l' => ?_, h'.2⟩⟩, fun _ => h'⟩
    have un := s.untossed ok hC hf t a
    show l' ∈ insert l L ↔ ∃ r, ((B.listed j l).note l.coin _).records l'.coin = some r ∧ r.list = l'
    rw [mem_insert, h.1, Noted, note_records]
    split_ifs with z
    · simp [z, un, eq_comm]
    · exact or_iff_right fun e => z (e ▸ rfl)
  | step j n toss reply more =>
    simp only [Book.act, Abides.elim_iff, Abides.ite_iff, Abides.seq_iff, Abides.pure_iff]
    refine ⟨fun _ => h, fun o ho => ⟨fun e => ?_, fun _ => h⟩⟩
    refine (mapM_still (pick_still _ _) _).mono fun picks L' e => ?_
    rw [show L' = L from e]
    refine ⟨fun _ => h.leave .., fun _ => ?_⟩
    have h' : Both M (B.stepped j n o toss reply more (picks.filterMap id)) L := h.marks rfl fun i z e => .inl <| by
      rw [stepped_mark] at e
      split_ifs at e with a
      · obtain ⟨rfl, x, hx, rfl⟩ := a
        obtain ⟨t, -, -, ht⟩ := mem_new.1 hx
        simp [((s.opened i n o ho).2.2.2.2.2 t x ht).2]
      · exact e
    refine ⟨fun _ => h', fun r hr => ⟨fun _ => (mapM_still (f := fun x : Position × MoulinCores.Chal => vault (.mask x.1.attempt x.1.kit x.2))
      (fun _ => (Abides.vault_iff _).2 ⟨trivial, fun _ _ e => e⟩) _).mono fun D _ e => ?_, fun _ => h'⟩⟩
    exact e ▸ h'.note hr rfl
  | ask n =>
    simp only [Book.act, Abides.elim_iff, Abides.pure_iff]
    refine ⟨fun _ => h, fun r hr => ?_⟩
    split
    · simp only [Abides.ite_iff, Abides.map_iff, Abides.pure_iff, Abides.vault_iff]
      exact ⟨fun _ => ⟨trivial, fun _ _ e => e ▸ h.note hr rfl⟩, fun _ => h⟩
    · exact h
  | reclaim j n i =>
    simp only [Book.act, Abides.pure_iff]
    split
    · split_ifs
      exacts [h.leave .., h]
    · exact h
  | close j n => exact h.leave ..
  | spend j y =>
    simp only [Book.act, Abides.pure_iff]
    split
    · exact h.leave ..
    · exact h.leave ..
    · next m _ _ e =>
      refine h.marks rfl fun l z a => .inl ?_
      rw [setMarks_mark] at a
      split_ifs at a with b
      · subst b
        by_cases c : z = y
        · simp [c, e]
        · rwa [update_of_ne c] at a
      · exact a
    · exact h
  | restart j =>
    refine h.marks rfl fun l z a => .inl ?_
    replace a : (B.setMarks j fun y => (B.mark j y).map fun _ => .spent).mark l z ≠ none := a
    rw [setMarks_mark] at a
    split_ifs at a with b
    · subst b; simpa using a
    · exact a

end RobustTables.Rate.Keep

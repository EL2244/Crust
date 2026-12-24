import LargeTables.Proof.Wire.Ends.Always.Sends

/-! # The turns that post nothing -/
noncomputable section
namespace LargeTables.Wire.Ends.Always
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position KeyTest)
open LargeTables.Signer.Using (setMarks_mark)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {s : State R} {B : Rec R} (h : Inv g C C' key s B)
include h

theorem inv_calm {B₁ : Book p} (c : Calm C (fun _ _ => True) s.desk.book B₁) {T} (gr : Grown s.desk.shifts T) :
    Inv g C C' key (s.onDesk { s.desk with book := B₁, shifts := T }) B := h.fades c.fades c.key rfl c.made c.old rfl c.committed gr
theorem inv_calm' {B₁ : Book p} (c : Calm C (fun _ _ => True) s.desk.book B₁) : Inv g C C' key (s.onBook B₁) B := inv_calm h c (.refl _)

theorem inv_key {r} (e : r ∈ (asks g C Q key s .key).support) : Inv g C C' key r.2 B := by
  rcases asks_key e with e | ⟨z, e⟩ <;> rw [e]
  · exact h
  obtain ⟨k, F⟩ := h
  refine ⟨⟨k.loc.grow rfl rfl rfl (fun _ e => e) fun _ e => e, fun x a => ?_, k.marks, fun a => ((k.shared a).1 z).elim, k.named, k.unmade, k.committed, k.picks⟩,
    F.frame k (.book (fun a => (a z).elim) rfl rfl rfl (fun _ _ => rfl) (.refl _)) rfl rfl fun _ _ _ e => e⟩
  change (if _ then _ else _) = _ at a
  split_ifs at a; exact (Option.some.inj a).symm

theorem inv_share (y) (z : s.desk.book.key ≠ none ∧ ¬ s.shared) : Inv g C C' key
    { s with shared := True, desk := { s.desk with mine := fun j => { s.desk.mine j with key := keyPoints C' 0 y j } } } B := by
  obtain ⟨k, F⟩ := h
  have no (x) (e : s.named x ≠ none) : False := z.2 (k.of_named e).2.1
  exact ⟨⟨k.loc, k.keyed, k.marks, fun _ => ⟨z.1, y, fun _ => rfl⟩, fun x m seen e => (no x (by simp [show s.named x = _ from e])).elim, k.unmade, k.committed, k.picks⟩,
    F.frame k ⟨fun _ => rfl, fun x e => (no x e).elim, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, .refl _⟩ rfl rfl fun _ _ _ e => e⟩

theorem inv_make {y r} (e : r ∈ (asks g C Q key s (making y)).support) : Inv g C C' key r.2 B := by
  rcases asks_make e with e | ⟨z, V, d, e⟩ <;> rw [e]
  · exact h
  obtain ⟨k, F⟩ := h
  have ne {x} (a : x ∈ s.desk.book.made) : y ≠ x := by rintro rfl; exact z a
  refine ⟨⟨k.loc.grow rfl rfl rfl (Set.subset_insert ..) fun _ e => e, k.keyed, k.marks, k.shared, fun x m seen e => ?_, ⟨fun a e => ?_, fun a e => ?_⟩,
    k.committed, k.picks⟩, F.frame k ⟨fun _ => rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩, fun a e => d.1 a (ne e), fun a e => d.2.1 a (ne e), fun a e => d.2.2 a (ne e),
      fun _ _ => rfl, .refl _⟩ rfl rfl fun _ _ _ e => e⟩
  · obtain ⟨a, b, c, u, w⟩ := k.named x m seen e
    exact ⟨a, b, c, u.trans (Set.subset_insert ..), w⟩
  · exact (d.1 a (by rintro rfl; exact e (Set.mem_insert ..))).1.trans (k.unmade.1 a fun x => e (Set.mem_insert_of_mem _ x))
  · exact (d.2.1 a (by rintro rfl; exact e (Set.mem_insert ..))).trans (k.unmade.2 a fun x => e (Set.mem_insert_of_mem _ x))

theorem inv_name {j y} (z : Tested C s.desk.book s.shared (s.named y.item = none) j y) :
    Inv g C C' key (s.name C' y) B ∧ (s.name C' y).named y.item ≠ none ∧ (s.name C' y).desk.book = s.desk.book := by
  unfold State.name
  split_ifs with n
  swap
  · exact ⟨h, n, rfl⟩
  obtain ⟨k, F⟩ := h
  have ne {x} (e : s.named x ≠ none) : x ≠ y.item := by rintro rfl; exact e n
  refine ⟨⟨⟨k.loc, k.keyed, fun l x e => ?_, fun a => ⟨(k.shared a).1, (k.shared a).2.imp fun _ b c => (learn_key ..).trans (b c)⟩, fun x m seen e => ?_,
    k.unmade, k.committed, k.picks⟩, F.frame k ⟨fun _ => rfl, fun x e => ⟨update_of_ne (ne e) .., fun c => only_learn y (ne e) ..⟩, fun _ _ => ⟨rfl, rfl⟩,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, .refl _⟩ rfl rfl fun _ _ _ e => e⟩, by simp, rfl⟩
  · have := k.marks l x e
    show update s.named _ _ x ≠ none
    rwa [update_of_ne (ne this)]
  · change update s.named _ _ x = _ at e
    by_cases a : x = y.item
    · subst a
      rw [update_self] at e
      cases e
      exact ⟨rfl, z.2.2.2.2 n, z.2.2.1, subset_rfl, z.2.1, fun c => only_learn_self y _ _ _ c (learn_key ..).symm⟩
    · rw [update_of_ne a] at e
      obtain ⟨rfl, b, c, u, w, o⟩ := k.named x m seen e
      exact ⟨rfl, b, c, u, w, fun c => (only_learn y a ..).trans ((o c).trans (only_learn_self m _ _ _ c (learn_key ..).symm))⟩

theorem inv_mark {j y} (z : j ∉ C ∧ y ∈ s.desk.book.made ∧ s.desk.book.mark j y = none) (n : s.named y ≠ none) :
    Inv g C C' key (s.onBook (still C Q s.desk.book (.hold j y))) B := by
  obtain ⟨k, F⟩ := h
  obtain ⟨k₀, hk⟩ := Option.ne_none_iff_exists'.1 (k.of_named n).2.2
  rw [still_act hk rfl]
  dsimp only
  rw [if_pos z]
  suffices ∀ m, (∀ a, y = .attempt a → m ≠ .free) → Inv g C C' key (s.onBook (s.desk.book.setMarks j (update (s.desk.book.mark j) y (some m)))) B from
    this _ (by rintro a rfl; nofun)
  intro m hf
  have f := Fades.one (m := m) k.loc s.desk.book.took ⟨z.1, z.2.1⟩ (fun _ => by rw [z.2.2]; nofun) (by rw [z.2.2]; nofun) fun a e u => (hf a e u).elim
  refine ⟨⟨k.loc.fades f, k.keyed, fun l x e => ?_, k.shared, k.named, k.unmade, ⟨fun l a e => (k.committed.1 l a e).imp id (f.kept _ _), k.committed.2⟩, k.picks⟩,
    F.frame k (.book (fun _ => rfl) rfl rfl rfl (fun _ _ => rfl) (.refl _)) rfl rfl fun _ _ _ e => e⟩
  change (s.desk.book.setMarks j _).mark l x ≠ none at e
  rw [setMarks_mark] at e
  by_cases a : x = y
  · exact a ▸ n
  · refine k.marks l x ?_
    split_ifs at e with b
    · subst b; rwa [update_of_ne a] at e
    · exact e
theorem inv_hold {j y} (z : Tested C s.desk.book s.shared (s.named y.item = none) j y) :
    Inv g C C' key ((s.name C' y).onBook (still C Q s.desk.book (.hold j y.item))) B := by
  obtain ⟨a, b, c⟩ := inv_name h z
  rw [← c]
  exact inv_mark a (by rw [c]; exact ⟨z.1, z.2.2.1, z.2.2.2.1⟩) b

end LargeTables.Wire.Ends.Always

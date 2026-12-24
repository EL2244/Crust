import MoulinCores.Proof.Reader.Basic

/-! # Acts that only spend, free or drop items, fail batches and move phases -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {C : Finset p.Party} {B : Book p} {s : Seen p}

/-- The allowed moves of the state of an item. -/
def Reader.Fades (h h' : Option Hold) : Prop := h' = h ∨ h' = none ∨ (h ≠ none ∧ h' = some .dropped) ∨
  (∃ a, h = some (.bound a)) ∧ (h' = some .free ∨ h' = some .spent) ∨ h = some .free ∧ h' = some .spent
/-- What the invariant asks of a phase. -/
def Book.Fits (B : Book p) (j : p.Party) (a : Name) (t : Option (Phase × View)) : Prop :=
  ∀ ph v, t = some (ph, v) → B.status j a.1 = .passed ∧ (∃ r, B.Tries a r) ∧ B.releases a j = none ∧ B.Stands j a v ph

open Reader
theorem Inv.decay (h : Inv C B s) (H : p.Party → Item p → Option Hold) (S : p.Party → ℕ → Status)
    (P : p.Party → Name → Option (Phase × View))
    (hs : ∀ l n, S l n = B.status l n ∨ B.status l n = .joined ∧ S l n = .failed) (hh : ∀ l y, Fades (B.held l y) (H l y))
    (hp : ∀ l a, B.Fits l a (P l a)) : Inv C { B with held := H, status := S, phase := P } s := by
  have pa {l n} : B.status l n = .passed ↔ S l n = .passed := by rcases hs l n with e | ⟨e, e'⟩ <;> simp [*]
  have id {l n} : S l n ≠ .idle ↔ B.status l n ≠ .idle := by rcases hs l n with e | ⟨e, e'⟩ <;> simp [*]
  have fin {l y} (f : B.Final l y) : Book.Final { B with held := H, status := S, phase := P } l y := by
    refine ⟨pa.1 f.1, ?_⟩
    have := hh l y; have := f.2
    show H l y = _ ∨ H l y = _ ∨ H l y = _
    unfold Fades at *; grind
  obtain ⟨hs', hl, hm⟩ := h
  refine ⟨{ hs' with
    joined := fun l n e => ?_, passed := fun l n e => hs'.passed l n (pa.2 e), spoiled := fun n e => ?_, held := fun l y e => ?_
    pending := fun l a r b ha e => ?_, phase := fun j a ph v e => ?_, tops := fun a j e => pa.1 (hs'.tops a j e)
    opens := fun a s j v e => ?_, releases := fun a j v e => ?_ },
    { hl with begun := fun a e => (hl.begun a e).imp fun l => pa.1 },
    { hm with spent := fun κ e => (hm.spent κ e).imp fun c hc => ⟨hc.1, fun l e => fin (hc.2 l e)⟩ }⟩
  · obtain ⟨r, a, b, c⟩ := hs'.joined l n (id.1 e)
    exact ⟨r, a, b, fun y hy => ⟨pa.1 (c y hy).1, (c y hy).2⟩⟩
  · obtain ⟨r, a, b, c, d⟩ := hs'.spoiled n e
    exact ⟨r, a, b, fun l e => id.2 (c l e), fun l e => d l (pa.2 e)⟩
  · have : B.held l y ≠ none := by
      have := hh l y; have : H l y ≠ none := e
      unfold Fades at *; grind
    exact ⟨pa.1 (hs'.held l y this).1, (hs'.held l y this).2⟩
  · have e' : B.status l a.1 = .joined ∨ B.status l a.1 = .failed := by
      have := hs l a.1; have : S l a.1 = .joined ∨ S l a.1 = .failed := e
      grind
    obtain ⟨x, y⟩ := hs'.pending l a r b ha e'
    refine ⟨?_, y⟩
    have := hh l (.block (r.blockAt a.1 a.2 b))
    show H l _ = _ ∨ H l _ = _ ∨ H l _ = _
    unfold Fades at *; grind
  · obtain ⟨a, b⟩ := hp j a ph v e
    exact ⟨pa.1 a, b⟩
  · obtain ⟨a, b, c, d, r, f, g, i⟩ := hs'.opens a s j v e
    exact ⟨a, b, c, d, r, f, fun b e => fin (g b e), fun e => ⟨fin (i e).1, (i e).2⟩⟩
  · obtain ⟨a, r, f, g⟩ := hs'.releases a j v e
    exact ⟨a, r, f, fin g⟩

theorem Inv.fits (h : Inv C B s) (l a) : B.Fits l a (B.phase l a) := fun ph v e => h.sound.phase l a ph v e
theorem Book.fits_none (B : Book p) (l a) : B.Fits l a none := fun _ _ e => nomatch e
theorem Reader.fades_refl (h) : Fades h h := .inl rfl

theorem Inv.setPhase (h : Inv C B s) {j a t} (ht : B.Fits j a t) : Inv C (B.setPhase j a t) s :=
  h.decay B.held B.status (B.setPhase j a t).phase (fun _ _ => .inl rfl) (fun _ _ => fades_refl _) fun l a' => by
    rw [Book.setPhase_phase]; split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e; exact ht
    · exact h.fits l a'
theorem Inv.mark (h : Inv C B s) {j P t} (ht : ∀ y, P y → Fades (B.held j y) (some t)) : Inv C (B.mark j P t) s :=
  h.decay (B.mark j P t).held B.status B.phase (fun _ _ => .inl rfl) (fun l y => by
    rw [Book.mark_held]; split_ifs with e
    · obtain ⟨rfl, e⟩ := e; exact ht y e
    · exact fades_refl _) h.fits
theorem Inv.close (h : Inv C B s) (j a) : Inv C (B.close j a) s :=
  (h.mark fun _ e => by simp [Fades, e]).setPhase (Book.fits_none _ _ _)
theorem Inv.fail (h : Inv C B s) {j n} (e : B.status j n = .joined) :
    Inv C ((B.mark j (B.held j · = some (.locked n)) .dropped).setStatus j n .failed) s := by
  have h' := h.mark (j := j) (P := (B.held j · = some (.locked n))) (t := .dropped) fun _ e => by simp [Fades, e]
  refine h'.decay _ (Book.setStatus _ j n .failed).status _ (fun l m => ?_) (fun _ _ => fades_refl _) h'.fits
  rw [Book.setStatus_status]; split_ifs with e'
  · obtain ⟨rfl, rfl⟩ := e'; exact .inr ⟨e, rfl⟩
  · exact .inl rfl
theorem Inv.drop (h : Inv C B s) (j y) : Inv C (match B.held j y with
    | some (.bound a) => (B.close j a).mark j (· = y) .dropped
    | some _ => B.mark j (· = y) .dropped
    | none => B) s := by
  split
  · next a e => exact (h.close j a).mark fun _ e' => by subst e'; simp [Fades, Book.close_held, e]
  · next t _ e => exact h.mark fun _ e' => by subst e'; simp [Fades, e]
  · exact h
theorem Inv.restart (h : Inv C B s) (j) : Inv C { B with
      held := update B.held j fun _ => none, phase := update B.phase j fun _ => none
      status := update B.status j fun n => if B.status j n = .joined then .failed else B.status j n } s := by
  refine h.decay _ _ _ (fun l n => ?_) (fun l y => ?_) fun l a => ?_
  · by_cases e : l = j
    · subst e; by_cases e : B.status l n = .joined <;> simp [e]
    · simp [e]
  · by_cases e : l = j <;> simp [e, Fades]
  · by_cases e : l = j
    · subst e; simpa using B.fits_none l a
    · simpa [e] using h.fits l a

end MoulinCores

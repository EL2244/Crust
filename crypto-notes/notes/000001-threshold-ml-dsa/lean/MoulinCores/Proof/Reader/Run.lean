import MoulinCores.Proof.Reader.Join
import MoulinCores.Proof.Reader.Release

/-! # The invariant along a run, and the theorem on one reader -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical Reader
variable {p : Profile} {C : Finset p.Party} {B : Book p} {s : Seen p} {N : Counts}

theorem Inv.first (ok : p.Ok) (hC : #C ≤ p.f) : Inv C ({} : Book p) {} := by
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> simp [Book.At, Book.Tries]

theorem Inv.opening (ok : p.Ok) (hC : #C ≤ p.f) (h : Inv C B s) {j n i r t v κ} (hr : B.At n r) (hp : B.phase j (n, i) = some (.before t, v))
    (hb : ∀ b, p.stage b = t → B.held j (.block (r.blockAt n i b)) = some (.bound (n, i))) (hk : t = p.last → B.Free j r.crew (.kit κ))
    (Spent : Item p → Prop) (hS : ∀ y, Spent y ↔ (∃ b, p.stage b = t ∧ y = .block (r.blockAt n i b)) ∨ t = p.last ∧ y = .kit κ)
    (v' : View) (hv : v' = if t = p.last then { v with kit := κ } else v) (slots : Finset p.Slot)
    (hslots : ∀ b, b ∈ slots ↔ p.stage b = t ∧ j ∈ p.openers r.crew b ∧
      ∀ l ∈ p.openers r.crew b \ C, update (B.opens (n, i) t) j (some v') l = some v') :
    let B' := (B.mark j Spent .spent).opened j (n, i) t v'
    let All := t = p.last ∧ ∀ l ∈ r.honest C, update (B.opens (n, i) t) j (some v') l = some v'
    s.Allows N (.low (n, i) slots v'.chal) ∧ ∀ ψ, let s' := s.note (.low (n, i) slots v'.chal) ψ
      (All → s'.Allows N (.mask (n, i) v') ∧ ∀ D, (s'.note (.mask (n, i) v') D).Allows N (.check (n, i) v') ∧
        Inv C B' (s'.note (.mask (n, i) v') D)) ∧ (¬ All → Inv C B' s') := by
  intro B' All
  obtain ⟨pa, ⟨r', tr⟩, -, -, ⟨-, fit, -⟩, -⟩ := h.sound.phase j _ _ _ hp
  obtain rfl := hr.unique tr.1
  have fit' : Fit v'.chal := by rw [hv]; split_ifs <;> exact fit
  obtain ⟨rd, st⟩ := ready_of_passed h.sound h.linked pa tr
  have un (b) (e : p.stage b = t) (o : j ∈ p.openers r.crew b) := h.unread ok hC tr pa o (hb b e)
  have h₁ : Inv C (B.mark j Spent .spent) s := h.mark fun y e => by
    rcases (hS y).1 e with ⟨b, e', rfl⟩ | ⟨e', rfl⟩
    · simp [Fades, hb b e']
    · simp [Fades, (hk e').1]
  have hs' : B'.Sound C := by
    have := h₁.sound.opened (κ := κ) (a := (n, i)) hr hp (fun b e => by rw [Book.mark_held, if_pos ⟨rfl, (hS _).2 (.inl ⟨b, e, rfl⟩)⟩])
      fun e => ⟨by rw [Book.mark_held, if_pos ⟨rfl, (hS _).2 (.inr ⟨e, rfl⟩)⟩], (hk e).2⟩
    rwa [← hv] at this
  refine ⟨⟨rd, fit', fun b e => ?_⟩, fun ψ => ?_⟩
  · rw [h.linked.born (a := (n, i)) hr st]; exact un b ((hslots b).1 e).1 ((hslots b).1 e).2.1
  have hl' := h₁.linked.opened h₁.sound (a := (n, i)) hr hp v' un slots hslots ψ
  refine ⟨fun ⟨e, all⟩ => ?_, fun e => ⟨hs', hl', h₁.masked.opened h₁.sound (a := (n, i)) hr hp v' e _ _ _⟩⟩
  subst e
  have ki : v'.kit = κ := by rw [hv, if_pos rfl]
  obtain ⟨x, y, z⟩ := h.unmasked (a := (n, i)) hr hp (hk rfl)
  refine ⟨⟨rd, fit', ki ▸ x, ki ▸ y, z⟩, fun D => ?_⟩
  have hl'' := hl'.masked (v := v') (a := (n, i)) (j := j) pa D
  refine ⟨readAll ok hC hs' hl'' tr fit' fun l e => ?_, hs', hl'', h₁.masked.masked h₁.sound (a := (n, i)) hr hp v' hs' all _ _ _ D⟩
  have : B'.opens (n, i) p.last l = some v' := by rw [← all l e]; simp [B', Book.opened, Book.mark]
  obtain ⟨-, x, -, y, -⟩ := hs'.opens _ _ _ _ this
  exact ⟨x, y⟩

theorem Inv.act (ok : p.Ok) (hC : #C ≤ p.f) (h : Inv C B s) (pk : PK) {n r} (hr : B.At n r) (x : Act p) :
    Keeps N (fun o s => Inv C o.2 s) (B.act C N pk n r x) s := by
  cases x with
  | join j => simp only [Book.act, Keeps.ite_iff, Keeps.map_iff, Keeps.pure_iff]; exact ⟨fun e => h.join hr e.1 e.2.1 e.2.2.2, fun _ => h⟩
  | fail j => simp only [Book.act, Keeps.ite_iff, Keeps.map_iff, Keeps.pure_iff]; exact ⟨fun e => h.fail e, fun _ => h⟩
  | pass j points =>
    simp only [Book.act, Keeps.ite_iff, Keeps.map_iff, Keeps.pure_iff]
    exact ⟨fun e => h.pass hr e.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2, fun _ => h⟩
  | nonce i known => simp only [Book.act, Keeps.ite_iff, Keeps.map_iff, Keeps.pure_iff, Keeps.vault_iff]; exact ⟨fun e => h.nonce (n := (n, i)) hr e.2.1 e.2.2, fun _ => h⟩
  | kit i known => simp only [Book.act, Keeps.ite_iff, Keeps.map_iff, Keeps.pure_iff, Keeps.vault_iff]; exact ⟨fun e => h.kit e.2.2, fun _ => h⟩
  | block i b v => simp only [Book.act, Keeps.ite_iff, Keeps.map_iff, Keeps.pure_iff, Keeps.vault_iff]; exact ⟨fun e => h.block e.2.2, fun _ => h⟩
  | start i =>
    simp only [Book.act, Keeps.ite_iff, Keeps.map_iff, Keeps.pure_iff, Keeps.vault_iff]
    exact ⟨fun e => h.start ok hC (a := (n, i)) ⟨hr, e.2.1, e.2.2.1⟩ e.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2, fun _ => h⟩
  | enter i j R u =>
    simp only [Book.act, Keeps.ite_iff, Keeps.map_iff, Keeps.pure_iff, Keeps.vault_iff]
    exact ⟨fun e => h.enter (a := (n, i)) e.1 e.2.1 e.2.2, fun _ => h⟩
  | round i J υ v =>
    simp only [Book.act, Keeps.ite_iff, Keeps.map_iff, Keeps.pure_iff, Keeps.vault_iff]
    exact ⟨fun e => h.round (a := (n, i)) hr e.1 e.2.1 e.2.2.1 e.2.2.2, fun _ => h⟩
  | spoil => simp only [Book.act, Keeps.ite_iff, Keeps.map_iff, Keeps.pure_iff]; exact ⟨fun e => h.spoil hr e.1 e.2.1 e.2.2, fun _ => h⟩
  | showBlock i b =>
    simp only [Book.act, Keeps.ite_iff, Keeps.map_iff, Keeps.pure_iff, Keeps.vault_iff]
    exact ⟨fun e => h.showBlock ok hC hr e.1 e.2.1 e.2.2.1 e.2.2.2, fun _ => h⟩
  | showDither i =>
    simp only [Book.act, Keeps.ite_iff, Keeps.map_iff, Keeps.pure_iff, Keeps.vault_iff]
    exact ⟨fun e => h.showDither (a := (n, i)) e.1 e.2.1 e.2.2, fun _ => h⟩
  | top i j msg =>
    simp only [Book.act, Keeps.ite_iff, Keeps.map_iff, Keeps.pure_iff, Keeps.vault_iff]
    refine ⟨fun e => ?_, fun _ => h⟩
    have al := h.top_allowed ok (a := (n, i)) hr e
    refine ⟨fun all => ⟨al, fun _ => h.topped (a := (n, i)) hr e _ s.tops _ (fun m => List.mem_cons_of_mem _) (fun _ => List.mem_cons_self)
      (fun a' => ?_) fun _ _ => .inl⟩, fun all => ⟨al.1, fun _ => h.topped (a := (n, i)) hr e _ _ s.settled (fun _ e => e)
      (fun e => (all e).elim) (fun a' => ⟨.inl, fun e => e.elim id fun e => (all e.2).elim⟩) fun a' b e => ?_⟩⟩
    · exact ⟨fun e => e.elim (fun e => .inr ⟨e, all⟩) .inl, fun e => e.elim .inr fun e => .inl e.1⟩
    · by_cases x : a' = (n, i)
      · subst x
        rw [update_self, mem_union] at e
        exact e.imp id fun e => ⟨rfl, (mem_filter.1 e).2.2⟩
      · rw [update_of_ne x] at e; exact .inl e
  | hear i j w =>
    simp only [Book.act]
    split
    · next v e =>
      simp only [challengeOf, digest, Keeps.seq_iff, Keeps.hash_iff, Keeps.pure_iff]
      intro _ _ _ o
      split_ifs with a
      · exact h.hear e (fit_ball o a)
      · exact h.close ..
    · exact h
  | «open» i j κ =>
    simp only [Book.act]
    split
    · next t v e =>
      simp only [Keeps.ite_iff, Keeps.map_iff, Keeps.pure_iff, Keeps.vault_iff, Keeps.seq_iff]
      refine ⟨fun c => ?_, fun _ => h⟩
      obtain ⟨x, y⟩ := h.opening (N := N) ok hC hr e c.1 c.2 _ (fun _ => Iff.rfl) _ rfl _ fun b => mem_filter_univ b
      exact ⟨x, fun ψ => ⟨fun all => ⟨((y ψ).1 all).1, fun D => ⟨(((y ψ).1 all).2 D).1, fun _ => (((y ψ).1 all).2 D).2⟩⟩, (y ψ).2⟩⟩
    · exact h
  | tell i j ψ D =>
    simp only [Book.act]
    split
    · next t v e =>
      simp only [Keeps.pure_iff]
      by_cases a : ∀ l, p.stage (p.slot l) = t → p.Inside l (ψ l)
      · rw [if_pos a]; exact h.tell e a
      · rw [if_neg a]; exact h.close ..
    · exact h
  | release i j =>
    simp only [Book.act]
    split
    · next v e =>
      simp only [Keeps.ite_iff, Keeps.map_iff, Keeps.pure_iff, Keeps.vault_iff, Keeps.seq_iff]
      refine ⟨fun c => ?_, fun _ => h⟩
      have h' := h.released (a := (n, i)) hr e c
      exact ⟨fun all => h'.truth ok hC (a := (n, i)) hr fun l e => (congrFun (update_self ..) l).trans (all l e), fun _ => h'⟩
    · exact h
  | ask i =>
    simp only [Book.act]
    split
    · next v e =>
      simp only [Keeps.ite_iff, Keeps.map_iff, Keeps.pure_iff, Keeps.vault_iff]
      exact ⟨fun c => h.ask ok hC e c.1 c.2, fun _ => h⟩
    · exact h
  | close i j => exact h.close ..

/-- Each call of the adversary keeps the rules and the invariant. -/
theorem Inv.step (ok : p.Ok) (hC : #C ≤ p.f) (h : Inv C B s) (x : Call p) :
    Keeps N (fun o s => Inv C o.2 s) (Book.step C N x B) s := by
  cases x with
  | key =>
    simp only [Book.step, Keeps.ite_iff, Keeps.map_iff, Keeps.pure_iff, Keeps.vault_iff]
    exact ⟨fun _ => h, fun _ => ⟨trivial, fun _ => ⟨{ h.sound with }, { h.linked with }, { h.masked with }⟩⟩⟩
  | propose r => exact h.propose ok hC r
  | act n x =>
    simp only [Book.step]
    split
    · next k r _ e => exact h.act ok hC _ e x
    · exact h
  | drop j y => exact h.drop j y
  | restart j => exact h.restart j

/-- The invariant holds at the end of each run. -/
theorem Inv.around (ok : p.Ok) (hC : #C ≤ p.f) {α : Type} (A : Adversary p α) :
    Keeps N (fun o s => Inv C o.2 s) (around C N A) {} :=
  Keeps.serve (Inv C) _ (fun x _ _ h => match x with | .inl _ => fun _ => h | .inr x => h.step ok hC x) A {} {} (Inv.first ok hC)

theorem oneReader : OneReader := fun _ _ _ _ A ok hC => (Inv.around ok hC A).obeys

end MoulinCores

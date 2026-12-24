import NunatakCores.Proof.Reader.Runs
/-! # The invariant that ties the book of the honest signers to the record and the secrets -/
noncomputable section
namespace NunatakCores
open Classical Finset Function Common Common.KeyOnly
variable {p : Profile} {Γ : Parties}

/-- The item that stage `s` opens. -/
def Plan.at (π : Plan p) (s : ℕ) : Item p := if h : s < p.slots then .block (π.block ⟨s, h⟩) else .nonce π.nonce
/-- The view on which a signer with the later view `v` opened the stage `s`. -/
def Told.cut (p : Profile) (s : ℕ) (v : Told) : Told := { v with low := fun i => if p.slot i < s then v.low i else 0 }
def Profile.Inside (p : Profile) (i : Fin (6 * 256)) (v : Fq) : Prop := p.above' i + 16 * 196 ≤ v.val ∧ v.val + p.below' i + 16 * 196 < q
/-- The batch names the item. -/
def Request.Has (r : Request p Γ) (n : ℕ) (y : Item p) : Prop := r.New n y ∨ r.Carries y

namespace Book
variable (B : Book p Γ)
def At (n : ℕ) (r : Request p Γ) : Prop := B.requests[n]? = some r
def Under (n : ℕ) (c : Γ.Crew) : Prop := B.requests[n]?.map (·.crew) = some c
def On (n : ℕ) (r : Request p Γ) : Prop := ∀ j ∈ Γ.honest r.crew, B.status j n ≠ .idle
def Pending (l : Γ.Party) (n : ℕ) : Prop := B.status l n = .joined ∨ B.status l n = .failed
/-- The signer will never hold the item as free, locked or bound again. -/
def Dead (l : Γ.Party) (y : Item p) : Prop :=
  B.status l y.batch = .passed ∧ (B.kept l y = none ∨ B.kept l y = some .spent ∨ B.kept l y = some .dropped)
/-- The signer has never called step 7 on the item. -/
def Shut (l : Γ.Party) (y : Item p) : Prop := ∀ a r s, B.At a.1 r → (r.plan a.1 a.2).at s = y → B.opens a s l = none
variable (g : Bytes → Out) (pk : PK)
/-- The signer has opened the stages before `s` on the prefixes of `v`, and was told values in the window. -/
def Heard (j : Γ.Party) (a : Name) (s : ℕ) (v : Told) : Prop :=
  B.tops a j = some v.msg ∧ v.chal = chalOf g pk v.msg v.top ∧ (∀ s' < s, B.opens a s' j = some (v.cut p s')) ∧
    (∀ i, p.slot i < s → p.Inside i (v.low i)) ∧ ∀ i, s ≤ p.slot i → v.low i = 0
/-- What a phase says of the records. -/
def Stands (j : Γ.Party) (a : Name) (r : Request p Γ) (v : Told) : Phase → Prop
  | .ready => B.tops a j = none ∧ (∀ s, B.opens a s j = none) ∧ ∀ y, r.Names a.1 a.2 y → B.kept j y = some (.bound a)
  | .topped => B.tops a j = some v.msg ∧ v.low = 0 ∧ ∀ s, B.opens a s j = none
  | .before s => B.Heard g pk j a s v ∧ ∀ s', s ≤ s' → B.opens a s' j = none
  | .after s => B.opens a s j = some v ∧ ∀ s', s < s' → B.opens a s' j = none

/-- The facts on the book alone. -/
structure Sound : Prop where
  joined : ∀ l n, B.status l n ≠ .idle → ∃ r, B.At n r ∧ l ∈ Γ.honest r.crew ∧ (∀ i i' y, r.Names n i y → r.Names n i' y → i = i') ∧
    ∀ y, r.Carries y → B.status l y.batch = .passed ∧ B.Under y.batch r.crew
  passed : ∀ l n r, B.status l n = .passed → B.At n r → (∀ i < r.size, B.rounds (n, i) ≠ none) ∧ ∀ y, r.New n y → y ∈ B.made
  rounds : ∀ a ρ v, B.rounds a = some (ρ, v) → p.OnGrid ρ.J ∧ (B.entered a = some false ∨ B.entered a = some v)
  entered : ∀ a, B.entered a ≠ none → ∃ r, B.At a.1 r ∧ a.2 < r.size ∧ B.On a.1 r ∧ ∀ y, r.Names a.1 a.2 y → y ∈ B.made
  spoiled : ∀ n ∈ B.spoiled, ∃ r, B.At n r ∧ B.On n r ∧ ∀ l, B.status l n ≠ .passed
  shown : ∀ y ∈ B.shown, ∃ n r, n ∈ B.spoiled ∧ B.At n r ∧ r.Has n y
  made : ∀ y ∈ B.made, ∃ r, B.At y.batch r ∧ B.On y.batch r
  kept : ∀ l y, B.kept l y ≠ none → B.status l y.batch = .passed
  locked : ∀ l y n, B.kept l y = some (.locked n) → B.status l n = .joined
  pending : ∀ l n r y, B.At n r → B.Pending l n → r.Has n y →
    (B.kept l y = some (.locked n) ∨ B.kept l y = some .dropped ∨ B.kept l y = none) ∧ B.Shut l y
  apart : ∀ l n n' r r' y, B.At n r → B.At n' r' → B.Pending l n → B.Pending l n' → r.Has n y → r'.Has n' y → n = n'
  phase : ∀ j a ph v, B.phase j a = some (ph, v) → B.status j a.1 = .passed ∧ ∃ r, B.At a.1 r ∧ a.2 < r.size ∧ B.Stands g pk j a r v ph
  tops : ∀ a j, B.tops a j ≠ none → B.status j a.1 = .passed
  opens : ∀ a s j v, B.opens a s j = some v → B.Heard g pk j a s v ∧ ∃ r, B.At a.1 r ∧ a.2 < r.size ∧ B.Dead j ((r.plan a.1 a.2).at s)
  locks : ∀ l y n r, B.kept l y = some (.locked n) → B.At n r → r.Has n y

/-- The record follows the book. -/
structure Linked (s : Seen p) : Prop where
  made : ∀ y, y ∈ B.made ↔ s.hold y ≠ .unborn
  number : ∀ a, (s.tries a).number = none ↔ B.entered a = none
  own : ∀ a, B.entered a = some false → (s.tries a).own ≠ none
  plan : ∀ a r, B.entered a ≠ none → B.At a.1 r → (s.tries a).plan = r.plan a.1 a.2
  count : s.count = B.tries
  signed : s.signed = B.signed
  free : ∀ l y, B.kept l y = some .free → s.Takes y
  bound : ∀ l y a, B.kept l y = some (.bound a) → s.hold y = .held a ∧ (s.tries a).own ≠ none
  waiting : ∀ l n r y, B.At n r → B.Pending l n → r.Has n y → y ∈ B.made → y ∉ B.shown →
    (∀ i, r.Names n i y → B.entered (n, i) ≠ none → s.hold y = .held (n, i)) ∧
    ((∀ i, r.Names n i y → B.entered (n, i) = none) → s.Takes y)
  settled : ∀ a c, (s.tries a).chal = some c → ∃ r m, B.At a.1 r ∧ (∀ l ∈ Γ.honest r.crew, B.tops a l = some m) ∧
    c = chalOf g pk m (B.truth a).1
  settles : ∀ a r m, B.At a.1 r → (∀ l ∈ Γ.honest r.crew, B.tops a l = some m) → (s.tries a).chal ≠ none
  complete : ∀ a r st w, B.At a.1 r → (∀ l ∈ Γ.honest r.crew, B.opens a st l = some w) → s.hold ((r.plan a.1 a.2).at st) = .read a w.chal
end Book

/-- The true values in the book are those of the functionality. -/
structure Book.True (B : Book p Γ) (key : Key) (s : Seen p) (V : Vault p) : Prop where
  copies : ∀ a, V.copies a = none
  unread : ∀ a i, (s.tries a).chal ≠ none → s.hold (.block ((s.tries a).plan.block (p.slot i))) = .held a → (B.truth a).2.1 i = 0
  low : ∀ a i c, s.hold (.block ((s.tries a).plan.block (p.slot i))) = .read a c →
    (B.truth a).2.1 i = (V.draw s a).low key.2 (s.tries a).round.J c i
  resp : ∀ a c, s.hold (.nonce (s.tries a).plan.nonce) = .read a c → (B.truth a).2.2 = (V.draw s a).resp key.2 c

/-- The invariant. -/
structure Inv (Q : ℕ) (g : Bytes → Out) (key : Key) (B : Book p Γ) (s : Seen p) (V : Vault p) : Prop where
  wf : s.Wf Q
  pub : ∀ k, B.key = some k → k = key.pub
  sound : B.Sound g key.pub.pk
  linked : B.Linked g key.pub.pk s
  exact : B.True key s V

/-! ## Small facts -/
variable {B : Book p Γ} {g : Bytes → Out} {pk : PK}
theorem Book.At.unique {n r r'} (h : B.At n r) (h' : B.At n r') : r = r' := Option.some.inj (h.symm.trans h')
theorem Book.At.under {n r} (h : B.At n r) : B.Under n r.crew := by simp [Book.Under, show B.requests[n]? = some r from h]
theorem Book.Under.unique {n c c'} (h : B.Under n c) (h' : B.Under n c') : c = c' := Option.some.inj (h.symm.trans h')
theorem Request.New.batch {r : Request p Γ} {n y} (h : r.New n y) : y.batch = n := by
  obtain ⟨i, ⟨-, -, rfl⟩ | ⟨b, -, rfl⟩⟩ := h <;> rfl
theorem Request.Names.has {r : Request p Γ} {n i y} (h : r.Names n i y) : r.Has n y := by
  obtain ⟨hi, rfl | ⟨b, rfl⟩⟩ := h
  · cases e : r.nonce i with
    | none => exact .inl ⟨i, .inl ⟨hi, e, by simp [Request.plan, e]⟩⟩
    | some a => exact .inr ⟨i, hi, a, .inl ⟨e, by simp [Request.plan, e]⟩⟩
  · cases e : r.carried i b with
    | none => exact .inl ⟨i, .inr ⟨b, by simp [hi, e], by simp [Request.plan, Plan.block, e]⟩⟩
    | some a => exact .inr ⟨i, hi, a, .inr ⟨b, e, by simp [Request.plan, Plan.block, e]⟩⟩
theorem Request.Carries.names {r : Request p Γ} {y} (h : r.Carries y) (n : ℕ) : ∃ i, r.Names n i y := by
  obtain ⟨i, hi, a, ⟨e, rfl⟩ | ⟨b, e, rfl⟩⟩ := h
  · exact ⟨i, hi, .inl (by simp [Request.plan, e])⟩
  · exact ⟨i, hi, .inr ⟨b, by simp [Request.plan, Plan.block, e]⟩⟩
theorem Plan.names_at (π : Plan p) (s : ℕ) : π.Names (π.at s) := by
  unfold Plan.at; split_ifs
  exacts [.inr ⟨_, rfl⟩, .inl rfl]
theorem Plan.at_slot (π : Plan p) (b : p.Slot) : π.at b = .block (π.block b) := dif_pos b.2
theorem Plan.at_last (π : Plan p) : π.at p.slots = .nonce π.nonce := dif_neg (lt_irrefl _)
theorem Book.Pending.ne_idle {l n} (h : B.Pending l n) : B.status l n ≠ .idle := by rcases h with h | h <;> simp [h]
theorem Book.Pending.ne_passed {l n} (h : B.Pending l n) : B.status l n ≠ .passed := by rcases h with h | h <;> simp [h]
theorem Book.pending_of {l n} (h : B.status l n ≠ .idle) (h' : B.status l n ≠ .passed) : B.Pending l n := by
  unfold Book.Pending; cases e : B.status l n <;> simp_all

namespace Book.Sound
variable (h : B.Sound g pk)
include h
theorem honest {l n r} (hn : B.At n r) (hs : B.status l n ≠ .idle) : l ∈ Γ.honest r.crew := by
  obtain ⟨r', e, hl, -⟩ := h.joined l n hs; rwa [hn.unique e]
theorem once {l n r} (hn : B.At n r) (hs : B.status l n ≠ .idle) {i i' y} (a : r.Names n i y) (b : r.Names n i' y) : i = i' := by
  obtain ⟨r', e, -, hl, -⟩ := h.joined l n hs; rw [← hn.unique e] at hl; exact hl i i' y a b
theorem carried {l n r y} (hn : B.At n r) (hs : B.status l n ≠ .idle) (hy : r.Carries y) :
    B.status l y.batch = .passed ∧ B.Under y.batch r.crew := by
  obtain ⟨r', e, -, -, hl⟩ := h.joined l n hs; rw [← hn.unique e] at hl; exact hl y hy
/-- An item keeps the crew of its batch. -/
theorem under {l n r y} (hn : B.At n r) (hs : B.status l n ≠ .idle) (hy : r.Has n y) : B.Under y.batch r.crew := by
  rcases hy with hy | hy
  · rw [hy.batch]; exact hn.under
  · exact (h.carried hn hs hy).2
/-- A signer that has passed the batch of an item is honest in each batch that names it. -/
theorem holder {l l' n r y} (hn : B.At n r) (hs : B.status l' n ≠ .idle) (hy : r.Has n y) (hl : B.status l y.batch = .passed) :
    l ∈ Γ.honest r.crew := by
  obtain ⟨r', e, hl', -⟩ := h.joined l y.batch (by simp [hl])
  rwa [(h.under hn hs hy).unique e.under]
theorem crew {l l' n n' r r' y} (hn : B.At n r) (hs : B.status l n ≠ .idle) (hy : r.Has n y) (hn' : B.At n' r')
    (hs' : B.status l' n' ≠ .idle) (hy' : r'.Has n' y) : r.crew = r'.crew := (h.under hn hs hy).unique (h.under hn' hs' hy')
theorem entered_of_passed {l n r i} (hn : B.At n r) (hs : B.status l n = .passed) (hi : i < r.size) : B.entered (n, i) ≠ none := by
  obtain ⟨⟨ρ, v⟩, e⟩ := Option.ne_none_iff_exists'.1 ((h.passed l n r hs hn).1 i hi)
  rcases (h.rounds _ ρ v e).2 with e | e <;> simp [e]
theorem opens_passed {a s j} (ho : B.opens a s j ≠ none) : B.status j a.1 = .passed := by
  obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 ho
  exact h.tops a j (by rw [(h.opens a s j v e).1.1]; simp)
/-- A batch that is under way and not spoiled names no item that was shown. -/
theorem unshown (ok : Γ.Ok) {l n r y} (hn : B.At n r) (hl : B.Pending l n) (hs : n ∉ B.spoiled) (hy : r.Has n y) : y ∉ B.shown := fun e => by
  obtain ⟨m, r', a, b, c⟩ := h.shown y e
  obtain ⟨r'', b', d, f⟩ := h.spoiled m a
  cases b.unique b'
  obtain ⟨r₀, x, z⟩ := h.joined l n hl.ne_idle
  cases hn.unique x
  have := h.crew hn hl.ne_idle hy b (d _ (ok.hidden _)) c
  exact hs (h.apart l n m r r' y hn b hl (B.pending_of (d l (this ▸ z.1)) (f l)) hy c ▸ a)
end Book.Sound

/-! ## The updates, place by place -/
namespace Book
variable (B) (j : Γ.Party)
theorem mark_kept (P k l y) : (B.mark j P k).kept l y = if l = j ∧ P y then some k else B.kept l y := by
  by_cases e : l = j <;> simp [mark, e]
theorem setStatus_status (n t l m) : (B.setStatus j n t).status l m = if l = j ∧ m = n then t else B.status l m := by
  by_cases e : l = j <;> simp [setStatus, e, update_apply]
theorem setPhase_phase (a t l a') : (B.setPhase j a t).phase l a' = if l = j ∧ a' = a then t else B.phase l a' := by
  by_cases e : l = j <;> simp [setPhase, e, update_apply]
end Book
end NunatakCores

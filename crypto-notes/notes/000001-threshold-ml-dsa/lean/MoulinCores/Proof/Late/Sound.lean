import MoulinCores.Proof.Late.Code

/-! # What the record holds, under any replies -/
noncomputable section
namespace MoulinCores.Late
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {N : Counts}

structure Pub.Sound (s : Pub p) : Prop where
  planned : ∀ a, s.seen.plans a ≠ none → s.seen.covers (s.seen.plan a).nonce ≠ none ∧
    (∀ b, s.seen.births ((s.seen.plan a).born b, b) ≠ none) ∧ (s.seen.plan a).honest.Nonempty
  unplanned : ∀ a, s.seen.plans a = none → s.seen.entered a = ∅ ∧ s.seen.error a = 0 ∧ s.seen.turn a = none ∧ a ∉ s.seen.bared
  within : ∀ a, s.seen.entered a ⊆ (s.seen.plan a).honest
  rounded : ∀ a, s.seen.turn a ≠ none → s.seen.entered a = (s.seen.plan a).honest ∧ p.OnGrid (s.grid a).1 ∧
    s.seen.error a = s.base a - p.moved (s.grid a).1
  unrounded : ∀ a, s.seen.turn a = none → s.base a = s.seen.error a
  begun : ∀ a ∈ s.seen.begun, s.seen.turn a ≠ none ∧ a ∉ s.seen.bared
  settled : ∀ a ∈ s.seen.settled, a ∈ s.seen.begun
  read : ∀ b, s.seen.reader b ≠ none → s.seen.births b ≠ none
  reader : ∀ b a c, s.seen.reader b = some (some (a, c)) → a ∈ s.seen.begun ∧ b.1 = (s.seen.plan a).born b.2
  masks : ∀ a κ c D, s.seen.masks a = some (κ, c, D) → κ ∈ s.seen.spentKits ∧ a ∈ s.seen.begun
  spent : ∀ κ ∈ s.seen.spentKits, s.seen.pools κ ≠ none
  once : ∀ a a' κ c D c' D', s.seen.masks a = some (κ, c, D) → s.seen.masks a' = some (κ, c', D') → a = a'
  agreed : ∀ a v, s.seen.agreed a = some v → s.seen.ReadAll a v.chal ∧ ∃ D, s.seen.masks a = some (v.kit, v.chal, D)
  tested : ∀ n ∈ s.seen.tested, s.seen.covers n ≠ none

theorem Pub.sound_start : ({} : Pub p).Sound := by
  constructor <;> simp [Seen.plan]

namespace Pub.Sound
variable {s : Pub p} (h : s.Sound)
include h
theorem plan_of_turn {a : Name} (t : s.seen.turn a ≠ none) : s.seen.plans a ≠ none := fun e => t (h.unplanned a e).2.2.1
theorem plan_of_begun {a : Name} (t : a ∈ s.seen.begun) : s.seen.plans a ≠ none := h.plan_of_turn (h.begun a t).1
theorem plan_of_honest {a : Name} {j} (t : j ∈ (s.seen.plan a).honest) : s.seen.plans a ≠ none := fun e => by
  simp [Seen.plan, e] at t
/-- An entry comes before the rounding. -/
theorem turn_of_enter {a : Name} {j} (t : j ∈ (s.seen.plan a).honest) (t' : j ∉ s.seen.entered a) : s.seen.turn a = none := by
  by_contra e; exact t' ((h.rounded a e).1 ▸ t)
end Pub.Sound

theorem update_ne_none {α β : Type} {_ : DecidableEq α} {f : α → Option β} {a b : α} {v : β} (h : f b ≠ none) : update f a (some v) b ≠ none := by
  by_cases e : b = a
  · subst e; simp
  · rwa [update_of_ne e]
theorem plan_start {s : Seen p} {a b : Name} {π : Plan p} (h : b ≠ a) : (s.note (.start a π) ()).plan b = s.plan b := by
  simp [Seen.plan, Seen.note, update_of_ne h]
theorem plan_start_self {s : Seen p} {a : Name} {π : Plan p} : (s.note (.start a π) ()).plan a = π := by
  simp [Seen.plan, Seen.note]

theorem Pub.Sound.start {s : Pub p} (h : s.Sound) {a π} (al : s.seen.Allows N (.start a π)) : (s.note (.start a π) ()).Sound := by
  obtain ⟨h0, -, h1, h2, h3, -, -⟩ := al
  have keep {b} (t : s.seen.plans b ≠ none) : (s.note (.start a π) ()).seen.plan b = s.seen.plan b :=
    plan_start fun e => t (e ▸ h0)
  have u := h.unplanned a h0
  refine { h with planned := fun b hb => ?_, unplanned := fun b hb => ?_, within := fun b => ?_, rounded := fun b hb => ?_
                  reader := fun b c d e => ?_, agreed := fun b v e => ?_ }
  · by_cases e : b = a
    · subst e
      rw [show (s.note (.start b π) ()).seen.plan b = π from plan_start_self]
      exact ⟨h1, h2, card_pos.1 (lt_of_lt_of_le (by simp [Profile.sure]) h3)⟩
    · have t : s.seen.plans b ≠ none := by simpa [Pub.note, Seen.note, update_of_ne e] using hb
      rw [keep t]; exact h.planned b t
  · by_cases e : b = a
    · subst e; exact u
    · exact h.unplanned b (by simpa [Pub.note, Seen.note, update_of_ne e] using hb)
  · by_cases e : b = a
    · subst e; exact (show s.seen.entered b ⊆ _ from u.1 ▸ empty_subset _)
    · rw [show (s.note (.start a π) ()).seen.plan b = _ from plan_start e]; exact h.within b
  · rw [keep (h.plan_of_turn hb)]; exact h.rounded b hb
  · have := h.reader b c d e
    rw [keep (h.plan_of_begun this.1)]; exact this
  · have := h.agreed b v e
    refine ⟨⟨this.1.1, this.1.2.1, ?_⟩, this.2⟩
    rw [keep (h.plan_of_begun (h.settled b this.1.1))]; exact this.1.2.2

theorem Pub.Sound.enter {s : Pub p} (h : s.Sound) {a j R u} (al : s.seen.Allows N (.enter a j R u)) (d) :
    (s.note (.enter a j R u) d).Sound := by
  have t := h.turn_of_enter al.1 al.2
  have pl := h.plan_of_honest al.1
  refine { h with unplanned := fun b hb => ?_, within := fun b => ?_, rounded := fun b hb => ?_, unrounded := fun b hb => ?_ }
  · have e : b ≠ a := fun e => pl (e ▸ hb)
    simpa [Pub.note, Seen.note, update_of_ne e] using h.unplanned b hb
  · by_cases e : b = a
    · subst e; simpa [Pub.note, Seen.note, Seen.plan] using insert_subset al.1 (h.within b)
    · simpa [Pub.note, Seen.note, Seen.plan, update_of_ne e] using h.within b
  · have e : b ≠ a := fun e => hb (e ▸ t)
    simpa [Pub.note, Seen.note, Seen.plan, update_of_ne e] using h.rounded b hb
  · by_cases e : b = a
    · subst e; simp [Pub.note]
    · simpa [Pub.note, Seen.note, update_of_ne e] using h.unrounded b hb

theorem Pub.Sound.round {s : Pub p} (h : s.Sound) {a J υ v} (al : s.seen.Allows N (.round a J υ v)) :
    (s.note (.round a J υ v) ()).Sound := by
  obtain ⟨h0, h1, h2, h3⟩ := al
  refine { h with unplanned := fun b hb => ?_, rounded := fun b hb => ?_, unrounded := fun b hb => ?_, begun := fun b hb => ?_ }
  · have e : b ≠ a := fun e => h0 (e ▸ hb)
    simpa [Pub.note, Seen.note, update_of_ne e] using h.unplanned b hb
  · by_cases e : b = a
    · subst e; simpa [Pub.note, Seen.note, Seen.plan, h.unrounded b h2, h3] using h1
    · have t : s.seen.turn b ≠ none := by simpa [Pub.note, Seen.note, update_of_ne e] using hb
      simpa [Pub.note, Seen.note, Seen.plan, update_of_ne e] using h.rounded b t
  · by_cases e : b = a
    · subst e; simp [Pub.note, Seen.note] at hb
    · have t : s.seen.turn b = none := by simpa [Pub.note, Seen.note, update_of_ne e] using hb
      simpa [Pub.note, Seen.note, update_of_ne e] using h.unrounded b t
  · exact ⟨update_ne_none (h.begun b hb).1, (h.begun b hb).2⟩

theorem Pub.Sound.begin {s : Pub p} (h : s.Sound) {a} (r : s.seen.Ready a) :
    ∀ b ∈ insert a s.seen.begun, s.seen.turn b ≠ none ∧ b ∉ s.seen.bared := by
  rintro b (rfl | hb)
  · exact r
  · exact h.begun b hb

theorem Pub.Sound.low {s : Pub p} (h : s.Sound) {a slots c} (al : s.seen.Allows N (.low a slots c)) (ψ) :
    (s.note (.low a slots c) ψ).Sound := by
  obtain ⟨h0, -, h2⟩ := al
  refine { h with begun := h.begin h0, settled := fun b hb => .inr (h.settled b hb), read := fun b hb => ?_
                  reader := fun b a' c' e => ?_, masks := fun b κ c D e => ⟨(h.masks b κ c D e).1, .inr (h.masks b κ c D e).2⟩
                  agreed := fun b v e => ?_ }
  · by_cases e : b.2 ∈ slots ∧ b.1 = (s.seen.plan a).born b.2
    · have := (h.planned a (h.plan_of_turn h0.1)).2.1 b.2
      rwa [← e.2] at this
    · exact h.read b (by simpa [Pub.note, Seen.note, e] using hb)
  · by_cases e' : b.2 ∈ slots ∧ b.1 = (s.seen.plan a).born b.2
    · have : a = a' ∧ c = c' := by simpa [Pub.note, Seen.note, e'] using e
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨.inl rfl, e'.2⟩
    · have := h.reader b a' c' (by simpa [Pub.note, Seen.note, e'] using e)
      exact ⟨.inr this.1, this.2⟩
  · have := h.agreed b v e
    refine ⟨⟨this.1.1, this.1.2.1, fun l => ?_⟩, this.2⟩
    have r := this.1.2.2 l
    show (if l ∈ slots ∧ (s.seen.plan b).born l = (s.seen.plan a).born l then _ else _) = _
    rw [if_neg fun e => by rw [e.2, h2 l e.1] at r; cases r]
    exact r

theorem Pub.Sound.mask {s : Pub p} (h : s.Sound) {a v} (al : s.seen.Allows N (.mask a v)) (D) : (s.note (.mask a v) D).Sound := by
  obtain ⟨h0, -, h2, h3, h4⟩ := al
  have old {b κ c E} (e : (s.note (.mask a v) D).seen.masks b = some (κ, c, E)) :
      b = a ∧ κ = v.kit ∨ b ≠ a ∧ s.seen.masks b = some (κ, c, E) := by
    by_cases e' : b = a
    · subst e'; left; simp [Pub.note, Seen.note] at e; exact ⟨rfl, e.1.symm⟩
    · right; exact ⟨e', by simpa [Pub.note, Seen.note, update_of_ne e'] using e⟩
  refine { h with begun := h.begin h0, settled := fun b hb => .inr (h.settled b hb)
                  reader := fun b a' c' e => ⟨.inr (h.reader b a' c' e).1, (h.reader b a' c' e).2⟩, masks := fun b κ c D e => ?_
                  spent := ?_, once := fun b b' κ c E c' E' e e' => ?_, agreed := fun b v e => ?_ }
  · rcases old e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · exact ⟨.inl rfl, .inl rfl⟩
    · exact ⟨.inr (h.masks _ _ _ _ e).1, .inr (h.masks _ _ _ _ e).2⟩
  · rintro κ (rfl | hκ)
    · exact h2
    · exact h.spent κ hκ
  · rcases old e with ⟨e1, e2⟩ | ⟨-, e1⟩ <;> rcases old e' with ⟨e3, e4⟩ | ⟨-, e3⟩
    · exact e1.trans e3.symm
    · exact absurd (e2 ▸ (h.masks _ _ _ _ e3).1) h3
    · exact absurd (e4 ▸ (h.masks _ _ _ _ e1).1) h3
    · exact h.once _ _ _ _ _ _ _ e1 e3
  · obtain ⟨r, E, m⟩ := h.agreed b v e
    have ne : b ≠ a := fun e => by rw [e, h4] at m; cases m
    exact ⟨r, E, by simpa [Pub.note, Seen.note, update_of_ne ne] using m⟩

/-- Each allowed call keeps the record sound, whatever the reply is. -/
theorem Pub.Sound.note {s : Pub p} (h : s.Sound) {x : Ask p} (al : s.seen.Allows N x) (r : x.Reply) : (s.note x r).Sound := by
  cases x with
  | key => exact { h with }
  | check => exact { h with }
  | nonce n known =>
    exact { h with
      planned := fun a t => ⟨update_ne_none (h.planned a t).1, (h.planned a t).2⟩
      tested := fun n t => update_ne_none (h.tested n t) }
  | kit κ known => exact { h with spent := fun κ t => update_ne_none (h.spent κ t) }
  | block b v =>
    exact { h with
      planned := fun a t => ⟨(h.planned a t).1, fun b => update_ne_none ((h.planned a t).2.1 b), (h.planned a t).2.2⟩
      read := fun b t => update_ne_none (h.read b t) }
  | start a π => exact h.start al
  | enter a j R u => exact h.enter al r
  | round a J υ v => exact h.round al
  | spoilBlock b =>
    refine { h with read := fun b' t => ?_, reader := fun b' a c e => ?_, agreed := fun a v e => ?_ }
    · by_cases e : b' = b
      · exact e ▸ al.1
      · exact h.read b' (by simpa [Pub.note, Seen.note, update_of_ne e] using t)
    · by_cases e' : b' = b
      · subst e'; simp [Pub.note, Seen.note] at e
      · exact h.reader b' a c (by simpa [Pub.note, Seen.note, update_of_ne e'] using e)
    · have := h.agreed a v e
      refine ⟨⟨this.1.1, this.1.2.1, fun l => ?_⟩, this.2⟩
      have r := this.1.2.2 l
      have ne : ((s.seen.plan a).born l, l) ≠ b := fun e => by rw [e, al.2] at r; cases r
      exact (update_of_ne ne _ _).trans r
  | spoilDither a =>
    refine { h with unplanned := fun b t => ?_, begun := fun b t => ⟨(h.begun b t).1, ?_⟩ }
    · have := h.unplanned b t
      exact ⟨this.1, this.2.1, this.2.2.1, by rintro (rfl | e); exacts [al.1 t, this.2.2.2 e]⟩
    · rintro (rfl | e); exacts [al.2.2 t, (h.begun b t).2 e]
  | top a slots =>
    exact { h with
      begun := h.begin al, settled := fun b hb => .inr (h.settled b hb)
      reader := fun b a' c' e => ⟨.inr (h.reader b a' c' e).1, (h.reader b a' c' e).2⟩
      masks := fun b κ c D e => ⟨(h.masks b κ c D e).1, .inr (h.masks b κ c D e).2⟩ }
  | settle a msg =>
    exact { h with
      begun := h.begin al.1, settled := by rintro b (rfl | hb); exacts [.inl rfl, .inr (h.settled b hb)]
      reader := fun b a' c' e => ⟨.inr (h.reader b a' c' e).1, (h.reader b a' c' e).2⟩
      masks := fun b κ c D e => ⟨(h.masks b κ c D e).1, .inr (h.masks b κ c D e).2⟩
      agreed := fun b v e => ⟨⟨.inr (h.agreed b v e).1.1, (h.agreed b v e).1.2⟩, (h.agreed b v e).2⟩ }
  | low a slots c => exact h.low al r
  | mask a v => exact h.mask al r
  | truth a v =>
    by_cases t : r
    · have e : s.note (.truth a v) r = { s with seen := { s.seen with agreed := update s.seen.agreed a (some v) } } := by
        simp [Pub.note, Seen.note, t]
      rw [e]
      refine { h with agreed := fun b w e => ?_ }
      by_cases e' : b = a
      · subst e'
        obtain rfl : v = w := by simpa using e
        exact al
      · exact h.agreed b w (by simpa [update_of_ne e'] using e)
    · have e : s.note (.truth a v) r = s := by simp [Pub.note, Seen.note, t]
      rwa [e]
  | verdict a v =>
    refine { h with tested := ?_ }
    rintro n (rfl | t)
    · exact (h.planned a (h.plan_of_begun (h.settled a (h.agreed a v al.1).1.1))).1
    · exact h.tested n t

end MoulinCores.Late

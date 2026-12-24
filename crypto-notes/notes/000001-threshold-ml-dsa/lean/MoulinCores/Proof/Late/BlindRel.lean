import MoulinCores.Proof.Late.BlindFacts

/-! # The last simulation: which cells are drawn, and what they hold -/
noncomputable section
namespace MoulinCores.Late
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {N : Counts} {key : Key}

variable (key) in
structure Blinded (s : Pub p) (T : Cells p) (arcs : Name → High) : Prop where
  sound : s.Sound
  wide : ∀ a, s.seen.plans a ≠ none → p.sure ≤ #(s.seen.plan a).honest
  arc : ∀ a, s.seen.turn a ≠ none → T (.arc a) = some { w := arcs a }
  noArc : ∀ a, s.seen.turn a = none → T (.arc a) = none
  unread : ∀ b, s.seen.reader b = none → ∀ v, T (.core b v) = none
  read : ∀ b a c, s.seen.reader b = some (some (a, c)) → ∃ w, T (s.blockCell b) = some w ∧ ∀ i, p.slot i = b.2 →
    w.core.1 i + 16 * p.moved (s.grid a).1 i - 16 * scale c (modq key.2.2) i = s.seen.lows a i
  x : ∀ n, n ∉ s.seen.tested → T (.x n) = none
  coin : ∀ κ, (∀ a c D, s.seen.masks a = some (κ, c, D) → (s.seen.plan a).nonce ∉ s.seen.tested) → T (.coin κ) = none
  noi : ∀ a, (s.seen.plans a ≠ none → (s.seen.plan a).nonce ∉ s.seen.tested) → ∀ π u x Ω, T (.noi a π u x Ω) = none
  dit : ∀ a, a ∉ s.seen.bared → T (.dit a) = none
  agreed : ∀ a v, s.seen.agreed a = some v → v.top = arcs a ∧ v.low = s.seen.lows a ∧ s.seen.masks a = some (v.kit, v.chal, v.mask)

theorem blinded_start : Blinded key ({} : Pub p) (fun _ => none) 0 := by
  refine ⟨Pub.sound_start, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

namespace Blinded
variable {s : Pub p} {T : Cells p} {arcs : Name → High} (h : Blinded key s T arcs)
include h

theorem block {b v} (al : s.seen.Allows N (.block b v)) : Blinded key (s.note (.block b v) ()) T arcs := by
  refine { h with sound := h.sound.note al (), read := fun b' a c e => ?_ }
  have ne : b' ≠ b := fun e' => h.sound.read b' (by rw [show s.seen.reader b' = _ from e]; simp) (e' ▸ al)
  have : (s.note (.block b v) ()).blockCell b' = s.blockCell b' := by simp [Pub.blockCell, Pub.note, Seen.note, update_of_ne ne]
  rw [this]; exact h.read b' a c e

theorem start {a π} (al : s.seen.Allows N (.start a π)) : Blinded key (s.note (.start a π) ()) T arcs := by
  have keep {b} (t : s.seen.plans b ≠ none) : (s.note (.start a π) ()).seen.plan b = s.seen.plan b :=
    plan_start fun e => t (e ▸ al.1)
  refine { h with sound := h.sound.note al (), wide := fun b t => ?_, coin := fun κ t => h.coin κ fun b c D e => ?_
                  noi := fun b t => h.noi b fun t' => ?_ }
  · by_cases e : b = a
    · subst e; rw [show (s.note (.start b π) ()).seen.plan b = π from plan_start_self]; exact al.2.2.2.2.1
    · have t : s.seen.plans b ≠ none := by simpa [Pub.note, Seen.note, update_of_ne e] using t
      rw [keep t]; exact h.wide b t
  · rw [← keep (h.sound.plan_of_begun (h.sound.masks _ _ _ _ e).2)]; exact t b c D e
  · rw [← keep t']; exact t (update_ne_none t')

theorem mask {a v} (al : s.seen.Allows N (.mask a v)) (D) : Blinded key (s.note (.mask a v) D) T arcs := by
  have keep {b y} (e : s.seen.masks b = some y) : (s.note (.mask a v) D).seen.masks b = some y := by
    have ne : b ≠ a := fun e' => by rw [e', al.2.2.2.2] at e; cases e
    simpa [Pub.note, Seen.note, update_of_ne ne] using e
  exact { h with
    sound := h.sound.note al D, coin := fun κ t => h.coin κ fun b c E e => t b c E (keep e)
    agreed := fun b w e => ⟨(h.agreed b w e).1, (h.agreed b w e).2.1, keep (h.agreed b w e).2.2⟩ }

theorem truth {a v} (al : s.seen.Allows N (.truth a v)) :
    Blinded key (s.note (.truth a v) (v.top = arcs a ∧ v.low = s.seen.lows a ∧ s.seen.masks a = some (v.kit, v.chal, v.mask))) T arcs := by
  have so := h.sound.note al (v.top = arcs a ∧ v.low = s.seen.lows a ∧ s.seen.masks a = some (v.kit, v.chal, v.mask))
  by_cases t : v.top = arcs a ∧ v.low = s.seen.lows a ∧ s.seen.masks a = some (v.kit, v.chal, v.mask)
  · have e : s.note (.truth a v) (v.top = arcs a ∧ v.low = s.seen.lows a ∧ s.seen.masks a = some (v.kit, v.chal, v.mask)) =
        { s with seen := { s.seen with agreed := update s.seen.agreed a (some v) } } := by
      simp only [Pub.note, Seen.note, if_pos t]
    rw [e] at so ⊢
    refine { h with sound := so, agreed := fun b w e => ?_ }
    by_cases e' : b = a
    · subst e'
      obtain rfl : v = w := by simpa using e
      exact t
    · exact h.agreed b w (by simpa [update_of_ne e'] using e)
  · have e : s.note (.truth a v) (v.top = arcs a ∧ v.low = s.seen.lows a ∧ s.seen.masks a = some (v.kit, v.chal, v.mask)) = s := by
      simp only [Pub.note, Seen.note, if_neg t]
    rwa [e]

theorem round {a J υ v} (al : s.seen.Allows N (.round a J υ v)) (w : High) :
    Blinded key (s.note (.round a J υ v) ()) (update T (.arc a) (some { w })) (update arcs a w) := by
  have off {b} (t : b ∈ s.seen.begun) : b ≠ a := fun e => (h.sound.begun b t).1 (e ▸ al.2.2.1)
  refine { sound := h.sound.note al (), wide := h.wide, arc := fun b t => ?_, noArc := fun b t => ?_
           unread := fun b t v => (update_of_ne (by simp) _ _).trans (h.unread b t v), read := fun b a' c e => ?_
           x := fun n t => (update_of_ne (by simp) _ _).trans (h.x n t)
           coin := fun κ t => (update_of_ne (by simp) _ _).trans (h.coin κ t)
           noi := fun b t _ _ _ _ => (update_of_ne (by simp) _ _).trans (h.noi b t ..)
           dit := fun b t => (update_of_ne (by simp) _ _).trans (h.dit b t), agreed := fun b w e => ?_ }
  · by_cases e : b = a
    · subst e; simp
    · rw [update_of_ne (by simpa using e), update_of_ne e]
      exact h.arc b (by simpa [Pub.note, Seen.note, update_of_ne e] using t)
  · by_cases e : b = a
    · subst e; simp [Pub.note, Seen.note] at t
    · rw [update_of_ne (by simpa using e)]
      exact h.noArc b (by simpa [Pub.note, Seen.note, update_of_ne e] using t)
  · obtain ⟨y, h1, h2⟩ := h.read b a' c e
    refine ⟨y, (update_of_ne (by simp [Pub.blockCell]) _ _).trans h1, ?_⟩
    have : (s.note (.round a J υ v) ()).grid a' = s.grid a' := update_of_ne (off (h.sound.reader _ _ _ e).1) _ _
    rw [this]; exact h2
  · rw [update_of_ne (off (h.sound.settled b (h.sound.agreed b w e).1.1))]; exact h.agreed b w e

theorem spoilBlock {b} (al : s.seen.Allows N (.spoilBlock b)) (r) (w : Val p) :
    Blinded key (s.note (.spoilBlock b) r) (update T (s.blockCell b) (some w)) arcs := by
  refine { sound := h.sound.note al r, wide := h.wide
           arc := fun b t => (update_of_ne (by simp [Pub.blockCell]) _ _).trans (h.arc b t)
           noArc := fun b t => (update_of_ne (by simp [Pub.blockCell]) _ _).trans (h.noArc b t)
           unread := fun b' t v => ?_, read := fun b' a c e => ?_
           x := fun n t => (update_of_ne (by simp [Pub.blockCell]) _ _).trans (h.x n t)
           coin := fun κ t => (update_of_ne (by simp [Pub.blockCell]) _ _).trans (h.coin κ t)
           noi := fun b t _ _ _ _ => (update_of_ne (by simp [Pub.blockCell]) _ _).trans (h.noi b t ..)
           dit := fun b t => (update_of_ne (by simp [Pub.blockCell]) _ _).trans (h.dit b t), agreed := h.agreed }
  · have ne : b' ≠ b := fun e => by subst e; simp [Pub.note, Seen.note] at t
    rw [update_of_ne (by simp [Pub.blockCell, ne])]
    exact h.unread b' (by simpa [Pub.note, Seen.note, update_of_ne ne] using t) v
  · have ne : b' ≠ b := fun e' => by subst e'; simp [Pub.note, Seen.note] at e
    obtain ⟨y, h1, h2⟩ := h.read b' a c (by simpa [Pub.note, Seen.note, update_of_ne ne] using e)
    exact ⟨y, (update_of_ne (by simp [Pub.blockCell, ne]) _ _).trans h1, h2⟩

theorem spoilDither {a} (al : s.seen.Allows N (.spoilDither a)) (r) (w : Val p) :
    Blinded key (s.note (.spoilDither a) r) (update T (.dit a) (some w)) arcs := by
  refine { sound := h.sound.note al r, wide := h.wide
           arc := fun b t => (update_of_ne (by simp) _ _).trans (h.arc b t)
           noArc := fun b t => (update_of_ne (by simp) _ _).trans (h.noArc b t)
           unread := fun b t v => (update_of_ne (by simp) _ _).trans (h.unread b t v), read := fun b a c e => ?_
           x := fun n t => (update_of_ne (by simp) _ _).trans (h.x n t)
           coin := fun κ t => (update_of_ne (by simp) _ _).trans (h.coin κ t)
           noi := fun b t _ _ _ _ => (update_of_ne (by simp) _ _).trans (h.noi b t ..)
           dit := fun b t => ?_, agreed := h.agreed }
  · obtain ⟨y, h1, h2⟩ := h.read b a c e
    exact ⟨y, (update_of_ne (by simp [Pub.blockCell]) _ _).trans h1, h2⟩
  · have t : b ≠ a ∧ b ∉ s.seen.bared := by simpa [Pub.note, Seen.note] using t
    exact (update_of_ne (by simpa using t.1) _ _).trans (h.dit b t.2)

theorem low {a slots c} (al : s.seen.Allows N (.low a slots c)) {cs : p.Slot → Val p} {T' : Cells p}
    (h1 : ∀ b ∈ slots, T' (s.coreCell a b) = some (cs b)) (h2 : ∀ y, (∀ b ∈ slots, s.coreCell a b ≠ y) → T' y = T y) :
    Blinded key (s.note (.low a slots c) (onSlots slots (s.low key a cs c))) T' arcs := by
  have other {y} (hy : ∀ b v, y ≠ Cell.core b v) : T' y = T y := h2 y fun b _ e => hy _ _ e.symm
  have kept {b : Block p} {v} (t : ¬ (b.2 ∈ slots ∧ b.1 = (s.seen.plan a).born b.2)) : T' (.core b v) = T (.core b v) :=
    h2 _ fun l hl e => t (by
      have e : ((s.seen.plan a).born l, l) = b := by simpa [Pub.coreCell, Pub.blockCell] using (Cell.core.inj e).1
      subst e; exact ⟨hl, rfl⟩)
  have lows {b i} (t : b = a → p.slot i ∉ slots) (ψ) : (s.note (.low a slots c) ψ).seen.lows b i = s.seen.lows b i := by
    by_cases e : b = a
    · subst e; simp [Pub.note, Seen.note, t rfl]
    · simp [Pub.note, Seen.note, update_of_ne e]
  refine { sound := h.sound.note al _, wide := h.wide
           arc := fun b t => (other (by simp)).trans (h.arc b t), noArc := fun b t => (other (by simp)).trans (h.noArc b t)
           unread := fun b t v => ?_, read := fun b a' c' e => ?_
           x := fun n t => (other (by simp)).trans (h.x n t), coin := fun κ t => (other (by simp)).trans (h.coin κ t)
           noi := fun b t _ _ _ _ => (other (by simp)).trans (h.noi b t ..)
           dit := fun b t => (other (by simp)).trans (h.dit b t), agreed := fun b w e => ?_ }
  · have ne : ¬ (b.2 ∈ slots ∧ b.1 = (s.seen.plan a).born b.2) := fun e => by simp [Pub.note, Seen.note, e] at t
    exact (kept ne).trans (h.unread b (by simpa [Pub.note, Seen.note, ne] using t) v)
  · by_cases ne : b.2 ∈ slots ∧ b.1 = (s.seen.plan a).born b.2
    · have : a = a' ∧ c = c' := by simpa [Pub.note, Seen.note, ne] using e
      obtain ⟨rfl, rfl⟩ := this
      obtain ⟨b1, b2⟩ := b
      obtain ⟨hb, rfl⟩ : b2 ∈ slots ∧ b1 = (s.seen.plan a).born b2 := ne
      refine ⟨cs b2, h1 b2 hb, fun i hi => ?_⟩
      obtain rfl : p.slot i = b2 := hi
      simp [Pub.note, Seen.note, hb, onSlots, Pub.low, Pub.residue]
    · have e : s.seen.reader b = some (some (a', c')) := by simpa [Pub.note, Seen.note, ne] using e
      obtain ⟨y, h3, h4⟩ := h.read b a' c' e
      refine ⟨y, (kept ne).trans h3, fun i hi => (h4 i hi).trans (lows (fun e' t => ne ?_) _).symm⟩
      exact ⟨hi ▸ t, e' ▸ (h.sound.reader _ _ _ e).2⟩
  · refine ⟨(h.agreed b w e).1, (h.agreed b w e).2.1.trans (funext fun i => (lows (fun e' t => ?_) _).symm), (h.agreed b w e).2.2⟩
    have := (h.sound.agreed b w e).1.2.2 (p.slot i)
    rw [e', al.2.2 _ t] at this; cases this

theorem verdict {a v} (al : s.seen.Allows N (.verdict a v)) (r) {T' : Cells p}
    (h2 : ∀ y, y ≠ s.xCell a → y ≠ .coin v.kit → (∀ π u x Ω, y ≠ .noi a π u x Ω) → T' y = T y) :
    Blinded key (s.note (.verdict a v) r) T' arcs := by
  have m := (h.agreed a v al.1).2.2
  have pl := h.sound.plan_of_begun (h.sound.masks _ _ _ _ m).2
  refine { sound := h.sound.note al r, wide := h.wide
           arc := fun b t => (h2 _ (by simp [Pub.xCell]) (by simp) (by simp)).trans (h.arc b t)
           noArc := fun b t => (h2 _ (by simp [Pub.xCell]) (by simp) (by simp)).trans (h.noArc b t)
           unread := fun b t v => (h2 _ (by simp [Pub.xCell]) (by simp) (by simp)).trans (h.unread b t v)
           read := fun b a c e => ?_, x := fun n t => ?_, coin := fun κ t => ?_, noi := fun b t _ _ _ _ => ?_
           dit := fun b t => (h2 _ (by simp [Pub.xCell]) (by simp) (by simp)).trans (h.dit b t), agreed := h.agreed }
  · obtain ⟨y, h3, h4⟩ := h.read b a c e
    exact ⟨y, (h2 _ (by simp [Pub.xCell, Pub.blockCell]) (by simp [Pub.blockCell]) (by simp [Pub.blockCell])).trans h3, h4⟩
  · have t : n ≠ (s.seen.plan a).nonce ∧ n ∉ s.seen.tested := by simpa [Pub.note, Seen.note] using t
    exact (h2 _ (by simpa [Pub.xCell] using t.1) (by simp) (by simp)).trans (h.x n t.2)
  · have ne : κ ≠ v.kit := fun e => t a _ _ (e ▸ m) (.inl rfl)
    exact (h2 _ (by simp [Pub.xCell]) (by simpa using ne) (by simp)).trans (h.coin κ fun b c D e t' => t b c D e (.inr t'))
  · have ne : b ≠ a := fun e => t (e ▸ pl) (.inl (e ▸ rfl))
    exact (h2 _ (by simp [Pub.xCell]) (by simp) (by simp [ne])).trans (h.noi b (fun e t' => t e (.inr t')) ..)

/-! ## An attempt that has read all its blocks -/
variable {a : Name} {c : Chal} (all : s.seen.ReadAll a c)
include all
theorem drawn (b : p.Slot) : T (s.coreCell a b) ≠ none := by
  obtain ⟨w, hw, -⟩ := h.read _ _ _ (all.2.2 b)
  rw [Pub.coreCell, hw]; simp
theorem low_eq : s.low key a (s.held T a) c = s.seen.lows a := funext fun i => by
  obtain ⟨w, hw, e⟩ := h.read _ _ _ (all.2.2 (p.slot i))
  rw [← e i rfl]
  simp [Pub.low, Pub.residue, Pub.held, Pub.coreCell, hw]
theorem turned : s.seen.turn a ≠ none := (h.sound.begun a (h.sound.settled a all.1)).1
/-- Inside the window, the dither follows from opened values. -/
theorem dither_eq (ok : p.Ok) (short : size key.2.2 ≤ 4) (ins : ∀ i, p.Inside i (s.seen.lows a i)) :
    arcs a - s.gap a (s.held T a) = ditherOf (arcs a) ((s.seen.turn a).getD 0) (s.seen.lows a) := funext fun i => by
  obtain ⟨r1, r2, r3⟩ := ok.range ((s.seen.births ((s.seen.plan a).block i)).getD default) (s.grid a).2 (s.grid a).1
    (s.held T a (p.slot i)).core.1 (s.held T a (p.slot i)).core.2 i (h.sound.rounded a (h.turned all)).2.1
  have := lift_inside r1 r2 r3 (all.2.1.abs_scale_le short i) (ψ := s.seen.lows a i) (by
    rw [← h.low_eq all, Pub.low, ← modq_scale]; rfl) (ins i)
  simp only [Pub.gap, ditherOf, Pi.sub_apply, this]; ring
end Blinded

end MoulinCores.Late

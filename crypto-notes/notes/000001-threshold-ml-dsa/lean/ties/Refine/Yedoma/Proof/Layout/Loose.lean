import Refine.Yedoma.Proof.Gives
import Refine.Yedoma.Statement.Laid
/-! # The reading between the steps of a layout, where no digit of w₁ waits -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Builder
open _root_.seed_engine.program (Wire Public Picks Ring)
open _root_.ExactSeeds.Lines (Bit)
variable [X : Engine] {E : Sight} {V : Values} {u u' : Built} {α : Type} {k : ℕ}

/-- The reading in which runs may change, and the list of tops is empty. -/
def loose (E : Sight) (V : Values) : Reading Builder Wire Public :=
  { reading E V with
    Holds := fun b u => (reading E V).Holds b u ∧ u.tops = []
    Keeps := fun u u' => u.net.Within u'.net ∧ u.state.lists <+: u'.state.lists ∧ u'.state.narrow = u.state.narrow ∧ u.net.calls ≤ u'.net.calls
    Shows := fun u p c => (reading E V).Shows u p c ∧ ∀ x ∈ u.net.shown p, 0 < x.ready
    Tops := fun _ _ => False
    tops := fun _ => [] }

theorem shows_grow {p c} (a : u.net.Within u'.net) (h : (loose E V).Shows u p c) : (loose E V).Shows u' p c := by
  obtain ⟨⟨x, h1, h2, h3, h4, h5, h6⟩, h7⟩ := h
  exact ⟨⟨x, a.shown h1, h2, h3, h4, h5, h6.1.trans a.last, h6.2⟩, fun y e => by cases Option.mem_unique e (a.shown h1); exact h7 x h1⟩
theorem loosen {x : Makes α} {p : α → Built → Prop} (h : (reading E V).Gives k u x p) : (loose E V).Gives k u x p := by
  intro s hs hr
  obtain ⟨a, s', u', e, h1, ⟨l1, l2, ⟨k1, k2, -, k4, k5⟩, l4, l5, -⟩, h3⟩ := h s hs.1 hr
  exact ⟨a, s', u', e, ⟨h1, by simpa [reading, hs.2] using l2⟩, ⟨l1, rfl, ⟨k1, k2, k4, k5⟩, l4, l5, fun _ _ => shows_grow k1, fun _ => id⟩, h3⟩
theorem clear_loose (B : Builds E) (C : Clear Builder.gates (reading E V)) : Clear Builder.gates (loose E V) where
  refl _ := ⟨.refl _, List.prefix_rfl, rfl, le_rfl⟩
  trans _ _ _ a b := ⟨a.1.trans b.1, a.2.1.trans b.2.1, b.2.2.1.trans a.2.2.1, a.2.2.2.trans b.2.2.2⟩
  count s u w n h := C.count s u w n h.1
  xor u a b n h1 h2 := loosen (C.xor u a b n h1 h2)
  not u a n h := loosen (C.not u a n h)
  and u a p n h1 h2 := loosen (C.and u a p n h1 h2.1)
  zeros u n h := loosen (C.zeros u n h)
  concat u l h1 h2 h3 := loosen (C.concat u l h1 h2 h3)
  keep u l a n h := loosen (C.keep u l a n h)
  keepTop _ _ _ _ _ _ h := h.elim
  dot u a b z m n h1 h2 h3 h4 h5 h6 := loosen (C.dot u a b z m n h1 h2 h3 h4 h5 h6)
  «open» u a n h := by
    obtain ⟨x, h1, h2, rfl, h4, h5⟩ := h
    refine loosen (gives_sound fun s _ => ((gives_opens B (r := 0) h1 (by have := s.small; omega) h4).more (by simp [span, h2])).imp
      fun p u' l h => ?_)
    refine ⟨⟨⟨_, h.shown, h2, rfl, h4, rfl, by rw [h.2]; simp [Net.sends, Net.tick], Nat.succ_pos _⟩, fun y e => ?_⟩, fun g i hi => ?_⟩
    · cases Option.mem_unique e h.shown; exact Nat.succ_pos _
    · exact (Values.Agree.shownBit g h.shown h2 hi).trans (by simp [Rule.at, formAt, loose, reading])

/-- u' follows u. -/
structure Grows (V : Values) (u u' : Built) : Prop where
  within : u.net.Within u'.net
  lists : u.state.lists <+: u'.state.lists
  narrow : u'.state.narrow = u.state.narrow
  calls : u.net.calls ≤ u'.net.calls
  agree : V.Agree u'.net → V.Agree u.net
theorem Reading.Later.grows {t} (h : (loose E V).Later k t u u') : Grows V u u' := ⟨h.2.2.1.1, h.2.2.1.2.1, h.2.2.1.2.2.1, h.2.2.1.2.2.2, h.agrees⟩
theorem Grows.refl (u : Built) : Grows V u u := ⟨.refl _, List.prefix_rfl, rfl, le_rfl, id⟩
theorem Grows.trans {u''} (a : Grows V u u') (b : Grows V u' u'') : Grows V u u'' :=
  ⟨a.1.trans b.1, a.2.trans b.2, b.3.trans a.3, a.4.trans b.4, fun h => a.5 (b.5 h)⟩
theorem loose_sound {x : Makes α} {p : α → Built → Prop} (h : u.Sound → u.size + k ≤ room → u.state.tops = [] → (loose E V).Gives k u x p) :
    (loose E V).Gives k u x p := fun s hs hr => h hs.1.2.2.1 (by have := hs.1.2.2.1.small.1; change k ≤ room - _ at hr; omega)
  (by have := hs.1.2.2.2; rw [hs.2] at this; rw [hs.1.1]; exact List.forall₂_nil_left_iff.1 this) s hs hr
/-- A fact on each run of a step joins its claim. -/
theorem Reading.Gives.also {σ W S : Type} {R : Reading σ W S} {u : R.World} {x : Does σ α} {p : α → R.World → Prop} {t} {q : α → Prop}
    (h : R.Gives k u x p t) (hq : ∀ s a s', x s = some (a, s') → q a) : R.Gives k u x (fun a u' => p a u' ∧ q a) t := by
  intro s hs hr
  obtain ⟨a, s', u', e, h1, h2, h3⟩ := h s hs hr
  exact ⟨a, s', u', e, h1, h2, h3, hq s a s' e⟩
theorem get_bind {β : Type} {f : Builder → Makes β} {q : β → Built → Prop} (h : (loose E V).Gives k u (f u.state) q) :
    (loose E V).Gives k u (get >>= f) q := fun s hs hr => by
  have := h s hs hr
  rwa [show u.state = s from hs.1.1] at this
theorem need_bind {β : Type} {c : Prop} {f : Unit → Makes β} {q : β → Built → Prop} (hc : c) (h : (loose E V).Gives k u (f ()) q) :
    (loose E V).Gives k u (need c >>= f) q := fun s hs hr => by
  obtain ⟨a, s', u', e, h⟩ := h s hs hr
  exact ⟨a, s', u', run_bind.2 ⟨(), s, by simp [hc], e⟩, h⟩
theorem entry_bind {β : Type} {l : List α} {i a} {f : α → Makes β} {q : β → Built → Prop} (hc : l[i]? = some a)
    (h : (loose E V).Gives k u (f a) q) : (loose E V).Gives k u (entry l i >>= f) q := fun s hs hr => by
  obtain ⟨b, s', u', e, h⟩ := h s hs hr
  exact ⟨b, s', u', run_bind.2 ⟨a, s, by simp [entry, hc], e⟩, h⟩
theorem gives_join {β : Type} {c : Prop} [Decidable c] {a b : Makes α} {f : α → Makes β} {q : β → Built → Prop}
    (h : (loose E V).Gives k u ((if c then a else b) >>= f) q) : (loose E V).Gives k u (if c then a >>= f else b >>= f) q := by
  split
  · rwa [if_pos ‹_›] at h
  · rwa [if_neg ‹_›] at h
theorem Built.Sound.last_lt (h : u.Sound) : u.net.last + 8 < late := by have := h.small; have := late_big; omega

namespace Net
variable {n n' : Net} {c r r' : ℕ} {p : Public} {w : Wire} {ring : Ring} {made : Made}
theorem Replied.grow (h : n.Replied c r p) (a : n.Within n') (hr : r ≤ r') : n'.Replied c r' p := by
  obtain ⟨x, h1, h2, h3, h4, h5, h6⟩ := h; exact ⟨x, a.shown h1, h2, h3, h4, h5, h6.trans hr⟩
theorem Asked.grow (h : n.Asked ring c r p) (a : n.Within n') : n'.Asked ring c r p := ⟨a.shown h.1, h.2⟩
theorem Out.grow (h : n.Out c w) (a : n.Within n') : n'.Out c w := by
  obtain ⟨h1, x, h2, h3⟩ := h
  obtain ⟨o, h4, h5⟩ := a.node h2
  exact ⟨a.bits h1, _, h4, h5 h3⟩
theorem Is.grow (h : n.Is ring c r made w) (a : n.Within n') : n'.Is ring c r made w := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨o, h4, -⟩ := a.node h1
  exact ⟨_, h4, h2⟩
theorem Is.has (h : n.Is ring c r made w) : n.Has w := by obtain ⟨x, h, -⟩ := h; exact has_of h
end Net

variable (B : Builds E) (C : Clear Builder.gates (loose E V))
include B
/-- A pick from one vector of c bits. -/
theorem pick_one {w p c m r} (hw : u.net.Bits w c) (hp : u.net.Asked .Residue m r p) (hr : r ≤ u.net.last) :
    (loose E V).Gives 64 u (on (Build.pick [w] p)) fun y u' => u'.net.Bits y m ∧
      (V.Agree u'.net → ∀ l < m, V.bit y l = if V.list p l < c then V.bit w (V.list p l) else 0) := by
  refine (loosen (gives_pick B (l := [w]) (by simp) (by simpa using hw.has) hp.1 rfl rfl)).imp fun y u' l h => ?_
  have a := l.grows.within
  refine ⟨⟨_, h.1.node, rfl, rfl, hp.2, max_le ((Net.ready_last (by simpa using ⟨c, hw⟩)).trans a.last) (hr.trans a.last)⟩, fun g i hi => ?_⟩
  rw [g.bit h.1.node rfl hi]
  simp [Rule.at, joined, a.count hw.has, hw.count]
/-- An output. -/
theorem out_one {w c} (hw : u.net.Bits w c) : (loose E V).Gives 64 u (on (Build.output w)) fun _ u' => u'.net.Out c w := by
  obtain ⟨x, h1, h2⟩ := id hw
  exact (loosen (gives_output B h1)).imp fun _ u' l h => ⟨l.grows.within.bits hw, _, h.1.1, rfl⟩
/-- An open place after round r. -/
theorem open_one {w c r} (hw : u.net.Bits w c) (hr : r ≤ u.net.last) :
    (loose E V).Gives (64 + (2 * (c + 1) + c / 64)) u (Builder.open w r) fun p u' => u'.net.Replied c u'.net.last p ∧ (V.Agree u'.net → ∀ l < c, V.shownBit p l = V.bit w l) := by
  obtain ⟨x, h1, h2, rfl, h4, h5⟩ := id hw
  refine loose_sound fun s _ _ => (loosen ((gives_opens B h1 (by have := s.small; omega) h4).more (by simp [span, h2]))).imp fun p u' l h => ?_
  refine ⟨⟨_, h.shown, h2, rfl, h4, rfl, by rw [h.2]; simp [Net.sends, Net.tick]⟩, fun g i hi => ?_⟩
  rw [g.shownBit h.shown h2 hi]; simp [Rule.at, formAt]
include C
/-- The same pick from each vector of a list. -/
theorem pickEach_gives {l : List Wire} {p c m r} (hw : ∀ w ∈ l, u.net.Bits w c) (hp : u.net.Asked .Residue m r p) (hr : r ≤ u.net.last) :
    (loose E V).Gives (l.length * 64) u (Program.pickEach l p) fun y u' => y.length = l.length ∧ (∀ w ∈ y, u'.net.Bits w m) ∧
      (V.Agree u'.net → ∀ i < m, V.row y i = V.picked p c (V.row l) i) := by
  have := C.mapM (k := 64) (u := u) (l := l) (g := fun w => on (Build.pick [w] p)) (fun i y u' => u'.net.Bits y m ∧ (V.Agree u'.net → ∀ j < m,
    V.bit y j = if V.list p j < c then V.row l (V.list p j) i else 0))
    (fun i b u u' k a h => ⟨a.grows.within.bits h.1, fun g => h.2 (a.agrees g)⟩) fun i hi u' a =>
      (pick_one B (a.grows.within.bits (hw _ (List.getElem_mem hi))) (hp.grow a.grows.within) (hr.trans a.grows.within.last)).imp
        fun y _ _ h => ⟨h.1, by simpa [Values.row, hi] using h.2⟩
  refine this.imp fun y u' _ h => ⟨h.1, fun w m => ?_, fun g i hi => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; exact (h.2 i hi).1
  · funext j
    by_cases c' : j < y.length
    · have := (h.2 j c').2 g i hi
      simp only [Values.row, List.getElem?_eq_getElem c', Option.elim, Values.picked] at this ⊢
      rw [this]; split <;> rfl
    · have : l.length ≤ j := by omega
      simp only [Values.picked]; split <;> simp [Values.row, List.getElem?_eq_none (not_lt.1 c'), List.getElem?_eq_none this]
/-- Marks outputs. -/
theorem outputs_gives {l : List Wire} {c} (hw : ∀ w ∈ l, u.net.Bits w c) :
    (loose E V).Gives (l.length * 64) u (l.forM fun w => on (Build.output w)) fun _ u' => ∀ w ∈ l, u'.net.Out c w := by
  induction l generalizing u with
  | nil => exact C.pure (by simp)
  | cons w l ih =>
    refine C.bind (f := fun _ => l.forM fun w => on (Build.output w)) (out_one B (hw w (by simp))) (by simp) fun _ u' a h => ?_
    refine ((ih fun v m => a.grows.within.bits (hw v (by simp [m]))).more (by simp; omega)).imp fun _ u'' b g v m => ?_
    rcases List.mem_cons.1 m with rfl | m
    · exact h.grow b.grows.within
    · exact g v m

end Refine.Yedoma

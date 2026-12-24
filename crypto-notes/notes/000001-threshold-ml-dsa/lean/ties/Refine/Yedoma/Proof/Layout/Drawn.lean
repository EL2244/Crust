import Refine.Yedoma.Proof.Layout.Sources
import Refine.Yedoma.Proof.Layout.Draw
/-! # Steps 3 and 4 on all slots -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Builder Program Deal Classical
open _root_.seed_engine.program (Wire Public Picks Ring Family)
open _root_.ExactSeeds.Lines (Bit bit num agree fold NonceFits)
open profile (Kind)
variable [X : Engine] {E : Sight} {V : Values} {u u' : Built} {n n' : Net} {p : Profile} {o : Order} {U : U32} {turns : List ℕ}
  {D D' : Dealing} {l l' l'' : Slot} {s : ℕ}

/-- l' keeps what step 1 has left in l. -/
def Slot.Like (l l' : Slot) : Prop := l'.lots.map Lot.bare = l.lots.map Lot.bare ∧ l'.nonces = l.nonces ∧ l'.pools = l.pools ∧
  l'.digits = l.digits ∧ l'.masks = l.masks ∧ l'.maskOf = l.maskOf ∧
  l'.rounding.map (fun r => (r.lines, r.runs)) = l.rounding.map fun r => (r.lines, r.runs)
theorem Slot.Like.trans (a : l.Like l') (b : l'.Like l'') : l.Like l'' :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.1.trans a.2.2.2.2.1,
    b.2.2.2.2.2.1.trans a.2.2.2.2.2.1, b.2.2.2.2.2.2.trans a.2.2.2.2.2.2⟩
theorem Slot.Like.back (a : l.Like l') {r'} (h : r' ∈ l'.rounding) : ∃ r ∈ l.rounding, r'.lines = r.lines ∧ r'.runs = r.runs := by
  have := a.2.2.2.2.2.2
  rw [show l'.rounding = some r' from h] at this
  cases e : l.rounding <;> simp_all
theorem Slot.Like.on (a : l.Like l') {r} (h : r ∈ l.rounding) : ∃ r' ∈ l'.rounding, r'.lines = r.lines ∧ r'.runs = r.runs := by
  have := a.2.2.2.2.2.2
  rw [show l.rounding = some r from h] at this
  cases e : l'.rounding <;> simp_all
theorem Sourced.like (h : Sourced p o U turns D s l) (a : l.Like l') : Sourced p o U turns D s l' := by
  have ⟨a1, a2, a3, a4, a5, a6, a7⟩ := a
  refine ⟨a1.trans h.lots, by rw [a2, a4, a5]; exact h.covers, by rw [a2, a4, a5]; exact h.long, by rw [a2, a4, a5]; exact h.early,
    by rw [a2, a3, a4]; exact h.pools, by rw [a5, a6]; exact h.masks, by rw [a2, a4]; exact h.apart, ⟨fun e => h.rounding.1 ?_, fun r m => ?_⟩,
    by rw [a2, a4, a5]; exact ⟨h.sizes.1, h.sizes.2.1, h.sizes.2.2.1, fun r m => let ⟨_, m', e, _⟩ := a.back m; e ▸ h.sizes.2.2.2 _ m'⟩⟩
  · rw [e] at a7; simpa using a7.symm
  · obtain ⟨r', m', e1, e2⟩ := a.back m
    obtain ⟨x, g1, g2, g3⟩ := h.rounding.2 r' m'
    exact ⟨x, g1, g2, by simpa only [Lined, e1, e2] using g3⟩
theorem map_eq_of {α β : Type} {f : α → β} {R : α → α → Prop} {a b : List α} (h : List.Forall₂ R a b) (e : ∀ x y, R x y → f y = f x) :
    b.map f = a.map f := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [e _ _ h, ih]
theorem of_bare {a b : List Lot} (h : a.map Lot.bare = b) {x} (m : x ∈ a) : x.bare ∈ b := h ▸ List.mem_map_of_mem m
theorem Sourced.small (h : Sourced p o U turns D s l) (ho : o.Formed) : l.lots.length ≤ 3 ∧ ∀ x ∈ l.lots, 0 < x.count ∧ x.first + x.count ≤ 64 :=
  ⟨by have := congrArg List.length h.lots; have := (lotsIn_sorted (p := p) (o := o) (s := s)).2; simp at *; omega,
    fun x m => ⟨(lotsIn_mem (of_bare h.lots m)).1, (lotsIn_small ho).2 x.bare (of_bare h.lots m)⟩⟩
theorem Sourced.few (h : Sourced p o U turns D s l) (ho : o.Formed) : (∀ x ∈ l.lots, x.count ≤ perSlot p) ∧
    (l.lots.map (·.lanes)).sum ≤ 58 * perSlot p ∧ (l.lots.map fun x => x.size * x.count).sum ≤ 2816 * perSlot p := by
  obtain ⟨-, c2, c3, c4⟩ := lotsIn_counts (p := p) (s := s) ho
  rw [← h.lots, List.map_map] at c2 c4
  exact ⟨fun x m => c3 x.bare (of_bare h.lots m), c2, c4⟩

def Lot.core (x : Lot) : Lot := { x with digits := [], lambda := none }
/-- A slot after step 3, with the flags of its nonces and the bits of its digits. -/
structure Drew (V : Values) (n : Net) (D : Dealing) (l : Slot) (near : List Flagged) (bits : List (List Wire)) (r0 r2 : ℕ) : Prop where
  nonces : (0 < l.nonces.groups → 0 < r0 ∧ l.top.length = 3) ∧ (∀ q ∈ l.top, n.Replied l.nonces.count r0 q) ∧
    (l.nonces.groups = 0 → l.top = [] ∧ ∀ x ∈ l.lots, x.kind = .Low)
  places : ∀ x ∈ l.lots, if x.kind = .Low then x.places = none else ∃ q ∈ x.places, n.Asked .Residue (x.count * x.size) r0 q
  digits : 0 < r2 ∧ l.digitTop.length = 4 ∧ (∀ q ∈ l.digitTop, n.Replied l.digits.count r2 q) ∧
    (V.Agree n → ∀ k < l.digits.count, ∀ i < 4, V.shownRow l.digitTop k i = bit (fold 10 3 (V.line D l.digits k)) (6 + i))
  bits : List.Forall₂ (fun x v => x.Dealt V n r2 (r2 + 1) l.digits.count (fun k => bit (fold 10 3 (V.line D l.digits k))) v) l.lots bits
  flags : ∃ z : ℕ → ℕ → Bit, (V.Agree n → ∀ k < l.nonces.count, NonceFits D.code.gap (V.line D l.nonces k) (num 3 (V.shownRow l.top k)) (z k)) ∧
    List.Forall₂ (fun x f => ∃ q ∈ x.places, Flags V n (V.Agree n) x (nonceNear V l.nonces.count z x q) f)
      ((l.lots.map Lot.core).filter (·.kind ≠ .Low)) near
theorem Drew.grow {near bits r0 r0' r2} (h : Drew V u.net D l near bits r0 r2) (a : Grows V u u') (e : r0 = 0 ∨ r0 = r0') :
    Drew V u'.net D l near bits r0' r2 := by
  obtain ⟨⟨n1, n2, n3⟩, h2, ⟨d1, d2, d3, d4⟩, d5, z, f1, f2⟩ := h
  have key : r0 = r0' ∨ l.nonces.groups = 0 := by
    by_cases c : l.nonces.groups = 0
    · exact .inr c
    · have := (n1 (by omega)).1; omega
  refine ⟨⟨fun c => ⟨by have := (n1 c).1; omega, (n1 c).2⟩, fun q m => ?_, n3⟩, fun x m => ?_, ⟨d1, d2, fun q m => (d3 q m).grow a.within le_rfl,
    fun g => d4 (a.agree g)⟩, d5.imp fun _ _ h => h.grow a le_rfl, z, fun g => f1 (a.agree g),
    f2.imp fun _ _ ⟨q, m, h⟩ => ⟨q, m, h.grow a.within a.agree⟩⟩
  · rcases key with rfl | c
    · exact (n2 q m).grow a.within le_rfl
    · simp [(n3 c).1] at m
  · have := h2 x m
    split
    · rwa [if_pos ‹_›] at this
    · rw [if_neg ‹_›] at this
      obtain rfl : r0 = r0' := key.resolve_right fun c => ‹¬ _› ((n3 c).2 x m)
      exact this.imp fun q h => ⟨h.1, h.2.grow a.within⟩
theorem Drew.same {near bits r0 r2} (h : Drew V n D l near bits r0 r2) (g : Sourced p o U turns D s l) (e : Same D D') :
    Drew V n D' l near bits r0 r2 := by
  have e1 := V.line_same e g.covers.1 g.early.1
  have e2 := V.line_same e g.covers.2.1 g.early.2.1
  exact ⟨h.1, h.2, e2 ▸ h.3, e2 ▸ h.4, by rw [e1, e.1]; exact h.5⟩

variable (H : Below E)
include H
theorem draw_gives (ho : o.Formed) {K : Code} {x : Drawn} (h : Sourced p o U turns D s l) (h1 : l.lots = (lotsIn p o s).1) (h2 : l.top = [])
    (hD : Dealt D u.net) (hc : D.code = K) (op : Opened D u.net false 1) (hx : x.nonces ≤ u.net.last) :
    (loose E V).Gives (2594520 * perSlot p + 3367400) u (draw K D l x) fun y u' => l.Like y.1 ∧ y.1.rounding = l.rounding ∧ y.2.nonces ≤ u'.net.last ∧
      y.2.digits ≤ u'.net.last ∧ ∃ near bits, y.2.near = x.near ++ [near] ∧ y.2.bits = x.bits ++ [bits] ∧ (y.2.steady → x.steady ∧
        (x.nonces = 0 ∨ x.nonces = y.2.nonces) ∧ (x.digits = 0 ∨ x.digits = y.2.digits) ∧ Drew V u'.net D y.1 near bits y.2.nonces y.2.digits) := by
  have C := H.C (V := V)
  have sm := h.small ho
  have sz := h.sizes
  unfold draw
  refine gives_join (C.bind (k₁ := 2430720 * perSlot p + 1370000) (p := fun (y : Slot × List Flagged × ℕ) u' =>
    y.1 = { l with top := y.1.top, lots := y.1.lots } ∧ y.1.lots.map Lot.bare = l.lots.map Lot.bare ∧ y.2.2 ≤ u'.net.last ∧
    ((0 < l.nonces.groups → 0 < y.2.2 ∧ y.1.top.length = 3) ∧ (∀ q ∈ y.1.top, u'.net.Replied l.nonces.count y.2.2 q) ∧
      (l.nonces.groups = 0 → y.1.top = [] ∧ ∀ x ∈ y.1.lots, x.kind = .Low)) ∧
    (∀ x ∈ y.1.lots, if x.kind = .Low then x.places = none else ∃ q ∈ x.places, u'.net.Asked .Residue (x.count * x.size) y.2.2 q) ∧
    ∃ z : ℕ → ℕ → Bit, (V.Agree u'.net → ∀ k < l.nonces.count, NonceFits D.code.gap (V.line D l.nonces k) (num 3 (V.shownRow y.1.top k)) (z k)) ∧
      List.Forall₂ (fun x f => ∃ q ∈ x.places, Flags V u'.net (V.Agree u'.net) x (nonceNear V l.nonces.count z x q) f)
        ((y.1.lots.map Lot.core).filter (·.kind ≠ .Low)) y.2.1) ?_ (by omega) ?_)
  · split
    · refine ((nonces_gives H hD hc h.covers.1 h.early.1 op h.long.1
        ⟨sm.1, fun x m => ⟨by have := (sm.2 x m).2; omega, (h.few ho).1 x m⟩⟩).more (by omega)).imp ?_
      rintro y u₁ - ⟨g1, g2, g3, g4, g5, g6, z, g7, g8⟩
      refine ⟨g1, map_eq_of g6 fun a b e => by rw [e.1]; rfl, g3, ⟨fun _ => ⟨g2, g4⟩, g5, fun c => by omega⟩, fun b m => ?_, z, g7, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
        obtain ⟨e1, e2⟩ := (List.forall₂_iff_get.1 g6).2 i (g6.length_eq ▸ hi) hi
        have := (lotsIn_mem (p := p) (o := o) (s := s) (x := l.lots[i]'(g6.length_eq ▸ hi)) (by rw [← h1]; exact List.getElem_mem _)).2.1
        simp only [List.get_eq_getElem] at e1 e2
        rw [show y.1.lots[i].kind = (l.lots[i]'(g6.length_eq ▸ hi)).kind by rw [e1]]
        split
        · rw [if_pos ‹_›] at e2; rw [e2, this]
        · rw [if_neg ‹_›] at e2; rw [e1]; exact e2
      · rw [List.filter_map, List.forall₂_map_left_iff]; exact g8
    · have low : ∀ x ∈ l.lots, x.kind = .Low := fun x m => by
        by_contra c; exact ‹¬ _› (h.pools.2.2.2.1.2 ⟨x, h1 ▸ m, c⟩)
      refine C.pure ⟨rfl, rfl, hx, ⟨fun c => absurd c ‹_›, by simp [h2], fun _ => ⟨h2, low⟩⟩,
        fun x m => by rw [if_pos (low x m)]; exact (lotsIn_mem (h1 ▸ m)).2.1, 0, fun _ k hk => ?_, ?_⟩
      · simp [Lines.count, show l.nonces.groups = 0 by omega] at hk
      · rw [List.filter_eq_nil_iff.2 (by simpa [Lot.core] using low)]; exact .nil
  rintro ⟨l₁, near, first⟩ u₁ a₁ ⟨e₁, b₁, g1, ⟨g2, g3, g4⟩, g5, z, g6, g7⟩
  dsimp only at *
  have last := Proof.dealLasts.1 D _ _ a₁.grows.within a₁.grows.calls
  have k₁ : l.Like l₁ := by rw [e₁]; exact ⟨b₁, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have s₁ := h.like k₁
  have sm := s₁.small ho
  refine C.bind (allDigits_gives H (last.1 hD) hc s₁.covers.2.1 s₁.early.2.1 (last.2 _ _ op) s₁.long.2.1
    ⟨sm.1, fun x m => by have := (sm.2 x m).2; omega⟩) (by have := s₁.sizes.2.1; omega) ?_
  rintro ⟨l₂, bits, ready⟩ u₂ a₂ ⟨e₂, d1, d2, d3, d4, d5, d6, d7⟩
  dsimp only at *
  have rest : ∀ x v r, Lot.Dealt x V u₂.net ready r l₁.digits.count (fun k => bit (fold 10 3 (V.line D l₁.digits k))) v →
      ∀ q ∈ x.digits.flatMap (·.rest), u₂.net.Replied x.lanes u₂.net.last q := by
    rintro x v r ⟨a, b, _, _, e, -, h1, h2⟩ q m
    simp only [e, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at m
    rcases m with m | m; exacts [(h1.2.2.2.2.1 q m).2, (h2.2.2.2.2.1 q m).2]
  refine H.latest_bind (fun q m => ?_) fun r _ r1 _ => C.pure ?_
  · obtain ⟨x, m1, m2⟩ := List.mem_flatMap.1 m
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m1
    exact ⟨_, rest _ _ _ ((List.forall₂_iff_get.1 d7).2 i hi (d7.length_eq ▸ hi)) q m2⟩
  have core : l₂.lots.map Lot.core = l₁.lots.map Lot.core := map_eq_of d6 fun a b e => by rw [e]; rfl
  have w := a₂.grows
  refine ⟨k₁.trans (by rw [e₂]; exact ⟨map_eq_of d6 fun a b e => by rw [e]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩), by rw [e₂, e₁],
    g1.trans w.within.last, d2, near, bits, rfl, rfl, fun st => ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at st
  have back : ∀ x ∈ l₂.lots, ∃ y ∈ l₁.lots, x = { y with digits := x.digits } := fun x m => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    exact ⟨_, List.getElem_mem (d6.length_eq ▸ hi), (List.forall₂_iff_get.1 d6).2 i (d6.length_eq ▸ hi) hi⟩
  have en : l₂.nonces = l.nonces ∧ l₂.top = l₁.top ∧ l₂.digits = l₁.digits := by rw [e₂, e₁]; exact ⟨rfl, rfl, rfl⟩
  refine ⟨st.1, st.2.1, st.2.2.1, ?_, fun x m => ?_, by rw [en.2.2]; exact ⟨d1, d3, d4, d5⟩, ?_, z, ?_⟩
  · rw [en.1, en.2.1]
    exact ⟨g2, fun q m => (g3 q m).grow w.within le_rfl, fun c => ⟨(g4 c).1, fun x m => by obtain ⟨y, m', e⟩ := back x m; rw [e]; exact (g4 c).2 y m'⟩⟩
  · obtain ⟨y, m', e⟩ := back x m
    have := g5 y m'
    rw [e]; dsimp only
    split
    · rwa [if_pos ‹_›] at this
    · rw [if_neg ‹_›] at this; exact this.imp fun q h => ⟨h.1, h.2.grow w.within⟩
  · rw [en.2.2]
    refine List.forall₂_iff_get.2 ⟨d7.length_eq, fun i h1 h2 => ?_⟩
    obtain ⟨a, b, v, v', e, e', ⟨p1, p2, p3, p4, p5, p6⟩, q1, q2, q3, q4, q5, q6⟩ := (List.forall₂_iff_get.1 d7).2 i h1 h2
    have mem : ∀ q ∈ a.rest ++ b.rest, q ∈ l₂.lots.flatMap fun y => y.digits.flatMap (·.rest) := fun q m =>
      List.mem_flatMap.2 ⟨_, List.get_mem _ ⟨i, h1⟩, by rw [e]; simpa using m⟩
    exact ⟨a, b, v, v', e, e', ⟨p1, p2, p3, p4, fun q m => ⟨(r1 q (mem q (by simp [m])) _ _ (p5 q m).1).grow (.refl _) st.2.2.2, (p5 q m).2⟩, p6⟩,
      q1, q2, q3, q4, fun q m => ⟨(r1 q (mem q (by simp [m])) _ _ (q5 q m).1).grow (.refl _) st.2.2.2, (q5 q m).2⟩, q6⟩
  · rw [en.1, en.2.1, core]
    exact ⟨fun g => g6 (w.agree g), g7.imp fun _ _ ⟨q, m, h⟩ => ⟨q, m, h.grow w.within w.agree⟩⟩
theorem allDrawn_gives (ho : o.Formed) {K : Code} {all : List (ℕ × Slot)} (hD : Dealt D u.net) (hc : D.code = K) (op : Opened D u.net false 1)
    (h : ∀ l ∈ all, l.1 < u.net.terms.slots.val ∧ Sourced p o U turns D l.1 l.2 ∧ l.2.lots = (lotsIn p o l.1).1 ∧ l.2.top = []) :
    (loose E V).Gives (all.length * (2594520 * perSlot p + 3367500)) u (allDrawn K D all) fun y u' => y.1.length = all.length ∧ y.2.near.length = all.length ∧
      y.2.bits.length = all.length ∧ y.2.nonces ≤ u'.net.last ∧ y.2.digits ≤ u'.net.last ∧ ∀ j (h : j < y.1.length),
        (∃ l ∈ all[j]?, y.1[j].1 = l.1 ∧ l.2.Like y.1[j].2 ∧ y.1[j].2.rounding = l.2.rounding) ∧
        (y.2.steady → Drew V u'.net D y.1[j].2 y.2.near[j]! y.2.bits[j]! y.2.nonces y.2.digits) := by
  have C := H.C (V := V)
  refine C.foldlM (fun i (y : List (ℕ × Slot) × Drawn) u' => y.1.length = i ∧ y.2.near.length = i ∧
      y.2.bits.length = i ∧ y.2.nonces ≤ u'.net.last ∧ y.2.digits ≤ u'.net.last ∧ ∀ j (h : j < y.1.length),
        (∃ l ∈ all[j]?, y.1[j].1 = l.1 ∧ l.2.Like y.1[j].2 ∧ y.1[j].2.rounding = l.2.rounding) ∧
        (y.2.steady → Drew V u'.net D y.1[j].2 y.2.near[j]! y.2.bits[j]! y.2.nonces y.2.digits)) (by simp) ?_
  rintro i hi ⟨out, x⟩ u₁ a₁ ⟨h1, h2, h3, h4, -, h6⟩
  dsimp only at *
  obtain ⟨g1, g2, g3, g4⟩ := h _ (List.getElem_mem hi)
  refine C.bind (loosen (gives_turnTo H.B (a₁.grows.within.terms ▸ g1))) (by omega) fun _ u₂ a₂ _ => ?_
  have w := a₁.grows.trans a₂.grows
  have last := Proof.dealLasts.1 D _ _ w.within w.calls
  refine C.bind (draw_gives H ho g2 g3 g4 (last.1 hD) hc (last.2 _ _ op) (h4.trans a₂.grows.within.last)) (by omega) ?_
  rintro ⟨l, y⟩ u₃ a₃ ⟨k1, k2, k3, k4, near, bits, k5, k6, k7⟩
  dsimp only at *
  refine C.pure ⟨by simp [h1], by simp [k5, h2], by simp [k6, h3], k3, k4, fun j hj => ?_⟩
  by_cases c : j < out.length
  · simp only [List.getElem_append_left c, k5, k6, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (h2 ▸ h1 ▸ c),
      List.getElem?_append_left (h3 ▸ h1 ▸ c)]
    refine ⟨(h6 j c).1, fun st => ?_⟩
    obtain ⟨s1, s2, s3, -⟩ := k7 st
    have := (h6 j c).2 s1
    simp only [List.getElem!_eq_getElem?_getD] at this
    obtain e : x.digits = y.digits := s3.resolve_left (by have := this.digits.1; omega)
    exact e ▸ this.grow (a₂.grows.trans a₃.grows) s2
  · obtain rfl : j = i := by simp at hj; omega
    subst h1
    simp only [List.getElem_concat_length, k5, k6]
    exact ⟨⟨_, List.getElem?_eq_getElem hi, rfl, k1, k2⟩, fun st => by
      rw [← h2, List.getElem!_eq_getElem?_getD, List.getElem?_concat_length, h2, ← h3, List.getElem!_eq_getElem?_getD, List.getElem?_concat_length]
      exact (k7 st).2.2.2⟩
/-- The forms of D' of slot s, if it has them. -/
def Differs (n : Net) (p : Profile) (o : Order) (r s : ℕ) (l : Slot) : Prop := ∀ x ∈ l.rounding,
  if 0 < p.leaders then x.opened = [] else Pieces.Cover n ((share p o.attempts.length s).2 * 1536) r x.opened
omit H in
theorem Differs.grow {r} (h : Differs n p o r s l) (a : n.Within n') : Differs n' p o r s l := fun x m => by
  have := h x m
  split
  · rwa [if_pos ‹_›] at this
  · rw [if_neg ‹_›] at this
    refine ⟨this.1, this.2.1, this.2.2.1, fun k hk => ?_⟩
    obtain ⟨⟨_, e⟩, e'⟩ := this.2.2.2 k hk
    obtain ⟨_, e, -⟩ := a.node e
    exact ⟨⟨_, e⟩, a.shown e'⟩
theorem differences_gives (hp : p.Valid) (ho : o.Formed) {all : List (ℕ × Slot)} {r} (hr : r ≤ u.net.last)
    (h : ∀ l ∈ all, l.1 < u.net.terms.slots.val ∧ ∀ x ∈ l.2.rounding, x.opened = []) :
    (loose E V).Gives (all.length * 300000) u (differences p o all r) fun y u' => y.length = all.length ∧ ∀ j (h : j < y.length),
      (∃ l ∈ all[j]?, y[j] = (l.1, { l.2 with rounding := y[j].2.rounding }) ∧ l.2.Like y[j].2) ∧ Differs u'.net p o r y[j].1 y[j].2 := by
  have C := H.C (V := V)
  refine C.mapM (fun j (y : ℕ × Slot) u' => (∃ l ∈ all[j]?, y = (l.1, { l.2 with rounding := y.2.rounding }) ∧ l.2.Like y.2) ∧
    Differs u'.net p o r y.1 y.2) (fun _ _ _ _ _ a h => ⟨h.1, h.2.grow a.grows.within⟩) fun j hj u₁ a₁ => ?_
  obtain ⟨g1, g2⟩ := h _ (List.getElem_mem hj)
  have e := List.getElem?_eq_getElem hj
  generalize all[j] = l at *
  obtain ⟨s, l⟩ := l
  refine C.bind (loosen (gives_turnTo H.B (a₁.grows.within.terms ▸ g1))) (by omega) fun _ u₂ a₂ _ => ?_
  have same : l.Like l := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  split
  · exact C.pure ⟨⟨_, e, rfl, same⟩, fun x m => by rw [if_pos ‹_›]; exact g2 x m⟩
  cases er : l.rounding with
  | none =>
    exact C.bind (C.pure (p := fun a _ => a = none) (k := 0) rfl) (by omega) fun _ _ _ h => C.pure
      ⟨⟨_, e, rfl, by subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [er]⟩⟩, by subst h; nofun⟩
  | some x =>
    have := hp.sizes
    have c := (share_le (p := p) (count := o.attempts.length) (s := s)).1
    have := ho.counts
    refine C.bind (k₁ := 299200) (p := fun a u' => ∃ y, a = some { x with opened := y } ∧
      Pieces.Cover u'.net ((share p o.attempts.length s).2 * 1536) r y) (C.map (loose_sound fun sd _ _ => get_bind (C.bind
        (loosen ((H.pieces E V H.B H.serves).2.1 u₂ _ _ _ r (by split <;> omega) (by split <;> omega) sd.sets.2.2.1 (by simp only [lanes]; omega)
          (by have := sd.small; have := (a₁.grows.trans a₂.grows).within.last; omega))) (by split <;> omega)
        fun y _ _ h => C.pure ⟨y, rfl, h.2.1⟩))) (by omega) ?_
    rintro _ u₃ - ⟨y, rfl, g⟩
    exact C.pure ⟨⟨_, e, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [er]⟩⟩, fun z m => by cases m; rw [if_neg ‹_›]; exact g⟩

end Refine.Yedoma

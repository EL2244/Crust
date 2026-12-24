import Refine.Yedoma.Proof.Layout.Words
import Refine.Yedoma.Proof.Layout.Facts
/-! # Step 3 returns: nonces and digits -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Builder Program Deal Classical
open _root_.seed_engine.program (Wire Public Picks Ring Family)
open _root_.ExactSeeds.Lines (Bit bit num agree fold NonceFits)
open profile (Kind)
variable [X : Engine] {E : Sight} {V : Values} {u u' : Built} {n n' : Net}

/-- The digits with their low bits l, where f gives the digits of the c lines, and all replies stand after round r. -/
def Digits.Drawn (x : Digits) (V : Values) (n : Net) (bits m tops r c : ℕ) (f : ℕ → ℕ → Bit) (l : List Wire) : Prop :=
  x.bits = bits ∧ n.Asked .Residue m tops x.picks ∧ n.Asked .Bit m tops x.has ∧ x.rest.length = 6 - bits ∧
  (∀ u ∈ x.rest, n.Replied m r u ∧ n.Replied m n.last u) ∧ l.length = bits ∧ (∀ w ∈ l, n.Bits w m) ∧ tops ≤ n.last ∧
  (V.Agree n → ∀ k < m, (∀ b < bits, V.row l k b = V.picked x.picks c f k b) ∧
    ∀ b < 6 - bits, V.shownRow x.rest k b = V.picked x.picks c f k (bits + b))
theorem Digits.Drawn.grow {x : Digits} {bits m tops r r' c f l} (h : x.Drawn V u.net bits m tops r c f l) (a : Grows V u u') (hr : r ≤ r') :
    x.Drawn V u'.net bits m tops r' c f l := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2.grow a.within, h3.grow a.within, h4, fun p m => ⟨(h5 p m).1.grow a.within hr, (h5 p m).2.grow a.within a.within.last⟩, h6,
    fun w m => a.within.bits (h7 w m), h8.trans a.within.last, fun g => h9 (a.agree g)⟩
/-- The flag and payload of a lot hold φ a i for place i of part a. -/
def Flags (V : Values) (n : Net) (ok : Prop) (x : Lot) (φ : ℕ → ℕ → Bit × (ℕ → Bit)) (y : Flagged) : Prop :=
  y.2.length = payloadSize x.kind ∧ (∀ w ∈ y.1 :: y.2, n.Bits w (x.size * x.count)) ∧ (ok → ∀ a < x.count, ∀ i < x.size,
    let k := (shape x.kind).lane x.count i a
    (V.bit y.1 k, fun b => if x.kind = .Low ∨ b < 9 then V.row y.2 k b else if b = 10 then V.row y.2 k 9 else 0) = φ a i)
theorem Flags.grow {x φ y} {ok ok' : Prop} (h : Flags V n ok x φ y) (a : n.Within n') (g : ok' → ok) : Flags V n' ok' x φ y :=
  ⟨h.1, fun w m => a.bits (h.2.1 w m), fun k => h.2.2 (g k)⟩
/-- The flag and payload of a nonce, from the digits y of c lines. -/
def nonceNear (V : Values) (c : ℕ) (y : ℕ → ℕ → Bit) (x : Lot) (p : Picks) (a i : ℕ) : Bit × (ℕ → Bit) :=
  let z := V.picked p c y ((shape x.kind).lane x.count i a)
  (agree z 9 19, fun b => if b < 9 then z b else if b = 10 then z 19 else 0)
theorem shape_bits (k : Kind) : 4 ≤ (shape k).inner ∧ (shape k).inner ≤ 6 ∧ 4 ≤ (shape k).outer ∧ (shape k).outer ≤ 5 ∧
    (shape k).slots ≤ 26 ∧ (shape k).places ≤ 1536 ∧ 0 < (shape k).slots := by cases k <;> simp [shape]
theorem row_append {l m : List Wire} {k b} : V.row (l ++ m) k b = if b < l.length then V.row l k b else V.row m k (b - l.length) := by
  simp only [Values.row, List.getElem?_append]; split <;> rfl
theorem shownRow_append {l m : List Public} {k b} :
    V.shownRow (l ++ m) k b = if b < l.length then V.shownRow l k b else V.shownRow m k (b - l.length) := by
  simp only [Values.shownRow, List.getElem?_append]; split <;> rfl

variable (H : Below E)
include H
theorem digitsOf_gives {all : List Wire} {bits m r c} (h6 : all.length = 6) (hw : ∀ w ∈ all, u.net.Bits w c) (hb : bits ≤ 6) (hm' : m ≤ 1664)
    (hr : r ≤ u.net.last) : (loose E V).Gives 22000 u (digitsOf all bits m r) fun y u' =>
      y.1.Drawn V u'.net bits m r u'.net.last c (V.row all) y.2 := by
  have C := H.C (V := V)
  have hm : m < lanes := hm'.trans_lt (by decide)
  refine loose_sound fun s _ _ => C.bind (loosen (gives_picks H.B hm (by have := s.last_lt; omega))) (by omega) fun p u₁ a₁ h₁ => ?_
  refine C.bind (loosen (gives_givenPublic H.B hm (by have := s.last_lt; omega))) (by omega) fun v u₂ a₂ h₂ => ?_
  have hp : u₂.net.Asked .Residue m r p := Net.Asked.grow ⟨h₁.1.shown, hm⟩ a₂.grows.within
  have w₀ := a₁.grows.trans a₂.grows
  refine C.bind (C.foldlM (k := 3500) (fun i (x : List Wire × List Public) u => x.1.length = min i bits ∧ x.2.length = i - bits ∧
      (∀ w ∈ x.1, u.net.Bits w m) ∧ (∀ p ∈ x.2, u.net.Replied m u.net.last p) ∧ (V.Agree u.net → ∀ k < m,
        (∀ b < min i bits, V.row x.1 k b = V.picked p c (V.row all) k b) ∧ ∀ b < i - bits, V.shownRow x.2 k b = V.picked p c (V.row all) k (bits + b)))
    (by simp) ?_) (by simp) ?_
  · rintro i hi x u₃ a₃ ⟨h1, h2, h3, h4, h5⟩
    simp only [List.length_range] at hi
    simp only [List.getElem_range]
    have w₁ := w₀.trans a₃.grows
    refine entry_bind (List.getElem?_eq_getElem (by omega)) (C.bind (pick_one H.B (w₁.within.bits (hw _ (List.getElem_mem _)))
      (hp.grow a₃.grows.within) (hr.trans w₁.within.last)) (by omega) fun w u₄ a₄ h => ?_)
    have val : V.Agree u₄.net → ∀ k < m, V.bit w k = V.picked p c (V.row all) k i := fun g k hk => by
      rw [h.2 g k hk]; simp only [Values.picked]; split <;> simp [Values.row, show i < all.length by omega]
    split
    · refine C.pure ⟨by simp; omega, by simp; omega, fun v m => ?_, fun v m => (h4 v m).grow a₄.grows.within a₄.grows.within.last,
        fun g k hk => ⟨fun b hb => ?_, fun b hb => by omega⟩⟩
      · rcases List.mem_append.1 m with m | m
        · exact a₄.grows.within.bits (h3 v m)
        · cases List.mem_singleton.1 m; exact h.1
      · rw [row_append]; split
        · exact (h5 (a₄.agrees g) k hk).1 b (by omega)
        · obtain rfl : b = i := by omega
          simpa [Values.row, h1, show min b bits = b by omega] using val g k hk
    · refine C.bind (open_one H.B h.1 (hr.trans (w₁.trans a₄.grows).within.last)) (by omega) fun q u₅ a₅ h' => C.pure ?_
      have w := a₄.grows.trans a₅.grows
      refine ⟨by simp; omega, by simp; omega, fun v m => w.within.bits (h3 v m), fun v m => ?_,
        fun g k hk => ⟨fun b hb => (h5 (w.agree g) k hk).1 b (by omega), fun b hb => ?_⟩⟩
      · rcases List.mem_append.1 m with m | m
        · exact (h4 v m).grow w.within w.within.last
        · cases List.mem_singleton.1 m; exact h'.1
      · rw [shownRow_append]; split
        · exact (h5 (w.agree g) k hk).2 b (by omega)
        · obtain rfl : i = bits + b := by omega
          simpa [Values.shownRow, h2, h'.2 g k hk] using val (a₅.agrees g) k hk
  · rintro ⟨low, rest⟩ u₃ a₃ ⟨h1, h2, h3, h4, h5⟩
    simp only [List.length_range] at h1 h2 h5
    exact C.pure ⟨rfl, hp.grow a₃.grows.within, Net.Asked.grow ⟨h₂.1.shown, hm⟩ a₃.grows.within, h2, fun p m => ⟨h4 p m, h4 p m⟩,
      by simpa [hb] using h1, h3, hr.trans (w₀.trans a₃.grows).within.last, fun g k hk => ⟨fun b hb => (h5 g k hk).1 b (by omega), (h5 g k hk).2⟩⟩
omit H in
/-- The digits of a lot, with their bits v end to end. -/
def Lot.Dealt (x : Lot) (V : Values) (n : Net) (tops r c : ℕ) (f : ℕ → ℕ → Bit) (v : List Wire) : Prop := ∃ a b l m, x.digits = [a, b] ∧
  v = l ++ m ∧ a.Drawn V n (shape x.kind).inner x.lanes tops r c f l ∧ b.Drawn V n (shape x.kind).outer x.lanes tops r c f m
omit H in
theorem Lot.Dealt.grow {x : Lot} {tops r r' c f l} (h : x.Dealt V u.net tops r c f l) (a : Grows V u u') (hr : r ≤ r') :
    x.Dealt V u'.net tops r' c f l := by
  obtain ⟨_, _, _, _, h1, h2, h3, h4⟩ := h
  exact ⟨_, _, _, _, h1, h2, h3.grow a hr, h4.grow a hr⟩
omit H in
theorem Lot.lanes_lt {x : Lot} (h : x.count ≤ 64) : x.lanes < Yedoma.lanes ∧ x.count * x.size < Yedoma.lanes ∧ x.lanes ≤ 1664 ∧
    x.count * x.size ≤ x.count * 1536 := by
  have := shape_bits x.kind
  have h1 := Nat.mul_le_mul this.2.2.2.2.1 h
  have h2 := Nat.mul_le_mul_left x.count this.2.2.2.2.2.1
  simp only [Lot.lanes, Lot.size, Yedoma.lanes]; omega
/-- The digits of a slot. -/
theorem allDigits_gives {K : Code} {D l} (hD : Dealt D u.net) (hk : D.code = K) (c : Covers D l.digits) (e : Early D l.digits)
    (o : Opened D u.net false 1) (hl : l.digits.long = false) (hx : l.lots.length ≤ 3 ∧ ∀ x ∈ l.lots, x.count ≤ 64) :
    (loose E V).Gives (1300 * l.digits.count + 1480000) u (allDigits K D l) fun y u' => let f (k : ℕ) := bit (fold 10 3 (V.line D l.digits k))
      y.1 = { l with digitTop := y.1.digitTop, lots := y.1.lots } ∧ 0 < y.2.2 ∧ y.2.2 ≤ u'.net.last ∧ y.1.digitTop.length = 4 ∧
      (∀ q ∈ y.1.digitTop, u'.net.Replied l.digits.count y.2.2 q) ∧
      (V.Agree u'.net → ∀ k < l.digits.count, ∀ i < 4, V.shownRow y.1.digitTop k i = f k (6 + i)) ∧
      List.Forall₂ (fun x x' => x' = { x with digits := x'.digits }) l.lots y.1.lots ∧
      List.Forall₂ (fun x v => x.Dealt V u'.net y.2.2 u'.net.last l.digits.count f v) y.1.lots y.2.1 := by
  have C := H.C (V := V)
  refine C.bind (H.words hD c fun w m x m' => ⟨1, by rw [e w m x m']; exact o⟩) (by omega) fun words u₁ a₁ h₁ => ?_
  simp only [hl, width, hk, Bool.false_eq_true, if_false, if_true] at h₁
  refine C.bind (((Proof.linesHold _ _ _ _ _ C u₁ _).2.2 _ _ h₁.1).1 [] (by simp) (by simp)) (by omega) ?_
  rintro ⟨digits, top⟩ u₂ a₂ ⟨h1, h2, h3⟩
  have tops := fun q m => shows_replied (h2.2 q m)
  refine H.latest_bind (fun q m => ⟨_, (tops q m).1⟩) fun r h4 h5 h6 => ?_
  have val : V.Agree u₂.net → ∀ k < l.digits.count, (∀ i < 6, V.row digits k i = bit (fold 10 3 (V.line D l.digits k)) i) ∧
      ∀ i < 4, V.shownRow top k i = bit (fold 10 3 (V.line D l.digits k)) (6 + i) := fun g k hk => by
    have := (h3 g k hk).2
    rw [h₁.2 (a₂.agrees g) k hk, show num ([] : List Wire).length ((loose E V).row [] k) = 0 from rfl] at this
    exact this
  refine C.bind (C.mapM (k := 44000) (fun i (y : Lot × List Wire) u => y.1 = { l.lots[i]! with digits := y.1.digits } ∧
      y.1.Dealt V u.net r u.net.last l.digits.count (fun k => bit (fold 10 3 (V.line D l.digits k))) y.2)
    (fun _ _ _ _ _ a h => ⟨h.1, h.2.grow a.grows a.grows.within.last⟩) fun i hi u₃ a₃ => ?_) (by omega) fun all u₃ a₃ h => C.pure ?_
  · have hc := (Lot.lanes_lt (hx.2 _ (List.getElem_mem hi))).2.2.1
    have := shape_bits l.lots[i].kind
    have mend : ∀ {x : Digits} {bits m r' v} {u : Built}, Grows V u₂ u → bits ≤ 6 → x.Drawn V u.net bits m r r' l.digits.count (V.row digits) v →
        x.Drawn V u.net bits m r r' l.digits.count (fun k => bit (fold 10 3 (V.line D l.digits k))) v := by
      rintro x bits m r' v u a hb ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
      have : V.Agree u.net → ∀ k b, b < 6 → V.picked x.picks l.digits.count (V.row digits) k b =
          V.picked x.picks l.digits.count (fun k => bit (fold 10 3 (V.line D l.digits k))) k b := fun g k b hb => by
        simp only [Values.picked]; split
        · exact (val (a.agree g) _ ‹_›).1 b hb
        · rfl
      exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, fun g k hk => ⟨fun b hb' => by rw [(g9 g k hk).1 b hb', this g k b (by omega)],
        fun b hb' => by rw [(g9 g k hk).2 b hb', this g k _ (by omega)]⟩⟩
    refine C.bind (digitsOf_gives H h1.1 (fun w m => a₃.has (h1.2 w m)) (by omega) hc (h4.trans a₃.grows.within.last)) (by omega) ?_
    rintro ⟨a, v⟩ u₄ a₄ g₄
    have w := a₃.grows.trans a₄.grows
    refine C.bind (digitsOf_gives H h1.1 (fun w' m => w.within.bits (h1.2 w' m)) (by omega) hc (h4.trans w.within.last)) (by omega) ?_
    rintro ⟨b, v'⟩ u₅ a₅ g₅
    exact C.pure ⟨by simp [hi], a, b, v, v', rfl, rfl, mend (w.trans a₅.grows) this.2.1 (g₄.grow a₅.grows a₅.grows.within.last),
      mend (w.trans a₅.grows) (this.2.2.2.1.trans (by omega)) g₅⟩
  · obtain ⟨q, m, x, e1, e2⟩ := h6 (by rintro rfl; simp [Reading.AllShown] at h2)
    refine ⟨rfl, e2 ▸ (tops q m).2 x e1, h4.trans a₃.grows.within.last, h2.1, fun q m => (h5 q m _ _ (tops q m).1).grow a₃.grows.within le_rfl,
      fun g k hk => (val (a₃.agrees g) k hk).2, List.forall₂_iff_get.2 ⟨by simp [h.1], fun i h1 h2 => ?_⟩,
      List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => ?_⟩⟩
    · simpa [h1] using (h.2 i (by simpa using h2)).1
    · simpa using (h.2 i (by simpa using h2)).2
/-- The nonces of a slot. -/
theorem nonces_gives {K : Code} {D l} (hD : Dealt D u.net) (hk : D.code = K) (c : Covers D l.nonces) (e : Early D l.nonces)
    (o : Opened D u.net false 1) (hl : l.nonces.long = true) {j} (hx : l.lots.length ≤ 3 ∧ ∀ x ∈ l.lots, x.count ≤ 64 ∧ x.count ≤ j) :
    (loose E V).Gives (1200 * l.nonces.count + 184320 * j + 1370000) u (nonces K D l) fun y u' =>
      y.1 = { l with top := y.1.top, lots := y.1.lots } ∧ 0 < y.2.2 ∧ y.2.2 ≤ u'.net.last ∧ y.1.top.length = 3 ∧
      (∀ q ∈ y.1.top, u'.net.Replied l.nonces.count y.2.2 q) ∧
      List.Forall₂ (fun x x' => x' = { x with places := x'.places } ∧
        if x.kind = .Low then x' = x else ∃ q ∈ x'.places, u'.net.Asked .Residue (x.count * x.size) y.2.2 q) l.lots y.1.lots ∧
      ∃ z : ℕ → ℕ → Bit, (V.Agree u'.net → ∀ k < l.nonces.count,
          NonceFits D.code.gap (V.line D l.nonces k) (num 3 (V.shownRow y.1.top k)) (z k)) ∧
        List.Forall₂ (fun x f => ∃ q ∈ x.places, Flags V u'.net (V.Agree u'.net) x (nonceNear V l.nonces.count z x q) f)
          (y.1.lots.filter (·.kind ≠ .Low)) y.2.1 := by
  have C := H.C (V := V)
  refine C.bind (H.words hD c fun w m x m' => ⟨1, by rw [e w m x m']; exact o⟩) (by omega) fun words u₁ a₁ h₁ => ?_
  simp only [hl, width, hk, Bool.false_eq_true, if_false, if_true] at h₁
  refine C.bind ((Proof.linesHold _ _ _ _ _ C u₁ _).2.1 _ _ h₁.1).1 (by omega) ?_
  rintro ⟨digits, top⟩ u₂ a₂ ⟨h1, h2, h3⟩
  have tops := fun q m => shows_replied (h2.2 q m)
  refine H.latest_bind (fun q m => ⟨_, (tops q m).1⟩) fun r h4 h5 h6 => ?_
  refine C.bind (C.mapM (k := 61440 * j + 42400) (fun i (y : Lot × Option Flagged) u => let x := l.lots[i]!
      y.1 = { x with places := y.1.places } ∧ if x.kind = .Low then y = (x, none) else ∃ q ∈ y.1.places, ∃ f ∈ y.2,
        u.net.Asked .Residue (x.count * x.size) r q ∧ Flags V u.net (V.Agree u.net) y.1 (nonceNear V l.nonces.count (V.row digits) y.1 q) f)
    (fun _ _ _ _ _ a h => ⟨h.1, ?_⟩) fun i hi u₃ a₃ => ?_) (by have := Nat.mul_le_mul_right (61440 * j + 42400) hx.1; omega)
      fun all u₃ a₃ h => C.pure ?_
  · have := h.2
    split
    · rwa [if_pos ‹_›] at this
    · rw [if_neg ‹_›] at this
      obtain ⟨q, m, f, m', g1, g2⟩ := this
      exact ⟨q, m, f, m', g1.grow a.grows.within, g2.grow a.grows.within a.agrees⟩
  · obtain ⟨h64, hj⟩ := hx.2 _ (List.getElem_mem hi)
    obtain ⟨-, hc, -, hs⟩ := Lot.lanes_lt h64
    simp only [getElem!_pos l.lots i hi]
    generalize l.lots[i] = x at hc hj hs
    split
    · exact C.pure ⟨rfl, rfl⟩
    refine loose_sound fun s _ _ => C.bind (loosen (gives_picks H.B hc (by have := s.last_lt; have := a₃.grows.within.last; omega))) (by omega)
      fun q u₄ a₄ h₄ => ?_
    have w := a₃.grows.trans a₄.grows
    have hq : u₄.net.Asked .Residue (x.count * x.size) r q := ⟨h₄.1.shown, hc⟩
    refine C.bind (pickEach_gives H.B C (fun v m => w.within.bits (h1.2 v m)) hq (h4.trans w.within.last))
      (by have : digits.length = 20 := h1.1; omega)
      fun picked u₅ a₅ h₅ => ?_
    have len : picked.length = 20 := h₅.1.trans h1.1
    refine C.bind (((Proof.linesHold _ _ _ _ _ C u₅ _).1 picked ⟨len, h₅.2.1⟩).more (k' := 61440 * j + 40960)
      (by clear * - hs hj; omega)) (by have : digits.length = 20 := h1.1; clear * - this; omega) ?_
    rintro ⟨flag, pay⟩ u₆ a₆ ⟨g1, g2, g3⟩
    obtain rfl : pay = picked.take 9 ++ picked.drop 19 := g2
    refine C.pure ⟨rfl, q, rfl, _, rfl, hq.grow (a₅.grows.trans a₆.grows).within, by simp [payloadSize, len, ‹¬ x.kind = _›], fun v m => ?_, fun g a ha i hi => ?_⟩
    · rw [mul_comm]
      rcases List.mem_cons.1 m with rfl | m
      · exact g1
      · exact a₆.has (h₅.2.1 v (by rcases List.mem_append.1 m with m | m; exacts [List.mem_of_mem_take m, List.mem_of_mem_drop m]))
    · have hk : (shape x.kind).lane x.count i a < x.count * x.size := by rw [mul_comm]; exact lane_lt_places _ ha hi
      have e := h₅.2.2 (a₆.agrees g) _ hk
      simp only [nonceNear, ← e, Prod.mk.injEq]
      refine ⟨g3 g _ hk, funext fun b => ?_⟩
      simp only [‹¬ x.kind = _›, false_or, row_append, List.length_take, len]
      split
      · simp [Values.row, List.getElem?_take, *]
      · split <;> simp [Values.row]
  · obtain ⟨q, m, x, e1, e2⟩ := h6 (by rintro rfl; simp [Reading.AllShown] at h2)
    refine ⟨rfl, e2 ▸ (tops q m).2 x e1, h4.trans a₃.grows.within.last, h2.1, fun q m => (h5 q m _ _ (tops q m).1).grow a₃.grows.within le_rfl,
      List.forall₂_iff_get.2 ⟨by simp [h.1], fun i h1 h2 => ?_⟩, V.row digits, fun g k hk' => ?_, ?_⟩
    · obtain ⟨g1, g2⟩ := h.2 i (by simpa using h2)
      simp only [getElem!_pos l.lots i h1] at g1 g2
      refine ⟨by simpa using g1, ?_⟩
      simp only [List.get_eq_getElem, List.getElem_map]
      split
      · rw [if_pos ‹_›] at g2; rw [g2]
      · rw [if_neg ‹_›] at g2; obtain ⟨q, m, -, -, g, -⟩ := g2; exact ⟨q, m, g⟩
    · have := h3 (a₃.agrees g) k hk'
      dsimp only at this
      rwa [h₁.2 (a₂.agrees (a₃.agrees g)) k hk', ← hk] at this
    · have : ∀ y ∈ all, if y.1.kind = .Low then y.2 = none else ∃ q ∈ y.1.places, ∃ f ∈ y.2,
          Flags V u₃.net (V.Agree u₃.net) y.1 (nonceNear V l.nonces.count (V.row digits) y.1 q) f := fun y m => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
        obtain ⟨g1, g2⟩ := h.2 i hi
        rw [show all[i].1.kind = l.lots[i]!.kind by rw [g1]]
        split
        · rw [if_pos ‹_›] at g2; rw [g2]
        · rw [if_neg ‹_›] at g2; obtain ⟨q, m, f, m', -, g⟩ := g2; exact ⟨q, m, f, m', g⟩
      clear h
      induction all with
      | nil => exact .nil
      | cons y all ih =>
        have h0 := this y (by simp)
        have ih := ih fun y m => this y (by simp [m])
        split at h0
        · simpa [*] using ih
        · obtain ⟨q, m, f, m', g⟩ := h0
          simp only [List.map_cons, List.filterMap_cons, show y.2 = some f from m', List.filter_cons_of_pos (p := fun x : Lot => decide (x.kind ≠ .Low))
            (show decide (y.1.kind ≠ .Low) = true by simpa)]
          exact .cons ⟨q, m, g⟩ ih

end Refine.Yedoma

import Refine.Yedoma.Proof.Layout.Draw
/-! # The rounding and the sorting of a lot return -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Builder Program Deal Classical
open _root_.seed_engine.program (Wire Public Picks Ring Family)
open _root_.ExactSeeds.Lines (Bit bit num agree fold)
open profile (Kind)
variable [X : Engine] {E : Sight} {V : Values} {u u' : Built} {n n' : Net} {p : Profile}

/-- The values agree with the net, and hold the fixed lists. -/
def Ok (V : Values) (u : Built) : Prop := V.Agree u.net ∧ ∀ x ∈ u.state.lists, ∀ i < x.2.length, V.list x.1 i = x.2[i]!
theorem Ok.back (h : Ok V u') (a : Grows V u u') : Ok V u := ⟨a.agree h.1, fun x m => h.2 x (a.lists.subset m)⟩
/-- The digits of w₁ on count attempts. -/
def Topped (V : Values) (n : Net) (ok : Prop) (p : Profile) (D : Dealing) (count : ℕ) (r : Rounding) : Prop := r.tops.length = 4 ∧
  (∀ y ∈ r.tops, List.Forall₂ (fun w run => n.Out run.2 w) y (topRuns p count r.lines.count)) ∧
  (ok → ∀ i < 4, ∀ s < p.slots, ∀ k < count * (p.top s).2,
    let z := mid D.code (V.line D r.lines (count * (p.top s).1 + k))
    V.row r.tops[i]! k s = z.w1 z.z i)
theorem Topped.grow {ok ok' : Prop} {D count r} (h : Topped V n ok p D count r) (a : n.Within n') (g : ok' → ok) : Topped V n' ok' p D count r :=
  ⟨h.1, fun y m => (h.2.1 y m).imp fun _ _ h => h.grow a, fun k => h.2.2 (g k)⟩
/-- The flag and payload of the low part. -/
def lowNear (V : Values) (p : Profile) (D : Dealing) (L : Lines) (count a i : ℕ) : Bit × (ℕ → Bit) :=
  let z := mid D.code (V.line D L (rounded p count a i))
  (z.flag, fun b => if b < 11 then z.pay z.z b else 0)
theorem tile_le {l : List (ℕ × ℕ)} {a n} (h : Tile l a n) : a ≤ n ∧ ∀ x ∈ l, x.1 + x.2 ≤ n := by
  induction l generalizing a with
  | nil => exact ⟨Eq.le h, nofun⟩
  | cons x l ih =>
    have := ih h.2
    exact ⟨by omega, fun y m => by rcases List.mem_cons.1 m with rfl | m; exacts [h.1 ▸ this.1, this.2 y m]⟩

variable (H : Below E)
include H
/-- The rounding between a new list of runs and the taking of its tops. -/
theorem topped_gives {k c words runs} {β : Type} {f : List (List Wire) → Wire → List Wire → Makes β} {q : β → Built → Prop} {j}
    {g : List Wire × Wire × List Wire → Makes β} (hg : ∀ a b c s, g (a, b, c) s = f s.tops b c { s with tops := [] })
    (hw : (loose E V).Words u k c 23 words) (ht : Tile runs 0 c ∧ runs.length ≤ 16)
    (hf : ∀ tops flag pay u', Grows V u u' → u'.net.Bits flag c → pay.length = 11 → (∀ w ∈ pay, u'.net.Bits w c) → tops.length = 4 →
      (∀ y ∈ tops, List.Forall₂ (fun w run => u'.net.Out run.2 w) y runs) → (V.Agree u'.net → ∀ l < c,
        let z := mid k ((loose E V).line k c 23 words l)
        V.bit flag l = z.flag ∧ (∀ i < 11, V.row pay l i = z.pay z.z i) ∧
          ∀ i < 4, ∀ s < runs.length, ∀ a < runs[s]!.2, runs[s]!.1 + a = l → V.row tops[i]! a s = z.w1 z.z i) →
      (loose E V).Gives j u' (f tops flag pay) q) :
    (loose E V).Gives (1400 * (c + 1024) + j) u ((modify ({ · with runs := runs }) : Makes Unit) >>= fun _ => Builder.gates.rounding k words >>= g) q := by
  rintro s ⟨⟨rfl, h1, h2, h3⟩, h4⟩ hr
  have e0 : u.state.tops = [] := by rw [h4] at h3; exact List.forall₂_nil_left_iff.1 h3
  let u₁ : Built := ⟨{ u.state with runs }, u.net, [], u.size⟩
  obtain ⟨⟨w1, flag, pay⟩, s₂, u₂, e, ⟨rfl, g1, g2, g3⟩, l, g4, g5, g6, g7⟩ := ((Proof.linesHold _ _ _ _ _ (Proof.builderClear E V H.B) u₁ c).2.1
    k words hw).2.1 ht u₁.state ⟨rfl, h1, ⟨h2.1, h2.2, h2.3, h2.4⟩, by simp [u₁, e0]⟩ (le_trans (Nat.le_add_right _ _) hr)
  have tops : u₂.tops = w1 := by simpa [reading, u₁] using l.2.1
  have runs' : u₂.state.runs = runs := l.2.2.1.2.2.1
  let u₃ : Built := ⟨{ u₂.state with tops := [] }, u₂.net, [], u₂.size⟩
  have a : Grows V u u₃ := ⟨l.2.2.1.1, l.2.2.1.2.1, l.2.2.1.2.2.2.1, l.2.2.1.2.2.2.2, l.agrees⟩
  rw [tops] at g3
  have len : u₂.state.tops.length = 4 := g3.length_eq.symm.trans g4.1
  have room' : room - u.size ≤ room - u₂.size + 1400 * (c + 1024) := l.1
  obtain ⟨b, s₄, u₄, e', g8, l', g9⟩ := hf u₂.state.tops flag pay u₃ a g5 g6.1 g6.2 len (fun y m => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
      have := (List.forall₂_iff_get.1 g3).2 i (by rw [g4.1]; omega) hi
      unfold Built.Cuts at this
      rw [runs'] at this
      exact this.imp fun _ _ ⟨⟨x, h1, _, h2⟩, h3, _⟩ => ⟨h3, x, h1, h2⟩)
    (fun g l hl => ⟨(g7 g l hl).2.1, (g7 g l hl).2.2.1, fun i hi s hs a ha e => by
      have hi' : i < w1.length := by rw [g4.1]; exact hi
      have := (List.forall₂_iff_get.1 g3).2 i hi' (by omega)
      unfold Built.Cuts at this
      rw [runs'] at this
      have hs' : s < (u₂.state.tops[i]'(by omega)).length := by have := this.length_eq; simp at this; omega
      have := ((List.forall₂_iff_get.1 this).2 s hs' hs).2.2 g a (by simpa [hs] using ha)
      refine Eq.trans ?_ ((g7 g l hl).1 i hi)
      rw [← e]
      simpa [Values.row, Reading.row, reading, hi', hs, hs', show i < u₂.state.tops.length by omega] using this⟩)
    u₃.state ⟨⟨rfl, g1, ⟨g2.1, ⟨g2.2.1, g2.2.2.1, g2.2.2.2.1, g2.2.2.2.2.1, Nat.zero_le _⟩, g2.3, g2.4⟩, .nil⟩, rfl⟩
    (by change j ≤ room - u₂.size; change _ ≤ room - u.size at hr; omega)
  have b' := a.trans l'.grows
  refine ⟨b, s₄, u₄, run_bind.2 ⟨(), u₁.state, rfl, run_bind.2 ⟨_, _, e, (hg ..).trans e'⟩⟩, g8, ⟨?_, rfl, ⟨b'.1, b'.2, b'.3, b'.4⟩, b'.5,
    fun _ _ h => b'.1.bits h, fun _ _ => shows_grow b'.1, fun _ => id⟩, g9⟩
  have : room - u₂.size ≤ room - u₄.size + j := l'.1
  change room - u.size ≤ room - u₄.size + _
  omega
theorem round_gives (hp : p.Valid) {D r} {x : Lot} (hx : x.count ≤ 64) (hk : x.kind = .Low) (hD : Dealt D u.net) (hc : D.code = p.codeOf)
    (c : Covers D r.lines) (hl : r.lines.long = true) (o : ∀ late, ∃ k, Opened D u.net late k) (hn : x.count * 1536 ≤ r.lines.count) :
    (loose E V).Gives (1400 * r.lines.count + 1443000) u (round p D x.count r) fun y u' => y.1 = { r with tops := y.1.tops } ∧
      Topped V u'.net (Ok V u') p D x.count y.1 ∧ Flags V u'.net (Ok V u') x (lowNear V p D r.lines x.count) y.2 := by
  have C := H.C (V := V)
  unfold Program.round
  refine C.bind (H.words hD c fun _ _ _ _ => o _) (by omega) fun words u₁ a₁ h₁ => need_bind c.2.2.1 ?_
  simp only [hl, width, hc, if_true] at h₁
  obtain ⟨t1, t2⟩ := topRuns_tile hp hn
  refine Reading.Gives.more (k := 1400 * (r.lines.count + 1024) + 832) (topped_gives H (j := 832) (f := fun tops flag payload => do
    let picks ← fixed (sortedLanes p x.count)
    let payload ← pickEach payload picks
    pure ({ r with tops }, ← on (Build.pick [flag] picks), payload)) (fun _ _ _ _ => rfl) h₁.1 ⟨t1, by omega⟩
      fun tops flag pay u₂ a₂ g1 g2 g3 g4 g5 g6 => ?_) (by clear * -; omega)
  have len := sortedLanes_length (p := p) (count := x.count)
  have lt := sortedLanes_lt (count := x.count) hp
  have small : x.count * 1536 < lanes := by simp only [lanes]; omega
  refine C.bind (loosen (gives_fixed H.B ⟨len ▸ small, fun a m => (lt a m).trans (by omega)⟩)) (by omega) fun q u₃ a₃ h₃ => ?_
  have hq : u₃.net.Asked .Residue (x.count * 1536) 0 q := ⟨len ▸ h₃.1.shown, small⟩
  refine C.bind (pickEach_gives H.B C (fun w m => a₃.has (g3 w m)) hq (by omega)) (by omega) fun pay' u₄ a₄ h₄ => ?_
  refine C.bind (pick_one H.B ((a₃.grows.trans a₄.grows).within.bits g1) (hq.grow a₄.grows.within) (by omega)) (by omega) fun flag' u₅ a₅ h₅ => ?_
  have w := (a₃.grows.trans a₄.grows).trans a₅.grows
  have size : x.size = 1536 := by simp [Lot.size, hk, shape]
  refine C.pure ⟨rfl, ⟨g4, fun y m => (g5 y m).imp fun _ _ h => h.grow w.within, fun g i hi s hs k hk' => ?_⟩,
    by simp [payloadSize, hk, h₄.1, g2], fun v m => ?_, fun g a ha i hi => ?_⟩
  · have hs' : s < (topRuns p x.count r.lines.count).length := by simp [topRuns]; omega
    have e : (topRuns p x.count r.lines.count)[s]! = (x.count * (p.top s).1, x.count * (p.top s).2) := by
      simp [topRuns, List.getElem?_append_left, hs]
    have := (tile_le t1).2 _ (e ▸ (by simp [hs'] : (topRuns p x.count r.lines.count)[s]! ∈ _))
    have hl : x.count * (p.top s).1 + k < r.lines.count := by simp at this; omega
    have := (g6 (w.agree g.1) _ hl).2.2 i hi s hs' k (by rwa [e]) (by rw [e])
    rwa [h₁.2 (a₂.agree (w.agree g.1)) _ hl, ← hc] at this
  · rw [size, mul_comm]
    rcases List.mem_cons.1 m with rfl | m
    · exact h₅.1
    · exact a₅.has (h₄.2.1 v m)
  · rw [size] at hi
    have hk' : (shape .Low).lane x.count i a < x.count * 1536 := by rw [mul_comm]; exact lane_lt_places .Low ha hi
    have e : V.list q ((shape .Low).lane x.count i a) = rounded p x.count a i := by
      rw [← sortedLanes_at ha hi]; exact (g.back (a₄.grows.trans a₅.grows)).2 _ h₃.2.1 _ (len ▸ hk')
    have lt : rounded p x.count a i < r.lines.count := (rounded_lt hp ha hi).trans_le hn
    have := g6 (w.agree g.1) _ lt
    rw [h₁.2 (a₂.agree (w.agree g.1)) _ lt, ← hc] at this
    simp only [hk, lowNear, true_or, if_true, Prod.mk.injEq, h₅.2 g.1 _ hk', h₄.2.2 (a₅.agrees g.1) _ hk', Values.picked, e, lt]
    refine ⟨this.1, funext fun b => ?_⟩
    split
    · exact this.2.1 b ‹_›
    · simp [Values.row, List.getElem?_eq_none (show pay.length ≤ b by omega)]
theorem thetas_gives {place v : List Wire} {has m r} (h1 : ∀ w ∈ place, u.net.Bits w m) (h2 : ∀ w ∈ v, u.net.Bits w m)
    (h3 : u.net.Asked .Bit m r has) (hr : r ≤ u.net.last) (hl : place.length ≤ v.length) (hm : m ≤ 1664) :
    (loose E V).Gives (place.length * 3600) u (thetas place v has) fun θ u' => θ.length = place.length ∧ (∀ q ∈ θ, u'.net.Replied m u'.net.last q) ∧
      (V.Agree u'.net → ∀ k < m, ∀ b < place.length, V.shownRow θ k b = V.row place k b * V.shownBit has k + V.row v k b) := by
  have C := H.C (V := V)
  have len : (place.zip v).length = place.length := by simp [hl]
  refine ((C.mapM (k := 3600) (fun b q u => u.net.Replied m u.net.last q ∧ (V.Agree u.net → ∀ k < m,
      V.shownBit q k = V.row place k b * V.shownBit has k + V.row v k b))
    (fun _ _ _ _ _ a h => ⟨h.1.grow a.grows.within a.grows.within.last, fun g => h.2 (a.agrees g)⟩) fun b hb u₁ a₁ => ?_).more (by rw [len])).imp
      fun θ u₁ _ h => ⟨h.1.trans len, fun q m => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; exact (h.2 i hi).1, fun g k hk b hb => by
        have : b < θ.length := by rw [h.1, len]; exact hb
        simpa [Values.shownRow, this] using (h.2 b this).2 g k hk⟩
  rw [len] at hb
  simp only [List.getElem_zip]
  have x1 := a₁.grows.within.bits (h1 _ (List.getElem_mem hb))
  refine C.bind (loosen (gives_and H.B x1.has (h3.grow a₁.grows.within).1)) (by omega) fun w u₂ a₂ g₂ => ?_
  have x2 : u₂.net.Bits w m := ⟨_, g₂.1.node, rfl, rfl, h3.2, max_le ((Net.ready_last (by simpa using ⟨m, x1⟩)).trans a₂.grows.within.last)
    (hr.trans (a₁.grows.trans a₂.grows).within.last)⟩
  refine C.bind (C.xor u₂ w _ m x2 ((a₁.grows.trans a₂.grows).within.bits (h2 _ (List.getElem_mem (by omega))))) (by omega) fun y u₃ a₃ g₃ => ?_
  refine ((open_one H.B g₃.1 (Nat.zero_le _)).more (by omega)).imp fun q u₄ a₄ g₄ => ⟨g₄.1, fun g k hk => ?_⟩
  rw [g₄.2 g k hk, show V.bit y k = _ from g₃.2 (a₄.agrees g) k hk]
  have := (a₃.agrees (a₄.agrees g) : V.Agree u₂.net).bit g₂.1.node rfl hk
  simp [Values.row, hb, show b < v.length by omega, loose, reading, this, Rule.at]
omit H in
/-- A lot after its sorting, with the eleven bits of its payload and ν'. f gives the digits of c lines. -/
def Lot.Sorted (x : Lot) (V : Values) (n : Net) (ok : Prop) (tops c : ℕ) (f : ℕ → ℕ → Bit) (near : ℕ → ℕ → Bit × (ℕ → Bit))
    (y : List Wire × Wire) : Prop :=
  (∃ w ∈ x.lambda, n.Out x.lanes w) ∧ x.digits.length = 2 ∧ (∀ i < 2, let z := x.digits[i]!
    z.Stand n (if i = 0 then (shape x.kind).inner else (shape x.kind).outer) x.lanes tops ∧
    z.theta.length = z.bits ∧ ∀ u ∈ z.theta, n.Replied x.lanes n.last u) ∧ y.1.length = 11 ∧ (∀ w ∈ y.2 :: y.1, n.Bits w x.lanes) ∧
  (ok → ∀ a < x.count, ∀ j < (shape x.kind).slots,
    let (lane, T) := (j * x.count + a, layoutOf x.kind)
    ∃ (φ place got : ℕ → Bit) (pay : ℕ → ℕ → Bit), (∀ i < x.size, (φ i, pay i) = near a i) ∧
      (T.ok φ = 1 → place = T.place φ j ∧ got = T.got φ pay j) ∧ (∀ w ∈ x.lambda, V.bit w lane = T.mark φ pay j) ∧
      (∀ i < 2, let z := x.digits[i]!
        let v := V.picked z.picks c f lane
        (∀ b < z.bits, V.shownRow z.theta lane b = place (i * (shape x.kind).inner + b) * V.shownBit z.has lane + v b) ∧
          ∀ b < 6 - z.bits, V.shownRow z.rest lane b = v (z.bits + b)) ∧
      V.bit y.2 lane = T.live φ pay j ∧ (∀ i < 11, i ≠ 9 → V.row y.1 lane i = got i) ∧ V.row y.1 lane 9 = if x.kind = .Low then got 9 else 1)
omit H in
theorem Lot.Sorted.grow {x : Lot} {ok ok' : Prop} {tops c f near y} (h : x.Sorted V n ok tops c f near y) (a : n.Within n') (g : ok' → ok) :
    x.Sorted V n' ok' tops c f near y := by
  obtain ⟨⟨w, h0, h1⟩, h2, h3, h4, h5, h6⟩ := h
  refine ⟨⟨w, h0, h1.grow a⟩, h2, fun i hi => ?_, h4, fun w m => a.bits (h5 w m), fun k => h6 (g k)⟩
  obtain ⟨⟨e1, e2, e3, e4, e5⟩, e6, e7⟩ := h3 i hi
  exact ⟨⟨e1, e2.grow a, e3.grow a, e4, fun q m => ⟨(e5 q m).1.grow a le_rfl, (e5 q m).2.grow a a.last⟩⟩, e6, fun q m => (e7 q m).grow a a.last⟩
theorem sorted_gives {x : Lot} {near φ v tops c f} (h0 : 0 < x.count) (hx : x.count ≤ 64) (hf : Flags V u.net (Ok V u) x φ near)
    (hd : x.Dealt V u.net tops (tops + 1) c f v) : (loose E V).Gives (1000 * (x.size * x.count) + 2137000) u (sorted x near v) fun y u' =>
      y.1 = { x with digits := y.1.digits, lambda := y.1.lambda } ∧ y.1.Sorted V u'.net (Ok V u') tops c f φ y.2 := by
  have C := H.C (V := V)
  obtain ⟨a, b, l, m, e, rfl, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, b1, b2, b3, b4, b5, b6, b7, -, b9⟩ := hd
  have sb := shape_bits x.kind
  refine need_bind hf.1 (C.bind (((Proof.sortHolds _ _ _ _ _ C).1 u x.kind x.count near.1 near.2 h0 hx hf.1 hf.2.1).more
    (k' := 1000 * (x.size * x.count) + 2 ^ 21) le_rfl) (by omega) fun r u₁ w₁ h₁ => ?_)
  obtain ⟨r1, r2, r3, r4⟩ := h₁
  have r2 : r.payload.length = if x.kind = .Low then 11 else 10 := r2.trans hf.1
  have bits : ∀ w ∈ r.live :: r.lambda :: r.place ++ r.payload, u₁.net.Bits w x.lanes := r3
  refine entry_bind (a := a) (by simp [e]) (entry_bind (a := b) (by simp [e]) (need_bind
    ⟨by omega, by simp; omega, by split at r2 <;> omega, by split at r2 <;> omega, by simp [e]⟩ ?_))
  have g₁ := w₁.grows
  refine C.bind (thetas_gives H (fun w m => bits w (by simp [List.mem_of_mem_take m])) (fun w k => g₁.within.bits (by
    rcases List.mem_append.1 k with k | k; exacts [a7 w k, b7 w k])) (a3.grow g₁.within) (a8.trans g₁.within.last) (by simp; omega)
    (Lot.lanes_lt hx).2.2.1) (by simp; omega) fun θ u₂ w₂ h₂ => ?_
  have g₂ := g₁.trans w₂.grows
  have dr : (l ++ m).drop a.bits = m := by rw [a1, ← a6, List.drop_left]
  rw [dr]
  refine C.bind (thetas_gives H (fun w m => w₂.has (bits w (by simp [List.mem_of_mem_drop m]))) (fun w k => g₂.within.bits (b7 w k))
    (b3.grow g₂.within) (a8.trans g₂.within.last) (by simp; omega) (Lot.lanes_lt hx).2.2.1) (by simp; omega) fun θ' u₃ w₃ h₃ => ?_
  refine gives_join (C.bind (k₁ := 128) (p := fun (y : List Wire) u => if x.kind = .Low then y = [] else ∃ w, y = [w] ∧
    (loose E V).Is u w x.lanes 1) ?_ (by simp; omega) fun borrow u₄ w₄ h₄ => ?_)
  · split
    · exact C.pure rfl
    · refine C.map (C.bind (C.zeros u₃ _ (Lot.lanes_lt hx).1) (by omega) fun z u₄ _ h => (C.not u₄ z _ h.1).imp fun w u₅ a g => ?_)
      exact ⟨w, rfl, g.1, fun k i hi => by rw [g.2 k i hi]; simp [h.2 (a.agrees k) i hi]⟩
  have g₄ := (w₂.grows.trans w₃.grows).trans w₄.grows
  refine C.bind (out_one H.B (g₄.within.bits (bits r.lambda (by simp)))) (by simp; omega) fun _ u₅ w₅ h₅ => C.pure ⟨rfl, ?_⟩
  have g₅ := g₄.trans w₅.grows
  have g := g₁.trans g₅
  have lb : borrow.length + r.payload.length = 11 := by split at h₄ <;> simp_all; obtain ⟨_, rfl, -⟩ := h₄; rfl
  refine ⟨⟨_, rfl, h₅⟩, rfl, fun i hi => ?_, by simp; omega, fun w k => ?_, fun ok i hi j hj => ?_⟩
  · interval_cases i
    · exact ⟨⟨a1, a2.grow g.within, a3.grow g.within, a4, fun q k => ⟨(a5 q k).1.grow g.within le_rfl, (a5 q k).2.grow g.within g.within.last⟩⟩,
        by simp [h₂.1]; omega, fun q k => (h₂.2.1 q k).grow ((w₃.grows.trans w₄.grows).trans w₅.grows).within ((w₃.grows.trans w₄.grows).trans w₅.grows).within.last⟩
    · exact ⟨⟨b1, b2.grow g.within, b3.grow g.within, b4, fun q k => ⟨(b5 q k).1.grow g.within le_rfl, (b5 q k).2.grow g.within g.within.last⟩⟩,
        by simp [h₃.1]; omega, fun q k => (h₃.2.1 q k).grow (w₄.grows.trans w₅.grows).within (w₄.grows.trans w₅.grows).within.last⟩
  · simp only [List.mem_cons, List.mem_append] at k
    rcases k with rfl | (k | k) | k
    · exact g₅.within.bits (bits _ (by simp))
    · exact g₅.within.bits (bits _ (by simp [List.mem_of_mem_take k]))
    · split at h₄
      · simp [h₄] at k
      · obtain ⟨v, rfl, h⟩ := h₄; cases List.mem_singleton.1 k; exact w₅.has h.1
    · exact g₅.within.bits (bits _ (by simp [List.mem_of_mem_drop k]))
  · have hl : j * x.count + i < x.lanes := by
      have := Nat.mul_le_mul_right x.count (Nat.succ_le_of_lt hj); rw [Nat.succ_mul] at this; exact lt_of_lt_of_le (by exact Nat.add_lt_add_left hi _) this
    obtain ⟨s1, s2, s3⟩ := r4 (g₅.agree ok.1) i hi j hj
    refine ⟨_, V.row r.place (j * x.count + i), (loose E V).payload x.kind r.payload (j * x.count + i), _,
      fun k hk => hf.2.2 (ok.back g) i hi k hk, s3, fun w e => by cases e; exact s2, fun k hk => ?_, s1, fun k hk hk' => ?_, ?_⟩
    · interval_cases k
      · refine ⟨fun k hk => ?_, a1 ▸ (a9 (g.agree ok.1) _ hl).2⟩
        have hk : k < a.bits := hk
        have := h₂.2.2 (((w₃.grows.trans w₄.grows).trans w₅.grows).agree ok.1) _ hl k (by simp; omega)
        rw [row_append, if_pos (by omega), (a9 (g.agree ok.1) _ hl).1 k (by omega)] at this
        simpa [Values.row, List.getElem?_take, hk] using this
      · refine ⟨fun k hk => ?_, b1 ▸ (b9 (g.agree ok.1) _ hl).2⟩
        have hk : k < b.bits := hk
        have := h₃.2.2 ((w₄.grows.trans w₅.grows).agree ok.1) _ hl k (by simp; omega)
        rw [(b9 (g.agree ok.1) _ hl).1 k (by omega)] at this
        simpa [Values.row, a1] using this
    · simp only [row_append, List.length_take, List.length_append, Reading.payload, Reading.digit, Values.row, loose, reading,
        List.getElem?_take, List.getElem?_drop]
      split at h₄
      · subst h₄; simp [*]
      · obtain ⟨v, rfl, -⟩ := h₄
        rw [if_neg ‹_›] at r2
        by_cases c : k < 9
        · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt c, if_pos (.inr c)]
        · obtain rfl : k = 10 := by omega
          rw [List.getElem?_append_right (by simp [r2]), if_neg (by simp [*])]
          simp [r2]
    · split at h₄
      · subst h₄; simp [*, Reading.payload, Reading.digit, Values.row, loose, reading]
      · obtain ⟨v, rfl, h⟩ := h₄
        simp [*] at r2
        simpa [*, Values.row, List.getElem?_append_right, loose, reading] using h.2 (w₅.agrees ok.1) _ hl

end Refine.Yedoma

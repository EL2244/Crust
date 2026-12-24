import Refine.SeedEngine.Proof.Program.Closed.Passes
/-! # The link is not refused -/
noncomputable section
namespace Refine.NunatakCores.Proof.Pass
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Build
open seed_engine.program hiding Ring Unit
variable {c c' : Program} {n m : ℕ}

/-- The count of the numbers of dealer j. -/
def load (P : Plan) (j : ℕ) : ℕ := ((P.numbers.val.filter (·.owner.val = j)).map (·.count.val)).sum
theorem load_eq (P : Plan) (j : ℕ) : ((ownOf P j).map fun l => (P.numbers.val[l]!).count.val).sum = load P j := by
  have := map_range P.numbers.val id
  rw [List.map_id] at this
  conv_rhs => rw [load, ← this, List.filter_map, List.map_map]
  rfl
/-- The program is not refused, and its lines have their shape. -/
def Clear (c : Program) : Prop := c.refused = false ∧ ∀ L ∈ c.plan.lines.val, Shaped { c with slot := L.slot.getD 0#usize } L.form
theorem Clear.more (h : Sound c n) (g : Clear c) (e : Grown c c') (ok : c'.refused = false)
    (hl : ∀ L ∈ c'.plan.lines.val, L ∈ c.plan.lines.val ∨ Shaped { c' with slot := L.slot.getD 0#usize } L.form) : Clear c' :=
  ⟨ok, fun L hL => (hl L hL).elim (fun a => Shaped.mono h e.ext (h.lines L a).2.2.2.1
    (fun w hw => (h.lines L a).2.2.2.2.1 w (mem_reads hw)) (g.2 L a)) id⟩
theorem Clear.same (h : Sound c n) (g : Clear c) (e : Grown c c') (ok : c'.refused = false) (hl : c'.plan.lines = c.plan.lines) : Clear c' :=
  g.more h e ok fun _ a => .inl (hl ▸ a)
theorem loop_clear {α β : Type} (f : α → Makes β) (k top : ℕ) (c0 : Program) (n0 : ℕ) (l : List α)
    (turn : ∀ x ∈ l, ∀ d m, n0 ≤ m → m + k ≤ top → Inv d m → Grown c0 d → Clear d → Atom d (f x d).2 (m + k) ∧ Clear (f x d).2) :
    ∀ c n, n0 ≤ n → n + k * l.length ≤ top → Inv c n → Grown c0 c → Clear c →
      Atom c (l.mapM f c).2 (n + k * l.length) ∧ Clear (l.mapM f c).2 := by
  induction l with
  | nil => exact fun c n _ _ h _ g => ⟨.refl h, g⟩
  | cons x l ih =>
    intro c n h0 h1 h e g
    rw [List.length_cons, Nat.mul_succ] at h1
    obtain ⟨a, g1⟩ := turn x (by simp) c n h0 (by omega) h e g
    obtain ⟨b, g2⟩ := ih (fun y hy => turn y (by simp [hy])) _ (n + k) (by omega) (by omega) a.inv (e.trans a.grown) g1
    rw [mapM_cons_run, List.length_cons, Nat.mul_succ, show n + (k * l.length + k) = n + k + k * l.length by omega]
    exact ⟨a.trans b, g2⟩
theorem firsts {α β : Type} (f : α → Makes β) (a : α → ℕ) (b : β → ℕ) (h : ∀ x c, b (f x c).1 = a x) (l : List α) (c : Program) :
    (l.mapM f c).1.map b = l.map a := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih => rw [mapM_cons_run]; simp [h, ih]
theorem shaped_line {r k f w u s i} {t : Usize} {f' : Form} (a : Shaped { c with slot := t } f') :
    Shaped { addLine r k f w u s i c with slot := t } f' := a
theorem shaped_given {f : Form} {y : Node} (l : List Wire) (e : formWires f = l.map (·.val)) (h : ∀ w ∈ l, node c.plan w.val = y)
    (s : y.slot = 0#usize ∧ y.sealed = false) : Shaped { c with slot := 0#usize } f := by
  intro w hw
  rw [e] at hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hx)
  have := h a (by simp)
  simp [head, e, Here, wire, word_of_val, h x hx, this, s]

variable (h : Inv c m) (g : Clear c)
include h g
theorem listed_clear {k j : ℕ} (hm : m + k < 2 ^ 32 - 2 ^ 20) (hj : j < 32) (hp : c.plan.parties.preparers.val.testBit j) {ring : Ring}
    {count round : Usize} (hr : PlainRing ring) (h1 : room ring count.val + count.val + 4 ≤ k) (h2 : round.val ≤ m + k) (h3 : 0 < count.val)
    (h4 : 0 < round.val) : Atom c (listed' (word j) ring count round c).2 (m + k) ∧ Clear (listed' (word j) ring count round c).2 := by
  have v : (word j).val = j := word_val (by omega)
  obtain ⟨a, l, -, -, -, ok⟩ := listed_atom h hm (word j) hr (count := count) (round := round) (by omega) h2
  exact ⟨a, g.same h.1 a.grown (ok.2 ⟨g.1, (by rwa [v]), (by rwa [v]), h3, h4⟩) l⟩
theorem need_clear {p : Prop} (hp : p) : Atom c (need c p) m ∧ Clear (need c p) :=
  let ⟨a, _, ok⟩ := need_atom h p; ⟨a, ok.2 ⟨g.1, hp⟩, g.2⟩
theorem input_clear {k j : ℕ} (hm : m + k < 2 ^ 32 - 2 ^ 20) (hj : j < 32) (hp : c.plan.parties.preparers.val.testBit j)
    {count round : Usize} (h1 : (count.val + 63) / 64 + count.val + 4 ≤ k) (h2 : round.val ≤ m + k) (h3 : 0 < count.val)
    (h4 : 0 < round.val) : Atom c (input (word j) .Bit count round c).2 (m + k) ∧ Clear (input (word j) .Bit count round c).2 := by
  obtain ⟨a, g1⟩ := need_clear h g (p := Ring.Bit = .Bit ∨ Ring.Bit = .Residue) (.inl rfl)
  obtain ⟨b, g2⟩ := listed_clear a.inv g1 hm hj hp (ring := .Bit) (.inl rfl) h1 h2 h3 h4
  exact ⟨a.trans b, g2⟩
theorem nu_clear {j : ℕ} (hm : m + 240 < 2 ^ 32 - 2 ^ 20) (hj : j < 32) (hp : c.plan.parties.preparers.val.testBit j) :
    Atom c (nuOf j c).2 (m + 240) ∧ Clear (nuOf j c).2 := by
  have v : (word j).val = j := word_val (by omega)
  obtain ⟨a, l, -, -, -, -, -, ok⟩ := drawn_atom h (m := m + 20) (by omega) .Source (.Known (word j) 0#u32) (ring := .Residue)
    (count := 9#usize) (.inr (.inl rfl)) (by simp [room])
  have g1 := g.same h.1 a.grown (ok.2 ⟨g.1, (Atoms.admits_known _).2 ⟨(by rwa [v]), (by rwa [v])⟩, by simp⟩) l
  obtain ⟨b, g2⟩ := input_clear a.inv g1 (k := 220) (by omega) hj hp (count := 207#usize) (round := 1#usize) (by simp) (by simp) (by simp) (by simp)
  simp only [nuOf, run_bind, run_pure, source_plain (show PlainRing .Residue by simp [PlainRing])]
  exact ⟨a.trans b, g2⟩
theorem sums_clear {after : ℕ} {x : ℕ × Wire × Wire} (hm : m + 410 < 2 ^ 32 - 2 ^ 20) (ha : after + 2 ≤ m) (hj : x.1 < 32)
    (hp : c.plan.parties.preparers.val.testBit x.1) : Atom c (sumsOf after x c).2 (m + 410) ∧ Clear (sumsOf after x c).2 := by
  have e : (word (after + 2)).val = after + 2 := word_val (by omega)
  have v : (word x.1).val = x.1 := word_val (by omega)
  obtain ⟨a, l, -, -, -, ok⟩ := told_atom h (m := m + 11) (by omega) (kind := .Note (word x.1)) (ring := .Residue) (count := 9#usize)
    (round := word (after + 2)) (U := one (word x.1)) (.inl ⟨_, (by rwa [v]), rfl, rfl, rfl⟩) (by simp) (by omega)
  have g1 := g.same h.1 a.grown (ok.2 ⟨g.1, by simp, by omega, Atoms.one_ne _, (Atoms.within_one (by rwa [v]) _).2 (by rwa [v])⟩) l
  obtain ⟨b, g2⟩ := input_clear a.inv g1 (k := 399) (by omega) hj hp (count := 387#usize) (round := word (after + 2)) (by simp) (by omega)
    (by simp) (by omega)
  exact ⟨a.trans b, g2⟩
theorem coin_clear {after k : ℕ} (hm : k < 2 ^ 32 - 2 ^ 20) (hs : c.slot.val = 0) (h1 : m + 16 ≤ k) (h2 : after + 1 ≤ k) :
    Atom c (coin after c).2 k ∧ Clear (coin after c).2 := by
  have A := (coin_atom h hm hs h1 h2).1
  refine ⟨A, ?_⟩
  have pl : PlainRing .K := by simp [PlainRing]
  obtain ⟨a, l, -, -, -, ⟨op, made⟩, -, ok⟩ := drawn_atom (m := m + 6) h (by omega) .Source .All (count := 1#usize) pl (by simp [room])
  have ok1 := ok.2 ⟨g.1, trivial, by simp⟩
  have nd := made.node
  have lt := made.has.1
  obtain ⟨-, -, -, p1, -, p2, -⟩ := (h.2 g.1).1.parties
  have sl : (drawn .Source .All .K 1#usize false c).2.slot = c.slot := a.grown.same.2.2.2.2.2.2
  have ft := a.grown.ext.fixed
  have e : coin after c = ((opened ⟨vec [], some (drawn .Source .All .K 1#usize false c).1, none⟩ c.plan.parties.narrow (word after) 8
    (drawn .Source .All .K 1#usize false c).2).1.1, (opened ⟨vec [], some (drawn .Source .All .K 1#usize false c).1, none⟩
      c.plan.parties.narrow (word after) 8 (drawn .Source .All .K 1#usize false c).2).2) := by unfold coin; rw [source_plain pl]
  rw [e] at A ⊢
  have lr := a.inv.1.lines_room
  generalize drawn .Source .All .K 1#usize false c = x at *
  generalize ef : (⟨vec [], some x.1, none⟩ : Form) = f at *
  have fw : formWires f = [x.1.val] := by simp [formWires, ← ef]
  have fp : f.products.val = [] := by rw [← ef]; exact vec_nil
  have hd : head x.2 f = ⟨.K, 1#usize, 0#usize, knows c .All, false, slotOf c .K, false, op⟩ := by rw [head, fw]; exact nd
  have fs : f.star = none := by rw [← ef]
  have rd : readyOf x.2 f = 0 := by simp [readyOf, reads, starWires, fs, fw, most, nd]
  refine g.more h.1 A.grown ?_ fun L hL => ?_
  · refine (told_refused ..).2 ⟨(need_refused ..).2 ⟨ok1, fun w hw => ?_, ?_, .inr (by rw [hd, slotOf_k]; exact hs), by rw [hd]; simp [Build.Inner],
      by simp [fs]⟩, ?_, ?_, ?_, ?_⟩
    · rw [fw, List.mem_singleton] at hw
      subst hw
      simp only [hd, nd, Here, wire, word_of_val, slotOf_k, sl, true_and, or_self]
    · simp only [Panel, fp, fs, ne_eq, not_true, Option.isSome_none, Bool.false_eq_true, or_self, if_false, ft.1]; omega
    · simp only [sends, bare, rd]; rw [word_val (by rw [word_val (by omega)]; omega)]; omega
    · simp [sends, bare, hd]
    · intro z
      have z : c.plan.parties.narrow.val = 0 := z
      simp [card, z, SeedEngine.members] at p2
    · show Within _ x.2.plan.parties.preparers
      rw [ft.2]; exact p1
  · have : L ∈ (snoc x.2.plan.lines (lineOf (sends x.2 .Open f c.plan.parties.narrow (word after)).ring _ f none _ _ 8)).val := hL
    rw [snoc_val _ (by omega), List.mem_append, List.mem_singleton, l] at this
    refine this.imp id ?_
    rintro rfl
    show Shaped { x.2 with slot := (head x.2 f).slot } f
    refine Shaped.atHead (fun w hw => ?_) a.inv.1 (by simpa [fw] using lt)
    rw [fw, List.mem_singleton] at hw
    subst hw
    simp only [hd, nd, Here, wire, word_of_val, slotOf_k, sl, true_and, or_self]
theorem dealer_clear {after j : ℕ} {s : Sums} (hs : c.slot.val = 0) (hm : m + 20000 < 2 ^ 32 - 2 ^ 20) (ha : after + 4 ≤ m) (h64 : 64 ≤ m) (hj : j < 32)
    (hp : c.plan.parties.preparers.val.testBit j) (hn : (c.plan.numbers.val.map fun x => 16 * x.bits.val.length + 1).sum ≤ 2 ^ 31)
    (hl : load c.plan j ≤ 2 ^ 20) : Atom c (dealer after j s c).2 (m + 20000) ∧ Clear (dealer after j s c).2 := by
  have hd : depthOf c.plan j ≤ 61 := depth_le (by
    have := words_le (P := c.plan) (j := j) (A := 2 ^ 26) (B := 2 ^ 27)
      (fun l hl => by have := (h.1.numbers _ (own_mem hl).2.1).2.1; omega) (by omega)
    omega)
  have d0 : 0 < depthOf c.plan j := Nat.clog_pos (by norm_num) (by unfold wordsOf; omega)
  have hd2 : depthOf c.plan j * (depthOf c.plan j + 1) ≤ 61 * 62 := Nat.mul_le_mul hd (by omega)
  have d2 : 0 < depthOf c.plan j * (depthOf c.plan j + 1) := by positivity
  have ed : (word (depthOf c.plan j)).val = depthOf c.plan j := word_val (by omega)
  have ed2 : (word (depthOf c.plan j * (depthOf c.plan j + 1))).val = depthOf c.plan j * (depthOf c.plan j + 1) := word_val (by omega)
  have er : (word (after + 4)).val = after + 4 := word_val (by omega)
  have hsl : 1 ≤ c.plan.terms.slots.val ∧ c.plan.terms.slots.val ≤ 32 := by
    obtain ⟨-, t2, t3, -, t5, t6, -⟩ := h.1.terms
    omega
  rw [dealer_eq]
  dsimp only
  obtain ⟨a1, g1⟩ := need_clear h g (p := ((ownOf c.plan j).map fun l => (c.plan.numbers.val[l]!).count.val).sum ≤ 2 ^ 20) (load_eq .. ▸ hl)
  have hp1 : (need c (((ownOf c.plan j).map fun l => (c.plan.numbers.val[l]!).count.val).sum ≤ 2 ^ 20)).plan.parties.preparers.val.testBit j := hp
  generalize need c _ = c1 at *
  obtain ⟨a2, g2⟩ := listed_clear a1.inv g1 (k := 19000) (by omega) hj hp1 (ring := .K)
    (count := word (depthOf c.plan j * (depthOf c.plan j + 1))) (round := word (after + 4)) (.inr (.inr (.inl rfl)))
    (by simp only [room, ed2]; omega) (by omega) (by omega) (by omega)
  obtain ⟨-, -, -, -, ⟨am, au, pl, -⟩, -⟩ := listed_atom a1.inv (m := m + 19000) (by omega) (word j) (ring := .K)
    (count := word (depthOf c.plan j * (depthOf c.plan j + 1))) (round := word (after + 4)) (.inr (.inr (.inl rfl)))
    (by simp only [room, ed2]; omega) (by omega)
  generalize listed' _ _ _ _ c1 = x2 at *
  obtain ⟨a3, l3, -, -, m3, o3⟩ := given_atom a2.inv (m := m + 19001) (by omega) (count := word (depthOf c.plan j)) (ready := word (after + 4))
    (by omega) (by omega) (by omega)
  generalize given _ _ _ _ x2.2 = x3 at *
  obtain ⟨a4, l4, -, -, m4, o4⟩ := given_atom a3.inv (m := m + 19002) (by omega) (count := word (depthOf c.plan j)) (ready := word (after + 4))
    (by omega) (by omega) (by omega)
  generalize given _ _ _ _ x3.2 = x4 at *
  obtain ⟨a5, l5, -, -, m5, o5⟩ := given_atom a4.inv (m := m + 19003) (by omega) (count := word (depthOf c.plan j)) (ready := word (after + 4))
    (by omega) (by omega) (by omega)
  generalize given _ _ _ _ x4.2 = x5 at *
  obtain ⟨a6, l6, -, -, m6, o6⟩ := given_atom a5.inv (m := m + 19004) (by omega) (count := c.plan.terms.slots) (ready := word (after + 4))
    (by omega) (by omega) (by omega)
  generalize given _ _ _ _ x5.2 = x6 at *
  have e46 := a5.grown.trans a6.grown
  have e36 := a4.grown.trans e46
  have ok6 := o6.2 ⟨o5.2 ⟨o4.2 ⟨o3.2 ⟨g2.1, by omega⟩, by omega⟩, by omega⟩, by omega⟩
  have g6 := g2.same a2.inv.1 (a3.grown.trans e36) ok6 (l6.trans (l5.trans (l4.trans l3)))
  have ev : (vec [(x3.1, x4.1)]).val = [(x3.1, x4.1)] := vec_val (by simp)
  have lr := a6.inv.1.lines_room
  have z : ∀ {d}, Grown c d → d.slot = 0#usize := fun e => by
    rw [e.same.2.2.2.2.2.2]; exact UScalar.eq_of_val_eq hs
  have e02 := a1.grown.trans a2.grown
  have n3 := (e36.node m3.has.1).trans m3.node
  have n4 := (e46.node m4.has.1).trans m4.node
  have n6 := m6.node
  rw [z e02] at n3
  rw [z (e02.trans a3.grown)] at n4
  rw [z (e02.trans (a3.grown.trans (a4.grown.trans a5.grown)))] at n6
  refine ⟨?_, ok6, fun L hL => ?_⟩
  · have e26 := a3.grown.trans e36
    have e06 := a1.grown.trans (a2.grown.trans e26)
    have i3 := e36.isGiven m3.isGiven
    have i4 := e46.isGiven m4.isGiven
    have i5 := a6.grown.isGiven m5.isGiven
    have i6 := m6.isGiven
    obtain ⟨q1, q2⟩ := pl.step
    obtain ⟨q3, q4⟩ := e26.step q1
    have fw : formWires ⟨vec [(x3.1, x4.1)], none, none⟩ = [x3.1.val, x4.1.val] := by simp [formWires, ev]
    have fw2 : formWires ⟨vec [], some x6.1, none⟩ = [x6.1.val] := by simp [formWires]
    have t6 : x6.2.plan.terms = c.plan.terms := e06.ext.fixed.1
    obtain ⟨a7, -, -, n7, -, -⟩ := line_atom a6.inv (m := m + 19200) (by omega) (ring := .K) (count := word (depthOf c.plan j))
      (f := ⟨vec [(x3.1, x4.1)], none, none⟩) (some x5.1) (slot := some 0#usize) 4 (by simp only [ev, ed, List.length_singleton]; omega)
      ⟨.inr (.inr (.inl rfl)), rfl, by simp [fw], by simpa [fw] using ⟨i3.1.1, i4.1.1⟩, by simp [t6]; omega⟩ fun _ => by
        refine ⟨?_, fun _ => rfl, ⟨nofun, by simp [ev, cap], ?_⟩, ?_, by simp⟩
        · simp only [reads, starWires, Option.toList_none, List.flatMap_nil, List.append_nil, fw, Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false]
          rintro w (rfl | rfl | rfl)
          exacts [e36.ext.has _ m3.has, e46.ext.has _ m4.has, a6.grown.ext.has _ m5.has]
        · simp only [fw, List.mem_cons, List.not_mem_nil, or_false]
          rintro w (rfl | rfl)
          exacts [i3.1, i4.1]
        · rintro _ ⟨⟩
          refine ⟨i5.1, ?_⟩
          have := round_le (c := addLine .K (word (depthOf c.plan j)) ⟨vec [(x3.1, x4.1)], none, none⟩ (some x5.1) none (some 0#usize) 4 x6.2) q3
            (fun v => by show (step x6.2.plan _).kind ≠ _; rw [q4, q2]; simp [bare])
          refine le_trans (le_of_eq ?_) this
          show (node x6.2.plan _).ready.val = (step x6.2.plan _).round.val
          rw [a6.grown.node m5.has.1, m5.node, q4, q2]; rfl
    generalize addLine _ _ _ _ _ _ _ x6.2 = c7 at *
    obtain ⟨a8, -⟩ := line_atom a7.inv (m := m + 20000) (by omega) (ring := .K) (count := 1#usize)
      (f := ⟨vec [], some x6.1, none⟩) none (slot := none) 5 (by simp)
      ⟨.inr (.inr (.inl rfl)), rfl, by simp [fw2], by simpa [fw2, n7] using i6.1.1, by simp⟩ fun _ => by
        refine ⟨?_, rfl, rfl, by simp, rfl, rfl, rfl, x6.1, rfl, ?_⟩
        · simp only [reads, starWires, List.flatMap_nil, fw2, Option.toList_none, List.map_nil, List.append_nil, List.mem_singleton]
          rintro w rfl
          exact a7.grown.ext.has _ m6.has
        · have := a7.grown.isWire i6.1
          rw [← t6, ← a7.grown.ext.fixed.1] at this
          exact this
    exact a1.trans (a2.trans (a3.trans (a4.trans (a5.trans (a6.trans (a7.trans a8))))))
  refine shaped_line (shaped_line ?_)
  have : L ∈ (snoc (snoc x6.2.plan.lines (lineOf .K _ ⟨vec [(x3.1, x4.1)], none, none⟩ _ _ _ 4)) (lineOf .K _ ⟨vec [], some x6.1, none⟩ _ _ _ 5)).val := hL
  rw [snoc_val _ (by rw [snoc_val _ (by omega)]; simp; omega), snoc_val _ (by omega)] at this
  simp only [List.mem_append, List.mem_singleton] at this
  rcases this with (a | rfl) | rfl
  · exact g6.2 L a
  · exact shaped_given [x3.1, x4.1] (by simp [lineOf, formWires, ev]) (by simpa using ⟨n3, n4⟩) ⟨rfl, rfl⟩
  · exact shaped_given [x6.1] (by simp [lineOf, formWires]) (by simpa using n6) ⟨rfl, rfl⟩

end Refine.NunatakCores.Proof.Pass

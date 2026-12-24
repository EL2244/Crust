import Refine.SeedEngine.Proof.Program.Closed.Check.Steps
import Refine.SeedEngine.Proof.Program.Closed.Check.Lines
/-! # The check keeps the rules -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c c' : Program} {n : ℕ}

/-- The five rings of small values, each with its check ring and the lanes of a group. -/
def Pair (small whole : Ring) (pack : ℕ) : Prop := small = .Bit ∧ whole = .K ∧ pack = 256 ∨ small = .Residue ∧ whole = .F ∧ pack = 11 ∨
  (∃ b : Usize, small = .Z b ∧ whole = .L b ∧ pack = 256 ∧ 1 ≤ b.val ∧ b.val ≤ 41) ∨ small = .P ∧ whole = .Six ∧ pack = 6 ∨
  small = .Large ∧ whole = .Large6 ∧ pack = 1
theorem Pair.check {small whole pack} (h : Pair small whole pack) : CheckRing whole ∧ 0 < pack ∧ pack ≤ 256 := by
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨b, -, rfl, rfl, a⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> refine ⟨?_, by omega, by omega⟩
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl ⟨b, rfl, a⟩)), .inr (.inr (.inr (.inl rfl))), .inr (.inr (.inr (.inr rfl)))]
/-- The fields of the check in one ring. -/
structure Laid (c : Program) (small : Ring) (pack levels : ℕ) (f : Folds) : Prop where
  lines : nats f.small.val = linesIn c.plan small ∧ nats f.whole.val = linesIn c.plan f.ring
  blocks : nats f.blocks.val = blocksIn c.plan small f.ring pack (if Binary small then levels else 0) ∧
    (f.split = true ↔ Splits c.plan small f.ring pack)
  places : f.levels.val.length = f.blocks.val.length ∧ f.weighed = c.plan.weighed ∧ ∀ l < f.blocks.val.length,
    Hand c (nats f.levels.val)[l]! .Kept f.ring (2 * Check.blocks f l - 2) c.plan.parties.wide (c.plan.weighed.val + 1 + l)
  last : match f.last with
    | none => f.blocks.val = []
    | some a => f.blocks.val ≠ [] ∧ IsWire c.plan a.1.val f.ring 1 ∧ (step c.plan a.2.val).public.isSome ∧
      ∃ r, Hand c a.2.val .Open f.ring 1 c.plan.parties.narrow r ∧ c.plan.weighed.val + f.blocks.val.length < r
  further : f.further.val.length < c.plan.terms.slots.val ∧ (f.ring = .Six ∨ f.ring = .Large6 → f.further.val = []) ∧
    ((c.plan.terms.slots.val = 1 ∨ c.plan.parties.folds = false) ∨ f.blocks.val = [] ∨ f.further.val.length + 1 = c.plan.terms.slots.val →
      Check.order f ≠ [] ∨ f.blocks.val ≠ [] → f.ring ≠ .Six → f.ring ≠ .Large6 → f.further.val.length + 1 = c.plan.terms.slots.val) ∧
    (f.ring ≠ .F → Check.order f ≠ [] ∨ f.blocks.val ≠ [])
/-- The rules on the check in one ring. -/
structure Folded (c : Program) (f : Folds) : Prop where
  ok : ∃ small pack levels, Pair small f.ring pack ∧ Laid c small pack levels f
  blinds : f.tested.val = (if f.last.isSome then 2 else if Check.order f = [] then 0 else 1) + (if f.ring = .F ∧ c.plan.ties.val ≠ [] then 1 else 0) ∧
    0 < f.tested.val ∧ ∀ w ∈ f.blinds :: f.further.val, IsWire c.plan w.val f.ring (f.tested.val * (allTargets c.plan).length)
  flow : (∀ a ∈ f.last, Stays c a.1.val 0) ∧ ∀ w ∈ f.blinds :: f.further.val, From c.plan w.val .Blind
  fresh : ∀ a ∈ f.last, ∀ L ∈ c.plan.lines.val, a.1.val ∉ reads L.form

theorem line_same (hl : c'.plan.lines = c.plan.lines) : line c'.plan = line c.plan := funext fun i => by rw [line, hl, line]
theorem linesIn_same (hl : c'.plan.lines = c.plan.lines) (r : Ring) : linesIn c'.plan r = linesIn c.plan r := by
  rw [linesIn, line_same hl, hl, linesIn]
theorem splits_same (e : Extends c c') (hl : c'.plan.lines = c.plan.lines) (a b k) : Splits c'.plan a b k ↔ Splits c.plan a b k := by
  rw [Splits, productsIn, linesIn_same hl, line_same hl, e.fixed.2, Splits, productsIn]
/-- The counts of blocks depend on the lines alone. -/
theorem blocksIn_same (h : Sound c n) (e : Extends c c') (hl : c'.plan.lines = c.plan.lines) (a b k l) :
    blocksIn c'.plan a b k l = blocksIn c.plan a b k l := by
  have pi (r : Ring) (k : ℕ) : productsIn c'.plan r k = productsIn c.plan r k := by rw [productsIn, linesIn_same hl, line_same hl, productsIn]
  have st : starsIn c'.plan a = starsIn c.plan a := by
    rw [starsIn, linesIn_same hl, line_same hl, starsIn]
    refine congrArg _ (List.map_congr_left fun i hi => ?_)
    cases s : (line c.plan i).form.star with
    | none => rfl
    | some x => exact congrArg (·.val) (e.node ((h.lines _ (line_mem (mem_linesIn'.1 hi).1)).2.2.2.2.1 x.2.val
        (mem_reads' (by simp [starWires, s])))).2.2.1
  simp only [blocksIn, pi, st, splits_same e hl, e.fixed.2]
theorem Laid.mono (h : Sound c n) (e : Grown c c') (hl : c'.plan.lines = c.plan.lines) {small pack levels f} (x : Laid c small pack levels f) :
    Laid c' small pack levels f := by
  have ew := e.same.2.2.2.2.2.1
  refine ⟨by rw [linesIn_same hl, linesIn_same hl]; exact x.lines, by rw [blocksIn_same h e.ext hl, splits_same e.ext hl]; exact x.blocks,
    ⟨x.places.1, ew ▸ x.places.2.1, fun l a => by rw [e.ext.fixed.2, ew]; exact (x.places.2.2 l a).mono e.ext⟩, ?_, by rw [e.ext.fixed.1, e.ext.fixed.2]; exact x.further⟩
  have := x.last
  split <;> rename_i hs <;> rw [hs] at this
  · exact this
  · obtain ⟨a1, a2, a3, r, a4, a5⟩ := this
    rw [e.ext.fixed.2, ew, (e.ext.step a4.1).2]
    exact ⟨a1, wire_mono e.ext a2, a3, r, a4.mono e.ext, a5⟩
theorem Hand.handed {R : Type} {C : Check.Checks R} {p kind k U r} (x : Hand c p kind C.whole k U r) :
    Check.Handed C c.plan p kind k U ∧ (step c.plan p).round.val = r := ⟨⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1⟩, x.2.2.2.2.2.2⟩
theorem Laid.foldsOk {R : Type} {C : Check.Checks R} {f : Folds} (h : Sound c n)
    (fl : C.whole ≠ .Six → C.whole ≠ .Large6 → (c.plan.terms.slots.val = 1 ∨ c.plan.parties.folds = false) ∨ f.blocks.val = [] ∨
      f.further.val.length + 1 = c.plan.terms.slots.val) (r : Rest c) (hi : ∀ L ∈ c.plan.lines.val, ¬ Inner L.ring)
    (hw : C.small = .Bit ∧ C.whole = .K ∨ C.small = .Residue ∧ C.whole = .F ∨ C.small = .P ∧ C.whole = .Six ∨
      C.small = .Large ∧ C.whole = .Large6) (hp : 0 < C.pack ∧ C.pack ≤ 256)
    {levels} (e : f.ring = C.whole) (x : Laid c C.small C.pack levels f) : Check.FoldsOk C c.plan f := by
  have nb : ¬ Binary C.small ∧ ¬ Binary C.whole := by rcases hw with y | y | y | y <;> simp [y.1, y.2, Binary]
  obtain ⟨x1, x2, x3, x4, x5⟩ := x
  rw [e] at x1 x2 x3 x4 x5
  rw [if_neg nb.1] at x2
  obtain ⟨k1, k2, k3⟩ := foldsOk_of h r hi hw hp f x1.1 x1.2 x2.1 x2.2
  have y1 : nats f.small.val = Check.linesIn c.plan C.small := x1.1.trans (linesIn_eq nb.1)
  have y2 : nats f.whole.val = Check.linesIn c.plan C.whole := x1.2.trans (linesIn_eq nb.2)
  have run : ¬ c.plan.run = true := by simp [h.modes.2.2.1]
  refine ⟨y1 ▸ .refl _, y2 ▸ .refl _, fun _ => ⟨y1, y2⟩, k1, k2, k3,
    ⟨x3.1, fun _ => x3.2.1, fun l a => by rw [if_neg run, x3.2.1]; exact (x3.2.2 l a).handed⟩, ?_, x5.1, fun a y z => x5.2.2.1 (fl y z) (.inl a) y z⟩
  split <;> rename_i hs <;> rw [hs] at x4
  · exact x4
  · obtain ⟨a1, a2, -, _, a4, a5⟩ := x4
    rw [if_neg run, x3.2.1]
    exact ⟨a1, a2, a4.handed.1, a4.handed.2 ▸ a5⟩
theorem Laid.wideOk (h : Sound c n) (fl : c.plan.terms.slots.val = 1 ∨ c.plan.parties.folds = false) (g : Core c) (r : Rest c) (hi : ∀ L ∈ c.plan.lines.val, ¬ Inner L.ring) {b : Usize} (h1 : 1 ≤ b.val)
    (hb : ∀ L ∈ c.plan.lines.val, ∀ k, L.ring = .Z k → k.val ≤ b.val) {levels f} (e : f.ring = .L b) (x : Laid c (.Z b) 256 levels f) :
    Check.WideOk c.plan f b.val := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := x
  have ew : (Check.Wide.checkL b.val).whole = .L b := congrArg Ring.L (word_of_val b)
  have some := x5.2.2.2 (by rw [e]; nofun)
  have fu := x5.2.2.1 (.inl fl) some (by rw [e]; nofun) (by rw [e]; nofun)
  rw [e] at x1 x2
  rw [if_pos ⟨b, rfl⟩] at x2
  obtain ⟨k1, k2, k3, k4, k5⟩ := wideOk_of h g r hi hb f x1.1 x1.2 x2.1 fu
  have lb : f.blocks.val.length = (nats f.blocks.val).length := (nats_length _).symm
  have yes : f.blocks.val ≠ [] → c.plan.parties.folds = true ∧ f.small.val ≠ [] ∧ Check.blocks f 0 = 8 := fun a => by
    dsimp only at k5
    split at k5
    · rename_i y
      obtain ⟨l, q, -⟩ := k5
      exact ⟨y.1, fun o => by simp [Check.Wide.groups, o, nats] at y, by rw [Check.blocks, q]; rfl⟩
    · exact absurd k5 a
  rw [e, ← ew] at x3
  refine ⟨⟨⟨⟨b, e, rfl⟩, h1, h.terms⟩, k2, ⟨k4, by have := h.slots_le; rw [Proof.cap_eq]; omega⟩,
    ⟨fun l a => ?_, fun a _ => (yes a).2.2⟩, ?_⟩, ⟨x1.1.trans (linesIn_z ..), some.elim (fun a o => a (by simp [Check.order, o, k1, nats]))
      fun a => (yes a).2.1, k1, Bool.eq_false_iff.2 fun a => nomatch (x2.2.1 a).2.1⟩, fun i m => let y := h.lines _ (line_mem (k2 i (by
        simpa [Check.order, k1, nats] using m)).1); ⟨y.2.1, y.2.2.1, (k3 i m).2.2⟩, k5,
    ⟨x3.1, x3.2.1, fun l a => (x3.2.2 l a).handed⟩, fun a ha => ?_, fu⟩
  · have m : Check.blocks f l ∈ nats f.blocks.val := get_mem (lb ▸ a)
    have := blocksIn_mem (x2.1 ▸ m)
    omega
  · split <;> rename_i hs <;> rw [hs] at x4
    · exact x4
    · obtain ⟨a1, -, a3, _, a4, -⟩ := x4
      have := fl.resolve_right fun q => by simp [(yes a1).1] at q
      exact ⟨a1, List.length_eq_zero_iff.1 (by omega), a4.1, a3⟩
  · rw [Option.mem_def.1 ha] at x4
    obtain ⟨-, a2, -, _, a4, a5⟩ := x4
    rw [e, ← ew] at a4
    exact ⟨a2, a4.handed.1, a4.handed.2 ▸ a5⟩
theorem targets_same (e : Extends c c') : allTargets c'.plan = allTargets c.plan := by
  simp only [allTargets, preparers, e.fixed.2]
theorem Folded.mono (s : Sound c n) (g : Core c) (e : Grown c c') (hl : c'.plan.lines = c.plan.lines) {f} (h : Folded c f) : Folded c' f := by
  refine ⟨let ⟨a, b, d, x, y⟩ := h.ok; ⟨a, b, d, x, y.mono s e hl⟩, ?_,
    ⟨fun a ha => (h.flow.1 a ha).mono g e, fun w hw => (h.flow.2 w hw).mono g e (h.blinds.2.2 w hw).1⟩, hl ▸ h.fresh⟩
  rw [e.same.1, targets_same e.ext]
  exact ⟨h.blinds.1, h.blinds.2.1, fun w hw => wire_mono e.ext (h.blinds.2.2 w hw)⟩

/-- A new check ring changes nothing else. -/
theorem folds_atom (h : Inv c n) (hn : n + 1 < 2 ^ 32 - 2 ^ 20) (f : Folds) : let c' : Program := { c with plan.folds := snoc c.plan.folds f }
    Inv c' (n + 1) ∧ Grown c c' ∧ c'.plan.folds.val = c.plan.folds.val ++ [f] := by
  have e : (snoc c.plan.folds f).val = c.plan.folds.val ++ [f] := snoc_val _ (by have := h.1.lengths; omega)
  have s := h.1.mono (Nat.le_succ n) hn
  have x := Extends.refl c
  refine ⟨⟨⟨s.small, s.terms, s.modes, s.slot, ⟨s.lengths.1, s.lengths.2.1, s.lengths.2.2.1, s.lengths.2.2.2.1, ?_⟩, s.sums, s.nodes, s.publics,
    s.steps, s.lines, s.ties, s.numbers, s.factors, s.regions, s.stars, s.wide, s.picks, s.kind⟩, fun ok => ?_⟩,
    ⟨⟨x.fixed, x.nodes, x.has, x.lists, x.regions, x.refused⟩, List.prefix_rfl, (Grown.refl c).same, (Grown.refl c).later⟩, e⟩
  · show (snoc _ _).val.length ≤ _
    rw [e, List.length_append, List.length_singleton]
    exact Nat.succ_le_succ h.1.lengths.2.2.2.2
  · obtain ⟨g, r⟩ := h.2 ok
    exact ⟨⟨g.parties, g.nodes, g.steps, g.regions, g.order, g.owned, g.shown, g.masks, g.second⟩, r.lines, r.forms, r.ties, r.numbers⟩

/-- The fields of the new check ring, after its levels, its last mask and its blinds. -/
theorem folded_of {small whole : Ring} {pack levels rows tested slots m1 m2 m3 top : ℕ} {blocks : List ℕ} (hw : Pair small whole pack) (h : Inv c n)
    (hB : blocksIn c.plan small whole pack (if Binary small then levels else 0) = blocks) (h2 : blocks.length ≤ levels) (h3 : levels ≤ 66)
    {places : List Place × Program} {last : Option (Wire × Place) × Program} {b : (Wire × List Wire) × Program}
    (a1 : Quiet whole c places.2 m1 top) (a2 : places.1.length = blocks.length) (a3 : ∀ l < blocks.length,
      Hand places.2 (places.1[l]!).val .Kept whole (2 * blocks[l]! - 2) c.plan.parties.wide (c.plan.weighed.val + 1 + l))
    (b1 : Quiet whole places.2 last.2 m2 top) (b2 : match last.1 with
      | none => blocks = []
      | some a => blocks ≠ [] ∧ IsWire last.2.plan a.1.val whole 1 ∧ (last.2.refused = false → Stays last.2 a.1.val 0) ∧
        Hand last.2 a.2.val .Open whole 1 c.plan.parties.narrow (c.plan.weighed.val + levels + 1) ∧
        places.2.plan.nodes.val.length ≤ a.1.val ∧ (step last.2.plan a.2.val).public.isSome)
    (hR : (if blocks ≠ [] then 2 else if linesIn c.plan small ++ linesIn c.plan whole = [] then 0 else 1) = rows)
    (hT : (rows + if whole = .F ∧ c.plan.ties.val ≠ [] then 1 else 0) = tested) (t0 : ¬ tested = 0) (t3 : tested ≤ 3)
    (r0 : rows = 0 ↔ blocks = [] ∧ linesIn c.plan small ++ linesIn c.plan whole = [])
    (s2 : slots < c.plan.terms.slots.val ∧ ((c.plan.terms.slots.val = 1 ∨ c.plan.parties.folds = false) ∨ blocks = [] →
      0 < rows → whole ≠ .Six → whole ≠ .Large6 → slots + 1 = c.plan.terms.slots.val) ∧
      (whole = .Six ∨ whole = .Large6 → slots = 0))
    (d1 : Quiet whole last.2 b.2 m3 top) (d2 : b.1.2.length = slots)
    (d3 : ∀ w ∈ b.1.1 :: b.1.2, IsWire b.2.plan w.val whole (tested * (allTargets c.plan).length) ∧ From b.2.plan w.val .Blind)
    (ok : b.2.refused = false) {f : Folds} (hf : (⟨whole, vec ((linesIn c.plan small).map word), vec ((linesIn c.plan whole).map word),
      c.plan.weighed, vec (blocks.map word), vec places.1, decide (Splits c.plan small whole pack), last.1, word tested, b.1.1,
      vec b.1.2, vec [], false⟩ : Folds) = f) : Folded b.2 f := by
  have hb : ∀ b ∈ blocks, 2 ≤ b ∧ b ≤ 8 := fun b m => blocksIn_mem (hB ▸ m)
  have q := a1.trans b1
  have q' := q.trans d1
  have hs := h.1.small
  have s1 := h.1.slots_le
  have ll := h.1.lines_le
  have nl (r : Ring) : nats (vec ((linesIn c.plan r).map word)).val = linesIn c.plan r :=
    nats_words (by have := linesIn_le c.plan r; omega) fun x hx => by have := (mem_linesIn'.1 hx).1; omega
  have nb : nats f.blocks.val = blocks := by rw [← hf]; exact nats_words (by omega) fun x hx => by have := hb x hx; omega
  have lb : f.blocks.val.length = blocks.length := by rw [← nb, nats_length]
  have vp : f.levels.val = places.1 := by rw [← hf]; exact vec_val (by omega)
  have vf : f.further.val = b.1.2 := by rw [← hf]; exact vec_val (by omega)
  have eo : Check.order f = linesIn c.plan small ++ linesIn c.plan whole := by rw [Check.order, ← hf, nl, nl]
  have el : f.last = last.1 := by rw [← hf]
  have er : f.ring = whole := by rw [← hf]
  have eb : f.blocks.val = [] ↔ blocks = [] := by rw [← List.length_eq_zero_iff, lb, List.length_eq_zero_iff]
  have e2 := (b1.trans d1).atom.grown.ext
  have e3 := q'.atom.grown
  have et : f.tested.val = tested := by rw [← hf]; exact word_val (by omega)
  have ei : f.blinds = b.1.1 := by rw [← hf]
  refine ⟨⟨small, pack, levels, er ▸ hw, ?_, ?_, ⟨by rw [vp, lb, a2], by rw [e3.same.2.2.2.2.2.1, ← hf], fun l hl => ?_⟩, ?_, ?_⟩,
    ⟨?_, by omega, ?_⟩, ⟨fun a ha => ?_, ?_⟩, fun a ha L hL hw => ?_⟩
  · rw [linesIn_same q'.lines, linesIn_same q'.lines, er, ← hf]; exact ⟨nl _, nl _⟩
  · rw [blocksIn_same h.1 e3.ext q'.lines, splits_same e3.ext q'.lines, er, nb, hB, ← hf]; simp
  · rw [lb] at hl
    have y : (nats f.levels.val)[l]! = (places.1[l]!).val := by
      rw [vp]; simp [nats, List.getElem?_eq_getElem (a2 ▸ hl)]
    rw [y, Check.blocks, nb, er, e3.ext.fixed.2, e3.same.2.2.2.2.2.1]
    exact (a3 l hl).mono e2
  · rw [el]
    split <;> rename_i x <;> rw [x] at b2
    · exact eb.2 b2
    · rw [e3.ext.fixed.2, e3.same.2.2.2.2.2.1, er, lb, (d1.atom.grown.ext.step b2.2.2.2.1.1).2]
      exact ⟨mt eb.1 b2.1, wire_mono d1.atom.grown.ext b2.2.1, b2.2.2.2.2.2, _, b2.2.2.2.1.mono d1.atom.grown.ext, by omega⟩
  · rw [vf, e3.ext.fixed.1, e3.ext.fixed.2, eo, er, Ne, Ne, eb, ← List.length_eq_zero_iff (l := b.1.2), d2]
    refine ⟨s2.1, s2.2.2, fun fl x => (or_assoc.2 fl).elim
      (s2.2.1 · (Nat.pos_of_ne_zero fun y => x.elim (· (r0.1 y).2) (· (r0.1 y).1))) fun y _ _ => y, fun x => ?_⟩
    rw [if_neg (mt And.left x)] at hT
    exact (not_and_or.1 (mt r0.2 (by omega))).symm
  · rw [et, ← hT, ← hR, er, e3.same.1, eo, el]
    congr 1
    cases x : last.1 <;> rw [x] at b2
    · simp [b2]
    · simp [b2.1]
  · rw [et, er, ei, vf, targets_same e3.ext]
    exact fun w hw => (d3 w hw).1
  · rw [el, Option.mem_def] at ha
    rw [ha] at b2
    have ok' := d1.atom.ok ok
    exact (b2.2.2.1 ok').mono (q.atom.inv.2 ok').1 d1.atom.grown
  · rw [ei, vf]
    exact fun w hw => (d3 w hw).2
  · rw [el, Option.mem_def] at ha
    rw [ha] at b2
    have := (h.1.lines L (q'.lines ▸ hL)).2.2.2.2.1 _ hw
    have := a1.atom.grown.nodes.length_le
    have := b2.2.2.2.2.1
    omega

theorem check_spec {small whole : Ring} {pack levels : ℕ} (hw : Pair small whole pack) (h : Inv c n) (hn : n ≤ 2 ^ 31 + 2 ^ 23)
    (h1 : c.plan.weighed.val ≤ n) (h2 : (blocksIn c.plan small whole pack 0).length ≤ levels) (h3 : levels ≤ 66) :
    let c' := check small whole pack levels c
    Inv c' (n + 2 ^ 20) ∧ Grown c c' ∧ c'.plan.link = c.plan.link ∧ c'.plan.lines = c.plan.lines ∧
      (∀ s ∈ c'.plan.steps.val, s ∈ c.plan.steps.val ∨ s.form = none ∧ s.round.val ≤ c.plan.weighed.val + levels + 1 ∧ s.ring = whole) ∧
      (c' = c ∧ linesIn c.plan small ++ linesIn c.plan whole = [] ∨
        ∃ f, c'.plan.folds.val = c.plan.folds.val ++ [f] ∧ f.ring = whole ∧ (c'.refused = false → Folded c' f)) ∧
      (c.refused = false → c'.refused = false) ∧ (∀ S, Zones S c → ¬ S (unitOf whole) → Zones (fun u => S u ∨ u = unitOf whole) c') ∧
      ∀ g ∈ c'.plan.folds.val.drop c.plan.folds.val.length, g.by_slot.val = [] ∧
        Check.order g = linesIn c.plan small ++ linesIn c.plan whole ∧ (g.blocks.val ≠ [] →
          blocksIn c.plan small whole pack (if Binary small then levels else 0) ≠ [] ∧ (c.plan.ties.val = [] → g.further.val = [])) := by
  have hw' := hw.check.1
  replace h2 : (blocksIn c.plan small whole pack (if Binary small then levels else 0)).length ≤ levels := by
    split
    · rename_i a
      refine blocksIn_levels h.1 ?_ hw.check.2 h2
      rcases hw with x | x | ⟨_, x⟩ | x | x <;> simp [x.1, x.2.1, Binary] at a ⊢
    · exact h2
  simp only [check, checkWith]
  generalize hB : blocksIn c.plan small whole pack (if Binary small then levels else 0) = blocks at h2 ⊢
  have hb : ∀ b ∈ blocks, 2 ≤ b ∧ b ≤ 8 := fun b m => blocksIn_mem (hB ▸ m)
  obtain ⟨⟨a1, a0⟩, a2, a3⟩ := levels_spec hw' h hn (top := c.plan.weighed.val + levels + 1) hb (by omega) h1 (by omega)
  have p0 : blocks = [] → (blocks.zipIdx.mapM (fun b => level whole b.1 b.2) c).2 = c := by rintro rfl; rfl
  generalize hP : blocks.zipIdx.mapM (fun b => level whole b.1 b.2) c = places at a0 a1 a2 a3 p0 ⊢
  have w1 : places.2.plan.weighed = c.plan.weighed := a1.atom.grown.same.2.2.2.2.2.1
  obtain ⟨last, e, ⟨b1, b0⟩, b3, b2⟩ : ∃ last : Option (Wire × Place) × Program, (if blocks = [] then (none, places.2) else
      (some (lastMask whole levels places.2).1, (lastMask whole levels places.2).2)) = last ∧
      (Quiet whole places.2 last.2 (n + 264400) (c.plan.weighed.val + levels + 1) ∧ Calm places.2 last.2) ∧ (blocks = [] → last.2 = c) ∧
      match last.1 with
        | none => blocks = []
        | some a => blocks ≠ [] ∧ IsWire last.2.plan a.1.val whole 1 ∧ (last.2.refused = false → Stays last.2 a.1.val 0) ∧
          Hand last.2 a.2.val .Open whole 1 c.plan.parties.narrow (c.plan.weighed.val + levels + 1) ∧
          places.2.plan.nodes.val.length ≤ a.1.val ∧ (step last.2.plan a.2.val).public.isSome := by
    refine ⟨_, rfl, ?_⟩
    split <;> rename_i x
    · exact ⟨⟨(Quiet.refl a1.atom.inv _).mono (by omega) (by omega), fun _ => id⟩, p0, x⟩
    · obtain ⟨d1, d2⟩ := lastMask_spec hw' a1.atom.inv (by omega) (levels := levels) (by rw [w1]; omega)
      rw [w1, a1.atom.grown.ext.fixed.2] at d2
      rw [w1] at d1
      exact ⟨d1, (absurd · x), x, d2⟩
  rw [e]
  have q := a1.trans b1
  generalize hR : (if blocks ≠ [] then 2 else if linesIn c.plan small ++ linesIn c.plan whole = [] then 0 else 1) = rows
  generalize hT : (rows + if whole = .F ∧ c.plan.ties.val ≠ [] then 1 else 0) = tested
  have r2 : rows ≤ 2 := by rw [← hR]; split_ifs <;> omega
  have t3 : tested ≤ 3 := by rw [← hT]; split_ifs <;> omega
  have r0 : rows = 0 ↔ blocks = [] ∧ linesIn c.plan small ++ linesIn c.plan whole = [] := by rw [← hR]; split_ifs <;> simp_all
  split <;> rename_i t0
  · have z := r0.1 (by omega)
    rw [b3 z.1]
    exact ⟨h.mono (by omega) (by omega), .refl c, rfl, rfl, fun _ => .inl, .inl ⟨rfl, z.2⟩, id, fun S y _ => y.mono fun _ => .inl, by simp⟩
  have tl : (allTargets c.plan).length ≤ 32 := Proof.listed_le _
  have tc : tested * (allTargets c.plan).length ≤ 96 := (Nat.mul_le_mul t3 tl).trans (by norm_num)
  have ec : (word (tested * (allTargets c.plan).length)).val = tested * (allTargets c.plan).length := word_val (by omega)
  have hv := h.1.terms
  have s1 : 1 ≤ c.plan.terms.slots.val ∧ c.plan.terms.slots.val ≤ 16 := by unfold Valid at hv; omega
  generalize hS : (if rows = 1 ∧ whole ≠ .Six ∧ whole ≠ .Large6 ∨ whole = .F ∧ ∃ t ∈ c.plan.ties.val, ∃ w ∈ t.val, 0 < (node c.plan w.val).slot.val
    then c.plan.terms.slots.val - 1 else 0) = slots
  have s2 : slots < c.plan.terms.slots.val ∧ ((c.plan.terms.slots.val = 1 ∨ c.plan.parties.folds = false) ∨ blocks = [] →
      0 < rows → whole ≠ .Six → whole ≠ .Large6 → slots + 1 = c.plan.terms.slots.val) ∧
      (whole = .Six ∨ whole = .Large6 → slots = 0) := by
    rw [← hS]; split <;> rename_i x
    · exact ⟨by omega, fun _ _ _ _ => by omega, fun y => by rcases y with y | y <;> simp [y] at x⟩
    · refine ⟨by omega, fun fl y z z' => ?_, fun _ => rfl⟩
      have r1 : rows ≠ 1 := fun a => x (.inl ⟨a, z, z'⟩)
      have nb : blocks ≠ [] := fun a => by rw [if_neg (not_not.2 a)] at hR; split at hR <;> omega
      exact ((fl.resolve_right nb).resolve_right fun a => nb (by rw [← hB]; simp [blocksIn, a])).symm
  obtain ⟨d1, d2, d3, d4⟩ := blinded_spec hw' q.atom.inv (by omega) (count := word (tested * (allTargets c.plan).length)) (slots := slots)
    (c.plan.weighed.val + levels + 1) (by omega) (fun ok => by
      have g := (h.2 (q.atom.ok ok)).1.parties
      rw [ec]
      refine Nat.mul_pos (by omega) ?_
      obtain ⟨j, hj⟩ := Finset.card_pos.1 (show 0 < (members c.plan.parties.wide.val).card from (Nat.zero_le _).trans_lt g.2.2.2.2.1)
      rw [members, Finset.mem_filter, Finset.mem_range, ← g.2.2.1, Nat.testBit_and, Bool.and_eq_true] at hj
      exact List.length_pos_of_mem (Proof.mem_listed.2 ⟨hj.1, by rw [Nat.testBit_or, preparers, hj.2.2]; rfl⟩))
    (by rw [q.atom.grown.ext.fixed.1]; exact s2.1) s2.2.2
  generalize blinded whole (word (tested * (allTargets c.plan).length)) slots last.2 = b at d1 d2 d3 d4 ⊢
  have q' := q.trans d1
  generalize hf : (⟨whole, vec ((linesIn c.plan small).map word), vec ((linesIn c.plan whole).map word), c.plan.weighed,
    vec (blocks.map word), vec places.1, decide (Splits c.plan small whole pack), last.1, word tested, b.1.1, vec b.1.2, vec [], false⟩ : Folds) = f
  obtain ⟨g1, g2, g3⟩ := folds_atom q'.atom.inv (by omega) f
  refine ⟨g1.mono (by omega) (by omega), q'.atom.grown.trans g2, q'.atom.still.1, q'.lines, q'.steps,
    .inr ⟨f, by rw [g3, q'.atom.still.2], by rw [← hf], fun ok => ?_⟩, q'.passes,
    fun S y z => let t := d4 S (b0 S (a0 S y)) z; ⟨t.1.of_eq rfl rfl, t.2⟩, fun g hg => ?_⟩
  swap
  · rw [g3, q'.atom.still.2, List.drop_left, List.mem_singleton] at hg
    rw [hg, ← hf]
    have ll := h.1.lines_le
    have nl (r : Ring) : nats (vec ((linesIn c.plan r).map word)).val = linesIn c.plan r :=
      nats_words (by have := linesIn_le c.plan r; omega) fun x hx => by have := (mem_linesIn'.1 hx).1; omega
    refine ⟨vec_nil, by rw [Check.order, nl, nl], fun a => ?_⟩
    have nb : blocks ≠ [] := fun o => a (by simp [o])
    refine ⟨nb, fun z => ?_⟩
    rw [if_pos nb] at hR
    rw [if_neg (by simp [← hR, z])] at hS
    rw [List.length_eq_zero_iff.1 (d2.trans hS.symm)]; exact vec_nil
  have ok : b.2.refused = false := ok
  exact Folded.mono q'.atom.inv.1 (q'.atom.inv.2 ok).1 g2 rfl
    (folded_of hw h hB h2 h3 a1 a2 a3 b1 b2 hR hT t0 t3 r0 s2 d1 d2 (ec ▸ d3 ok) ok hf)

end Refine.SeedEngine.Batch.Build

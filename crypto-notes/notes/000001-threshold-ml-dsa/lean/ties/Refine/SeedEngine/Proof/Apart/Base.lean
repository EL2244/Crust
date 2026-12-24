import Refine.SeedEngine.Statement.Apart
import Refine.SeedEngine.Proof.Honest.PlacedClose
/-! # What the builder keeps on regions, masks and blinds -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Laid
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c c' c'' : Program} {k n : ℕ} {B : program.Unit → Prop} {P Q R : Plan} {ok : Prop}

def famOf (s : Step) : Family := match s.kind with
  | .Input j => .Known j 0#u32
  | _ => .All
def Fresh (P : Plan) (w : ℕ) (u : Use) (y : Family) : Prop := w < P.nodes.val.length ∧ ∃ r a, (node P w).op = .Drawn r a ∧
  r.val < P.regions.val.length ∧ (region P r.val).stream = u ∧ (region P r.val).copy = none ∧ (region P r.val).family = y
def Twin (G H : Region) : Prop := H.copy = none ∧ H.slot.val = 0 ∧ G.slot.val ≠ 0 ∧ G.family = .All ∧ H.family = .All ∧ G.stream = H.stream ∧
  G.unit = H.unit ∧ G.len = H.len ∧ G.apart = true ∧ (H.apart = true ∨ H.stream = .Blind)
def Copied (P : Plan) (r : ℕ) : Prop := ∀ i ∈ (region P r).copy, i.val < r ∧ Twin (region P r) (region P i.val) ∧
  ∀ r' < r, (region P r').copy = some i → (region P r').slot ≠ (region P r).slot
def Starts (P : Plan) (w i : Usize) : Prop := w.val < P.nodes.val.length ∧ ∃ r, (node P w.val).op = .Drawn r 0#usize ∧
  r.val < P.regions.val.length ∧ (region P r.val).copy = some i
def Folding (P : Plan) (f : Folds) : Prop := (∀ a ∈ f.last, Fresh P a.1.val .Mask .All) ∧ Fresh P f.blinds.val .Blind .All ∧
  ∃ i, (node P f.blinds.val).op = .Drawn i 0#usize ∧ ∀ w ∈ f.further.val, Starts P w i
def Coin (P : Plan) (p : ℕ) : Prop := p < P.steps.val.length ∧ ∃ a, (step P p).form = some ⟨vec [], some a, none⟩ ∧ Fresh P a.val .Source .All
/-- The low bit of a wire that is drawn as a whole number, if the program is not refused. -/
def Lowed (ok : Prop) (P : Plan) (w : ℕ) : Prop := w < P.nodes.val.length ∧ ∃ b, (node P w).op = .Low b ∧ (ok → b.val < P.nodes.val.length ∧
  ∃ r i k, (node P b.val).op = .Drawn r i ∧ r.val < P.regions.val.length ∧ (region P r.val).unit = .Number k)
structure Lay (ok : Prop) (P : Plan) : Prop where
  copies : ∀ r < P.regions.val.length, Copied P r
  masks : ∀ s ∈ P.steps.val, ∀ a ∈ s.mask, Fresh P a.val .Mask (famOf s) ∨ s.kind = .Kept ∧ Lowed ok P a.val
  folds : ∀ f ∈ P.folds.val, Folding P f
  coins : ∀ l ∈ P.link, ∀ i < 2, Coin P (l.coins.val[i]!).val
def Like (G H : Region) : Prop := H.stream = G.stream ∧ H.family = G.family ∧ H.unit = G.unit ∧ H.slot = G.slot ∧ H.copy = G.copy ∧
  H.apart = G.apart ∧ (G.apart = true ∨ G.stream = .Blind → H.len = G.len)
structure Over (P Q : Plan) : Prop where
  nodes : P.nodes.val.length ≤ Q.nodes.val.length ∧ ∀ w < P.nodes.val.length, (node Q w).op = (node P w).op
  regions : P.regions.val.length ≤ Q.regions.val.length ∧ ∀ r < P.regions.val.length, Like (region P r) (region Q r)
  steps : P.steps.val <+: Q.steps.val

theorem Like.refl (G : Region) : Like G G := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
theorem Like.trans {G H I : Region} (a : Like G H) (b : Like H I) : Like G I := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := b
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, fun o => (b7 (by rw [a1, a6]; exact o)).trans (a7 o)⟩
theorem Twin.like {G H G' H' : Region} (t : Twin G H) (a : Like G G') (b : Like H H') : Twin G' H' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := b
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := t
  unfold Twin
  rw [a1, a2, a3, a4, a6, a7 (.inl t9), b1, b2, b3, b4, b5, b6, b7 t10]
  exact ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩
theorem Over.refl (P : Plan) : Over P P := ⟨⟨le_rfl, fun _ _ => rfl⟩, ⟨le_rfl, fun _ _ => .refl _⟩, List.prefix_rfl⟩
theorem Over.trans (h : Over P Q) (h' : Over Q R) : Over P R :=
  ⟨⟨h.nodes.1.trans h'.nodes.1, fun w hw => (h'.nodes.2 w (hw.trans_le h.nodes.1)).trans (h.nodes.2 w hw)⟩, ⟨h.regions.1.trans h'.regions.1,
    fun r hr => (h.regions.2 r hr).trans (h'.regions.2 r (hr.trans_le h.regions.1))⟩, h.steps.trans h'.steps⟩
theorem Fresh.wider (h : Over P Q) {w u y} (f : Fresh P w u y) : Fresh Q w u y := by
  obtain ⟨a, r, i, b, d, e1, e2, e3⟩ := f
  obtain ⟨l1, l2, -, -, l5, -⟩ := h.regions.2 _ d
  exact ⟨a.trans_le h.nodes.1, r, i, (h.nodes.2 w a).trans b, d.trans_le h.regions.1, l1.trans e1, l5.trans e2, l2.trans e3⟩
theorem Lowed.wider (h : Over P Q) {w} (f : Lowed ok P w) : Lowed ok Q w := by
  obtain ⟨a, b, e, f⟩ := f
  refine ⟨a.trans_le h.nodes.1, b, (h.nodes.2 w a).trans e, fun o => ?_⟩
  obtain ⟨l, r, i, k, x, y, z⟩ := f o
  exact ⟨l.trans_le h.nodes.1, r, i, k, (h.nodes.2 _ l).trans x, y.trans_le h.regions.1, (h.regions.2 _ y).2.2.1.trans z⟩
theorem Starts.wider (h : Over P Q) {w i} (f : Starts P w i) : Starts Q w i := by
  obtain ⟨a, r, b, d, e⟩ := f
  exact ⟨a.trans_le h.nodes.1, r, (h.nodes.2 _ a).trans b, d.trans_le h.regions.1, (h.regions.2 _ d).2.2.2.2.1.trans e⟩
theorem Folding.wider (h : Over P Q) {f} (a : Folding P f) : Folding Q f := by
  obtain ⟨a1, a2, i, a3, a4⟩ := a
  exact ⟨fun x hx => (a1 x hx).wider h, a2.wider h, i, (h.nodes.2 _ a2.1).trans a3, fun w hw => (a4 w hw).wider h⟩
theorem Coin.wider (h : Over P Q) {p} (a : Coin P p) : Coin Q p := by
  obtain ⟨a1, w, a2, a3⟩ := a
  exact ⟨a1.trans_le h.steps.length_le, w, by rw [show step Q p = step P p from prefix_get h.steps a1]; exact a2, a3.wider h⟩
theorem Lay.grow (h : Lay ok P) (o : Over P Q) (h1 : ∀ r, P.regions.val.length ≤ r → r < Q.regions.val.length → Copied Q r)
    (h2 : ∀ s ∈ Q.steps.val, s ∈ P.steps.val ∨ ∀ a ∈ s.mask, Fresh Q a.val .Mask (famOf s) ∨ s.kind = .Kept ∧ Lowed ok Q a.val)
    (h3 : ∀ f ∈ Q.folds.val, f ∈ P.folds.val ∨ Folding Q f) (h4 : Q.link = P.link := by rfl) : Lay ok Q := by
  refine ⟨fun r hr => ?_, fun s hs => (h2 s hs).elim (fun a x hx => (h.masks s a x hx).imp (·.wider o) (·.imp_right (·.wider o))) id,
    fun f hf => (h3 f hf).elim (fun a => (h.folds f a).wider o) id, fun l hl i hi => (h.coins l (h4 ▸ hl) i hi).wider o⟩
  by_cases a : r < P.regions.val.length
  · intro i hi
    have l := o.regions.2 r a
    obtain ⟨b1, b2, b3⟩ := h.copies r a i (by rw [← l.2.2.2.2.1]; exact hi)
    refine ⟨b1, b2.like l (o.regions.2 _ (b1.trans a)), fun r' h' e => ?_⟩
    have l' := o.regions.2 r' (h'.trans a)
    rw [l.2.2.2.1, l'.2.2.2.1]
    exact b3 r' h' (l'.2.2.2.2.1 ▸ e)
  · exact h1 r (not_lt.1 a) hr

/-- No region of blinds has the unit x. -/
def Clear (P : Plan) (x : program.Unit) : Prop := ∀ r < P.regions.val.length, (region P r).stream = .Blind → (region P r).unit ≠ x
theorem Clear.grow {x} (h : Clear P x) (o : Over P Q)
    (h1 : ∀ r, P.regions.val.length ≤ r → r < Q.regions.val.length → (region Q r).stream = .Blind → (region Q r).unit ≠ x) : Clear Q x := by
  intro r hr
  by_cases a : r < P.regions.val.length
  · have l := o.regions.2 r a
    rw [l.1, l.2.2.1]; exact h r a
  · exact h1 r (not_lt.1 a) hr
/-- Room for k more items. -/
def Space (c : Program) (k : ℕ) : Prop := c.plan.nodes.val.length + k < 2 ^ 32 ∧ c.plan.steps.val.length + k < 2 ^ 32 ∧
  c.plan.regions.val.length + k < 2 ^ 32 ∧ c.plan.folds.val.length + k < 2 ^ 32
theorem Space.mono (h : Space c k) {j : ℕ} (hj : j ≤ k) : Space c j := by unfold Space at *; omega
structure Next (B : program.Unit → Prop) (c c' : Program) (k : ℕ) : Prop where
  room : Space c' k
  wider : Over c.plan c'.plan
  slot : c'.slot = c.slot
  fixed : c'.plan.terms = c.plan.terms
  lay : ∀ {ok}, Lay ok c.plan → Lay ok c'.plan
  clear : ∀ x, B x → Clear c.plan x → Clear c'.plan x
theorem Next.refl (h : Space c k) : Next B c c k := ⟨h, .refl _, rfl, rfl, id, fun _ _ => id⟩
theorem Next.trans {j} (h : Next B c c' j) (h' : Next B c' c'' k) : Next B c c'' k :=
  ⟨h'.room, h.wider.trans h'.wider, h'.slot.trans h.slot, h'.fixed.trans h.fixed, fun p => h'.lay (h.lay p),
    fun x b p => h'.clear x b (h.clear x b p)⟩
theorem Next.mono (h : Next B c c' k) {j : ℕ} (hj : j ≤ k) : Next B c c' j := ⟨h.room.mono hj, h.wider, h.slot, h.fixed, h.lay, h.clear⟩
theorem Next.weak (h : Next (fun _ => True) c c' k) : Next B c c' k := ⟨h.room, h.wider, h.slot, h.fixed, h.lay, fun x _ => h.clear x trivial⟩
/-- c'' has the wires, places, regions and folds of c'. -/
theorem Next.same (h : Next B c c' k) (e1 : c''.plan.nodes = c'.plan.nodes := by rfl) (e2 : c''.plan.steps = c'.plan.steps := by rfl)
    (e3 : c''.plan.regions = c'.plan.regions := by rfl) (e4 : c''.plan.folds = c'.plan.folds := by rfl) (e5 : c''.slot = c'.slot := by rfl)
    (e6 : c''.plan.terms = c'.plan.terms := by rfl) (e7 : c''.plan.link = c'.plan.link := by rfl) : Next B c c'' k := by
  have o : Over c'.plan c''.plan := ⟨⟨e1 ▸ le_rfl, fun w _ => by unfold node; rw [e1]⟩, ⟨e3 ▸ le_rfl, fun r _ => by
    unfold region; rw [e3]; exact .refl _⟩, e2 ▸ List.prefix_rfl⟩
  refine h.trans ⟨by have := h.room; unfold Space at *; rw [e1, e2, e3, e4]; exact this, o, e5, e6, fun p => p.grow o (fun r a b => ?_)
    (fun s hs => .inl (e2 ▸ hs)) (fun s hs => .inl (e4 ▸ hs)) e7, fun x _ p => p.grow o fun r a b => ?_⟩ <;> (rw [e3] at b; omega)

theorem node_snoc (h : Space c (k + 1)) {x : Node} (e : c'.plan.nodes = snoc c.plan.nodes x) :
    c'.plan.nodes.val.length = c.plan.nodes.val.length + 1 ∧ node c'.plan c.plan.nodes.val.length = x ∧
      (∀ w < c.plan.nodes.val.length, node c'.plan w = node c.plan w) ∧ (word c.plan.nodes.val.length).val = c.plan.nodes.val.length := by
  have e : c'.plan.nodes.val = c.plan.nodes.val ++ [x] := e ▸ snoc_val x (by have := h.1; omega)
  exact ⟨by rw [e]; simp, by unfold node; rw [e, get_snoc], fun w hw => by unfold node; rw [e]; exact prefix_get (List.prefix_append ..) hw,
    word_val (by have := h.1; omega)⟩
/-- One more wire, and at most one more region. -/
theorem next_wire (h : Space c (k + 1)) (x : Node) (e0 : c'.plan.nodes = snoc c.plan.nodes x) (e2 : c'.plan.steps = c.plan.steps)
    (e4 : c'.plan.folds = c.plan.folds) (e5 : c'.slot = c.slot) (e6 : c'.plan.terms = c.plan.terms) (e7 : c'.plan.link = c.plan.link)
    (h1 : c.plan.regions.val.length ≤ c'.plan.regions.val.length ∧ c'.plan.regions.val.length ≤ c.plan.regions.val.length + 1)
    (h2 : ∀ r < c.plan.regions.val.length, Like (region c.plan r) (region c'.plan r))
    (h3 : c.plan.regions.val.length < c'.plan.regions.val.length → let G := region c'.plan c.plan.regions.val.length
      (∀ {ok}, Lay ok c.plan → Copied c'.plan c.plan.regions.val.length) ∧ ∀ x, B x → G.stream = .Blind → G.unit ≠ x) : Next B c c' k := by
  obtain ⟨a, -, b, -⟩ := node_snoc h e0
  have o : Over c.plan c'.plan := ⟨⟨by omega, fun w hw => by rw [b w hw]⟩, ⟨h1.1, h2⟩, e2 ▸ List.prefix_rfl⟩
  refine ⟨by unfold Space at *; rw [e2, e4]; omega, o, e5, e6, fun p => p.grow o (fun r u v => ?_) (fun s hs => .inl (e2 ▸ hs))
    (fun s hs => .inl (e4 ▸ hs)) e7, fun x y p => p.grow o fun r u v => ?_⟩
  · obtain rfl : r = c.plan.regions.val.length := by omega
    exact (h3 v).1 p
  · obtain rfl : r = c.plan.regions.val.length := by omega
    exact (h3 v).2 x y
theorem next_node (h : Space c (k + 1)) (x : Node) : Next B c (addNode x c).2 k :=
  next_wire h x rfl rfl rfl rfl rfl rfl ⟨le_rfl, Nat.le_succ _⟩ (fun _ _ => .refl _) fun a => absurd a (lt_irrefl _)
theorem next_new (h : Space c (k + 1)) (ring count ready known op) (p : Prop) : Next B c (newNode ring count ready known op (need c p)).2 k :=
  next_node (c := need c p) h _ |> fun a => ⟨a.room, a.wider, a.slot, a.fixed, a.lay, a.clear⟩
theorem next_given (h : Space c (k + 1)) (ring count ready known) : Next B c (given ring count ready known c).2 k := next_new h ..

theorem spot_new {y unit slot} (h : Clear c.plan unit) : spotAs c .Blind y unit slot = c.plan.regions.val.length := by
  refine le_antisymm (spotAs_le ..) (not_lt.1 fun a => ?_)
  have f := beforeAs_fields c .Blind y unit slot
  rw [beforeAs_old c _ _ _ _ a] at f
  exact h _ a f.1 f.2.2.1
theorem next_drawnAs (h : Space c (k + 1)) (u y ring count unit slot z) (hu : u ≠ .Blind ∨ Clear c.plan unit ∧ ∀ x, B x → x ≠ unit) :
    let a := drawnAs u y ring count unit slot z c
    Next B c a.2 k ∧ Fresh a.2.plan a.1.val u y ∧ a.2.plan.regions.val = grownAs c u y unit slot (room ring count.val) ∧
      node a.2.plan a.1.val = drawnNodeAs c u y ring count unit slot z := by
  have le := spotAs_le c u y unit slot
  have gl := grownAs_length c u y unit slot (room ring count.val)
  have e : (drawnAs u y ring count unit slot z c).2.plan.regions.val = grownAs c u y unit slot (room ring count.val) := by
    rw [drawnAs_regions]; exact vec_val (by have := h.2.2.1; omega)
  have f := beforeAs_fields c u y unit slot
  have sp : region (drawnAs u y ring count unit slot z c).2.plan (spotAs c u y unit slot) =
      { beforeAs c u y unit slot with len := word ((beforeAs c u y unit slot).len.val + room ring count.val) } := by unfold region; rw [e, grownAs_spot]
  obtain ⟨n1, n2, -, n4⟩ := node_snoc (c' := (drawnAs u y ring count unit slot z c).2) h (drawnAs_nodes ..)
  have sv : (word (spotAs c u y unit slot)).val = spotAs c u y unit slot := word_val (by have := h.2.2.1; omega)
  refine ⟨next_wire h _ (drawnAs_nodes ..) rfl rfl rfl rfl rfl (by rw [e]; omega) (fun r hr => ?_) fun a => ?_, ?_, e, by rw [drawnAs_fst, n4, n2]⟩
  · by_cases o : r = spotAs c u y unit slot
    · subst o
      rw [sp, ← beforeAs_old c _ _ _ _ hr]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun o => ?_⟩
      rw [f.1, f.2.2.2.2.2.2.2] at o
      obtain rfl : u = .Blind := by simpa using o
      have := spot_new (y := y) (slot := slot) (hu.resolve_left (by simp)).1
      omega
    · rw [show region (drawnAs u y ring count unit slot z c).2.plan r = region c.plan r from by rw [← grownAs_other c u y unit slot (room ring count.val) hr o, ← e]; rfl]
      exact .refl _
  · have s : c.plan.regions.val.length = spotAs c u y unit slot := by rw [e] at a; omega
    dsimp only
    unfold Copied
    rw [s, sp]
    refine ⟨fun _ i hi => ?_, fun x b o => ?_⟩
    · rw [show _ = none from f.2.2.2.2.2.2.1] at hi; cases hi
    · rw [show _ = unit from f.2.2.1]
      exact ((hu.resolve_left (not_not.2 (f.1.symm.trans o))).2 x b).symm
  · rw [drawnAs_fst, n4]
    refine ⟨by omega, _, _, by rw [n2]; rfl, by rw [sv, e]; omega, ?_⟩
    rw [sv, sp]
    exact ⟨f.1, f.2.2.2.2.2.2.1, f.2.1⟩
theorem next_drawn (h : Space c (k + 1)) (u y ring count z) (hu : u ≠ .Blind ∨ Clear c.plan (unitOf ring) ∧ ∀ x, B x → x ≠ unitOf ring) :
    let a := drawn u y ring count z c
    Next B c a.2 k ∧ Fresh a.2.plan a.1.val u y ∧ a.2.plan.regions.val = grown c u y ring count ∧
      node a.2.plan a.1.val = drawnNode c u y ring count z := next_drawnAs h u y ring count _ _ z hu
theorem next_apart (h : Space c (k + 1)) (u ring count slot copy unit z) (hu : u ≠ .Blind ∨ ∀ x, B x → x ≠ unit)
    (hc : ∀ {ok}, Lay ok c.plan → ∀ i ∈ copy, i.val < c.plan.regions.val.length ∧ Twin (apartRegionAs u ring count slot copy unit) (region c.plan i.val) ∧
      ∀ r < c.plan.regions.val.length, (region c.plan r).copy = some i → (region c.plan r).slot ≠ slot) :
    let a := apartAs u ring count slot copy unit z c
    Next B c a.2 k ∧ a.2.plan.regions.val.length = c.plan.regions.val.length + 1 ∧
      region a.2.plan c.plan.regions.val.length = apartRegionAs u ring count slot copy unit ∧
      (∀ r < c.plan.regions.val.length, region a.2.plan r = region c.plan r) ∧ ∀ i ∈ copy, Starts a.2.plan a.1 i := by
  have e : (apartAs u ring count slot copy unit z c).2.plan.regions.val = _ := snoc_val _ (by have := h.2.2.1; omega)
  have l : (apartAs u ring count slot copy unit z c).2.plan.regions.val.length = c.plan.regions.val.length + 1 := by rw [e]; simp
  have new : region (apartAs u ring count slot copy unit z c).2.plan c.plan.regions.val.length = apartRegionAs u ring count slot copy unit := by
    unfold region; rw [e, get_snoc]; rfl
  have old : ∀ r < c.plan.regions.val.length, region (apartAs u ring count slot copy unit z c).2.plan r = region c.plan r := fun r hr => by
    unfold region; rw [e]; exact prefix_get (List.prefix_append ..) hr
  obtain ⟨n1, n2, -, n4⟩ := node_snoc (c' := (apartAs u ring count slot copy unit z c).2) h (apartAs_nodes ..)
  have sv : (word c.plan.regions.val.length).val = c.plan.regions.val.length := word_val (by have := h.2.2.1; omega)
  refine ⟨next_wire h _ (apartAs_nodes ..) rfl rfl rfl rfl rfl (by omega) (fun r hr => by rw [old r hr]; exact .refl _) fun _ => ?_, l, new, old,
    fun i hi => ?_⟩
  · dsimp only
    unfold Copied
    rw [new]
    refine ⟨fun p i hi => ?_, fun x b o => ((hu.resolve_left (not_not.2 o)) x b).symm⟩
    obtain ⟨a, b, d⟩ := hc p i hi
    exact ⟨a, by rw [old _ a]; exact b, fun r hr => by rw [old r hr]; exact d r hr⟩
  · unfold Starts
    rw [apartAs_fst, n4]
    exact ⟨by omega, _, by rw [n2]; rfl, by omega, by rw [sv, new]; exact hi⟩
theorem next_step {b : Program} (hb : Next B b c (k + 1)) (s : Step) (h1 : ∀ a ∈ s.mask, Fresh c.plan a.val .Mask (famOf s)) :
    Next B b (addStep s c).2 k := by
  have h := hb.room
  have e : (addStep s c).2.plan.steps.val = c.plan.steps.val ++ [s] := snoc_val _ (by have := h.2.1; omega)
  have o : Over c.plan (addStep s c).2.plan := ⟨⟨le_rfl, fun _ _ => rfl⟩, ⟨le_rfl, fun _ _ => .refl _⟩, e ▸ List.prefix_append ..⟩
  refine hb.trans ⟨?_, o, rfl, rfl, fun p => p.grow o (fun r u v => absurd v (not_lt.2 u)) (fun t ht => ?_) (fun _ a => .inl a) rfl, fun _ _ => id⟩
  · unfold Space at *
    rw [e]; simp only [addStep_nodes, addStep_regions, addStep_folds, List.length_append, List.length_singleton]; omega
  · rw [e] at ht
    exact (List.mem_append.1 ht).imp id fun a => by rw [List.mem_singleton.1 a]; exact fun x hx => .inl (h1 x hx)
theorem next_told (h : Space c (k + 1)) (s : Step) (e : s.mask = none) : Next B c (told s c).2 k := by
  rw [told_eq]
  exact next_step (c := (addShown s.ring s.count s.round false c).2) (Next.refl h).same _ fun a ha => by rw [show _ = none from e] at ha; cases ha
theorem next_masked (h : Space c (k + 3)) (s : Step) (y U) (e : y = famOf s) : Next B c (masked s y U c).2 k := by
  obtain ⟨a, a1, -⟩ := next_drawn (B := B) (k := k + 2) h .Mask y s.ring s.count false (.inl nofun)
  rw [masked_eq]
  dsimp only
  generalize drawn .Mask y s.ring s.count false c = x at *
  have b := next_node (B := B) (c := (addShown s.ring s.count s.round false x.2).2) (k := k + 1) a.room
    ⟨s.ring, s.count, s.round, U, false, slotOf c s.ring, false, .Shown⟩
  refine next_step ((a.same (c'' := (addShown s.ring s.count s.round false x.2).2)).trans b) _ ?_
  rintro _ ⟨⟩
  exact e ▸ Fresh.wider b.wider a1
theorem next_opened (h : Space c (k + 1)) (f U after rule) : Next B c (opened f U after rule c).2 k :=
  (((Next.refl h).same (c'' := need c (Sendable c .Open f U after))).trans (next_told (c := need c _) h (sends c .Open f U after) rfl)).same
theorem next_listed (h : Space c (k + 3)) (j ring count round) : Next B c (listed' j ring count round c).2 k := next_masked h _ _ _ rfl
theorem next_input (h : Space c (k + 3)) (j ring count round) : Next B c (input j ring count round c).2 k :=
  ((Next.refl h).same (c'' := need c (ring = .Bit ∨ ring = .Residue))).trans (next_listed (c := need c _) h ..)
theorem next_loop {α β : Type} (f : α → Makes β) (j : ℕ) (hf : ∀ a c k, Space c (k + j) → Next B c (f a c).2 k)
    (l : List α) (h : Space c (k + j * l.length)) : Next B c (l.mapM f c).2 k := by
  induction l generalizing c with
  | nil => exact .refl (h.mono (by omega))
  | cons a l ih =>
    have x := hf a c (k + j * l.length) (h.mono (by simp [Nat.mul_succ]; omega))
    rw [List.mapM_cons]
    exact x.trans (ih x.room)
/-- Copies of the last region in the slots from 1 to m. -/
theorem next_copies (u ring count unit z) (i : Usize) {m : ℕ} (hm : m ≤ 16) (g : ℕ → Option Usize) (hg : ∀ s, 0 < s → g s = some i)
    (h : Space c (k + 16)) (hu : u ≠ .Blind ∨ ∀ x, B x → x ≠ unit) (hi : i.val + 1 = c.plan.regions.val.length)
    (H : ∀ s : Usize, s.val ≠ 0 → Twin (apartRegionAs u ring count s (some i) unit) (region c.plan i.val)) :
    let a := (List.range' 1 m).mapM (m := Makes) (fun s => apartAs u ring count (word s) (g s) unit z) c
    Next B c a.2 k ∧ a.1.length = m ∧ ∀ w ∈ a.1, Starts a.2.plan w i := by
  obtain ⟨⟨b1, b2, -⟩, b3⟩ := mapM_inv (fun s => apartAs u ring count (word s) (g s) unit z) (List.range' 1 m)
    (fun j l d => Next B c d (k + 16 - j) ∧ (∀ w ∈ l, Starts d.plan w i) ∧ region d.plan i.val = region c.plan i.val ∧
      ∀ r, i.val < r → r < d.plan.regions.val.length → (region d.plan r).slot.val ≤ j) c
    ⟨.refl h, nofun, rfl, fun r a b => by omega⟩ fun j hj l d hl ⟨k1, k2, k3, k4⟩ => by
      have hj : j < m := by simpa using hj
      have le := k1.wider.regions.1
      rw [List.getElem_range', hg _ (by omega)]
      have sv : (word (1 + 1 * j)).val = j + 1 := by rw [word_val (by omega)]; omega
      obtain ⟨m1, m2, m3, m4, m5⟩ := next_apart (B := B) (k := k + 16 - (j + 1)) (k1.room.mono (by omega)) u ring count (word (1 + 1 * j)) (some i) unit z hu
        fun p => by
          rintro _ ⟨⟩
          refine ⟨by omega, k3 ▸ H _ (by omega), fun r hr e o => ?_⟩
          have := k4 r (p.copies r hr i e).1 hr
          rw [o] at this; omega
      refine ⟨k1.trans m1, fun w hw => (List.mem_append.1 hw).elim (fun a => (k2 w a).wider m1.wider) fun a => ?_, (m4 _ (by omega)).trans k3,
        fun r a b => ?_⟩
      · rw [List.mem_singleton.1 a]; exact m5 i rfl
      · by_cases o : r < d.plan.regions.val.length
        · rw [m4 r o]; exact (k4 r a o).trans (Nat.le_succ _)
        · obtain rfl : r = d.plan.regions.val.length := by omega
          rw [m3]; exact sv.le
  rw [List.length_range'] at b1 b3
  exact ⟨b1.mono (by omega), b3, b2⟩

end Refine.SeedEngine.Batch.Build.Laid

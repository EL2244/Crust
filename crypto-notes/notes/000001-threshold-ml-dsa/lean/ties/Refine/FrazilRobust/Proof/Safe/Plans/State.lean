import Refine.FrazilRobust.Proof.Safe.Plans.Base
/-! # What holds of a batch between two calls -/
noncomputable section
namespace Refine.RobustPlans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region Line)
open Refine.SeedEngine.Batch.Build (word vec snoc most card)
open Refine.SeedEngineFirm (span)
open Refine.SeedEngineFirm.Builder (Built May Call)
variable {c c' c'' : Program} {n m : ℕ} {U : U32} {P P' : Plan}

/-- The wires that read w modulo 2. No row reads w but its opened square. -/
def lows (P : Plan) (w : Wire) : ℕ := (P.nodes.val.filter (·.op = .Low w)).length
def Square (L : Line) : Prop := L.public.isSome ∧ ∃ x, L.form.products.val = [(x, x)] ∧ L.form.linear = some x ∧ L.form.star = none
def Squared (P : Plan) (w : Wire) : Prop := ∀ L ∈ P.lines.val, w.val ∈ reads L.form → Square L
/-- A wire modulo 2^n that the caller does not give, and one that no wire reads modulo 2 yet. -/
def Own (P : Plan) (w : ℕ) : Prop := w < P.nodes.val.length ∧ Build.Binary (node P w).ring ∧ (node P w).op ≠ .Given
def Fresh (P : Plan) (w : Wire) : Prop := Own P w.val ∧ lows P w = 0 ∧ Squared P w
/-- The lanes of all places on bits, with room for their last bytes, and those of all other places. -/
def bitsOf (l : List Step) : ℕ := (l.map fun s => if s.ring = .Bit then s.count.val + 8 else 0).sum
def wideOf (l : List Step) : ℕ := (l.map fun s => if s.ring = .Bit then 0 else s.count.val).sum
def weight (L : Line) : ℕ := (L.count.val + 1) * (L.form.products.val.length + 1)
/-- Each public vector is a reply. -/
def Replies (P : Plan) : Prop := ∀ u < P.publics.val.length, ∃ s ∈ P.steps.val, s.public.map (·.val) = some u
structure NodeOk (P : Plan) (x : Node) : Prop where
  plain : x.sealed = false ∧ x.ready.val ≤ top P
  ring : x.ring = .Bit ∨ ∃ m, x.ring = .Z m ∧ m.val ≤ 22
  given : x.op = .Given → x.ring = .Z 22#usize ∧ x.known.val = 0
  low : ∀ a, x.op = .Low a → a.val < P.nodes.val.length ∧ ∃ G i, (node P a.val).op = .Drawn G i
  numbers : ∀ r a m, x.op = .Drawn r a → x.ring = .Z m → r.val < P.regions.val.length ∧ ∃ b, (region P r.val).unit = .Number b
structure StepIs (sp : ℕ) (s : Step) : Prop where
  round : s.round.val ≤ 180
  kind : (s.kind = .Kept ∨ s.kind = .Open ∨ ∃ j, s.kind = .Note j) ∧ s.also.val = []
  ring : s.ring = .Bit ∨ ∃ m, s.ring = .Z m ∧ m.val ≤ 22 ∧ s.kind = .Open ∧ s.parts.val = []
  packed : ∀ k ∈ s.packed, k.val < sp
def Masked (P : Plan) (s : Step) : Prop := ∀ a ∈ s.mask, a.val < P.nodes.val.length ∧
  ∀ w, (node P a.val).op = .Low w → Own P w.val ∧ lows P w = 1 ∧ Squared P w
structure LineOk (P : Plan) (L : Line) : Prop where
  form : formWires L.form ≠ [] ∧ L.form.star = none ∧ L.dot = none ∧ L.parts.val = []
  slot : ∃ s, L.slot = some s ∧ s.val < P.terms.slots.val ∧ ∀ w ∈ formWires L.form, IsWire P w L.ring L.count.val ∧ (node P w).slot = s
  place : (L.wire.isSome ∨ L.public.isSome) ∧ (∀ w ∈ L.wire, w.val < P.nodes.val.length) ∧ ∀ u ∈ L.public, u.val < P.publics.val.length
/-- A firm batch among U, before its check. -/
def Mode (c : Program) (U : U32) : Prop := (c.plan.parties.preparers = U ∧ U.val ≠ 0 ∧ 2 * c.plan.terms.f.val < card U) ∧ c.follows = true ∧
  SeedEngineFirm.tallies c.plan = [] ∧ c.plan.checks.val = [] ∧ c.plan.run = false
/-- The program is built, at a size of n at most, and breaks no rule so far. -/
structure St (U : U32) (c : Program) (n : ℕ) : Prop where
  built : ∃ k ≤ n, Built c k
  ok : c.refused = false ∧ Mode c U ∧ Zoned c ∧ c.slot.val < c.plan.terms.slots.val
  sizes : (c.plan.nodes.val.map (·.count.val + 1)).sum ≤ n ∧ c.plan.steps.val.length ≤ n ∧ c.plan.publics.val.length ≤ n ∧
    c.plan.regions.val.length ≤ n ∧ (c.plan.lines.val.map weight).sum ≤ n
  nodes : ∀ x ∈ c.plan.nodes.val, NodeOk c.plan x
  steps : ∀ s ∈ c.plan.steps.val, StepIs (span c.plan) s ∧ Masked c.plan s
  lines : ∀ L ∈ c.plan.lines.val, LineOk c.plan L
  publics : (∀ u ∈ c.plan.publics.val, u.ready.val ≤ top c.plan) ∧ Replies c.plan
/-- c' goes on from c in its slot, reads modulo 2 no wire of c but those in J, and has a lanes more on bits and w more on numbers at most. -/
structure Go (J : Wire → Prop) (a w : ℕ) (c c' : Program) : Prop where
  grows : Grows c.plan c'.plan
  same : shell c' = shell c ∧ c'.slot = c.slot
  has : ∀ w, Build.Has c w → Build.Has c' w
  squared : ∀ w, Own c.plan w.val → Squared c.plan w → Squared c'.plan w
  lows : ∀ w, w.val < c.plan.nodes.val.length → ¬ J w → lows c'.plan w = lows c.plan w
  lines : c.plan.lines.val ≠ [] → c'.plan.lines.val ≠ []
  loads : bitsOf c'.plan.steps.val ≤ bitsOf c.plan.steps.val + a ∧ wideOf c'.plan.steps.val ≤ wideOf c.plan.steps.val + w
abbrev Still := Go fun _ => False

theorem length_le_sum {α : Type} {l : List α} {f : α → ℕ} (h : ∀ x, 1 ≤ f x) : l.length ≤ (l.map f).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => have := h a; simp; omega
theorem St.lengths (h : St U c n) : c.plan.nodes.val.length ≤ n ∧ c.plan.lines.val.length ≤ n :=
  ⟨(length_le_sum fun _ => Nat.le_add_left ..).trans h.sizes.1, (length_le_sum fun _ => Nat.mul_pos (by omega) (by omega)).trans h.sizes.2.2.2.2⟩
theorem St.short (h : St U c n) (hn : n < 2 ^ 31) : Short c := by have := h.lengths; have := h.sizes; unfold Short; omega
theorem St.mono (h : St U c n) (e : n ≤ m) : St U c m :=
  ⟨let ⟨k, a, b⟩ := h.built; ⟨k, a.trans e, b⟩, h.ok, by have := h.sizes; omega, h.nodes, h.steps, h.lines, h.publics⟩
theorem St.top (h : St U c n) : top c.plan ≤ 180 := most_map fun s m => (h.steps s m).1.round
theorem St.node (h : St U c n) {w} (hw : w < c.plan.nodes.val.length) : NodeOk c.plan (node c.plan w) := h.nodes _ (bang_mem hw)
theorem St.ready (h : St U c n) {w} (hw : w < c.plan.nodes.val.length) : (Batch.node c.plan w).ready.val ≤ 180 := (h.node hw).plain.2.trans h.top
theorem St.has (h : St U c n) {w} (hw : Build.Has c w) : SeedEngineFirm.Builder.Has c w :=
  ⟨⟨⟨hw, fun s m => by simp [(h.steps s m).1.kind.2], by simp [h.ok.2.1.2.2.2.1]⟩, by simp [h.ok.2.1.2.2.1]⟩, fun k e => by
    rcases (h.node hw.1).ring with r | ⟨_, r, -⟩ <;> rw [r] at e <;> cases e⟩
theorem St.may (h : St U c n) {x : Call} {K} (ok : x.Ok c) (hk : x.cost c ≤ K) (hn : n + K < 2 ^ 31) : May c x :=
  let ⟨k, a, b⟩ := h.built; ⟨k, b, ok, by omega⟩
theorem Mode.same (h : Mode c U) (e : shell c' = shell c) : Mode c' U := (e ▸ h : Mode (shell c') U)
theorem terms_eq (e : shell c' = shell c) : c'.plan.terms = c.plan.terms := congrArg (·.plan.terms) e
theorem span_eq (e : shell c' = shell c) : span c'.plan = span c.plan := congrArg (span ·.plan) e
theorem Grows.own (g : Grows P P') {w} (h : Own P w) : Own P' w := by
  obtain ⟨a, b⟩ := g.node w h.1
  exact ⟨a, by rw [b]; exact h.2.1, by rw [b]; exact h.2.2⟩
theorem LineOk.grows {L} (h : LineOk P L) (g : Grows P P') (e : P'.terms = P.terms) : LineOk P' L :=
  ⟨h.form, let ⟨s, a, b, d⟩ := h.slot; ⟨s, a, e ▸ b, fun w m => ⟨g.isWire (d w m).1, (g.slot (d w m).1.1).trans (d w m).2⟩⟩,
    h.place.1, fun w m => (h.place.2.1 w m).trans_le g.le, fun u m => (g.shown (h.place.2.2 u m)).1⟩
theorem LineOk.reads {L} (h : LineOk P L) {w} (m : w ∈ reads L.form) : w < P.nodes.val.length := by
  obtain ⟨s, -, -, d⟩ := h.slot
  exact (d w (by simpa [Batch.reads, starWires, h.form.2.1] using m)).1.1
section
variable {J J' : Wire → Prop} {a w a' w' : ℕ}
theorem Go.refl (J) (c : Program) : Go J 0 0 c c := ⟨.refl _, ⟨rfl, rfl⟩, fun _ h => h, fun _ _ h => h, fun _ _ _ => rfl, id, le_rfl, le_rfl⟩
theorem Go.trans (x : Go J a w c c') (y : Go J a' w' c' c'') : Go J (a + a') (w + w') c c'' :=
  ⟨x.grows.trans y.grows, ⟨y.same.1.trans x.same.1, y.same.2.trans x.same.2⟩, fun w h => y.has w (x.has w h),
    fun w o h => y.squared w (x.grows.own o) (x.squared w o h), fun w o j => (y.lows w (o.trans_le x.grows.le) j).trans (x.lows w o j),
    fun h => y.lines (x.lines h), by have := x.loads; have := y.loads; omega⟩
theorem Go.weaken (x : Go J a w c c') (h : ∀ w : Wire, w.val < c.plan.nodes.val.length → J w → J' w) (ha : a ≤ a') (hw : w ≤ w') : Go J' a' w' c c' :=
  ⟨x.grows, x.same, x.has, x.squared, fun w o j => x.lows w o fun t => j (h w o t), x.lines, by have := x.loads; omega⟩
theorem Go.fresh {v} (x : Go J a w c c') (h : Fresh c.plan v) (j : ¬ J v) : Fresh c'.plan v :=
  ⟨x.grows.own h.1, (x.lows v h.1.1 j).trans h.2.1, x.squared v h.1 h.2.2⟩
end

/-- One call. A new wire may read j modulo 2, and a new place may take it as its mask, if j is fresh. -/
theorem St.next (h : St U c n) {x : Call} {K ns us ss ls} (j : Option Wire) (ok : x.Ok c) (hk : x.cost c ≤ K) (hn : n + K < 2 ^ 31)
    (e : x.next c = c') (A : Adds c c' ns us ss ls) (fine : c'.refused = false)
    (sizes : (ns.map (·.count.val + 1)).sum ≤ K ∧ ss.length ≤ K ∧ us.length ≤ K ∧ 1 ≤ K ∧ (ls.map weight).sum ≤ K)
    (nodes : ∀ y ∈ ns, NodeOk c'.plan y) (low : ∀ w, (ns.filter (·.op = .Low w)).length = if j = some w then 1 else 0)
    (fresh : ∀ w ∈ j, lows c.plan w = 0)
    (steps : ∀ s ∈ ss, StepIs (span c.plan) s ∧ ∀ a ∈ s.mask, c.plan.nodes.val.length ≤ a.val ∧ a.val < c'.plan.nodes.val.length ∧
      ∀ w, (Batch.node c'.plan a.val).op = .Low w → j = some w ∧ Fresh c.plan w)
    (lines : ∀ L ∈ ls, LineOk c'.plan L ∧ ∀ w ∈ reads L.form, Own c.plan w → Square L)
    (publics : (∀ u ∈ us, u.ready.val ≤ RobustPlans.top c'.plan) ∧ ∀ i < us.length, ∃ s ∈ ss, s.public.map (·.val) = some (c.plan.publics.val.length + i)) :
    St U c' (n + K) ∧ Go (j = some ·) (bitsOf ss) (wideOf ss) c c' := by
  have g := A.grows
  have sq (w : Wire) (o : Own c.plan w.val) (t : Squared c.plan w) : Squared c'.plan w := fun L hL r => by
    rw [A.lines] at hL
    exact (List.mem_append.1 hL).elim (fun m => t L m r) fun m => (lines L m).2 _ r o
  have lw (w : Wire) : lows c'.plan w = lows c.plan w + if j = some w then 1 else 0 := by simp [lows, A.nodes, low]
  obtain ⟨k, a, b⟩ := h.built
  have s := h.sizes; have r := A.units.1.1
  refine ⟨⟨⟨n + K, le_rfl, e ▸ .call x b ok (by omega) hn⟩,
    ⟨fine, h.ok.2.1.same A.same.1, A.units.2 h.ok.2.2.1, by rw [A.same.2, terms_eq A.same.1]; exact h.ok.2.2.2⟩,
    by simp only [A.nodes, A.steps, A.publics, A.lines, List.map_append, List.sum_append, List.length_append]; omega,
    fun y m => ?_, fun y m => ?_, fun L m => ?_, fun u m => ?_, fun u hu => ?_⟩,
    g, A.same, fun w t => ⟨t.1.trans_le g.le, fun y m o q => ?_⟩, sq, fun w _ t => by rw [lw, if_neg t]; rfl, fun t => by simp [A.lines, t],
    by simp [A.steps, bitsOf, wideOf]⟩
  · rw [A.nodes] at m
    refine (List.mem_append.1 m).elim (fun m => ?_) (nodes y)
    have o := h.nodes y m
    exact ⟨⟨o.plain.1, o.plain.2.trans g.top⟩, o.ring, o.given, fun a e => let ⟨p, q⟩ := o.low a e; ⟨p.trans_le g.le, g.op p ▸ q⟩,
      fun r a m e e' => let ⟨p, b, q⟩ := o.numbers r a m e e'; ⟨(A.units.1.2 _ p).1, b, (A.units.1.2 _ p).2.2.trans q⟩⟩
  · rw [A.steps] at m
    rw [span_eq A.same.1]
    rcases List.mem_append.1 m with m | m
    · refine ⟨(h.steps y m).1, fun a ha => ?_⟩
      obtain ⟨p, q⟩ := (h.steps y m).2 a ha
      refine ⟨p.trans_le g.le, fun w e => ?_⟩
      obtain ⟨o, l, t⟩ := q w (g.op p ▸ e)
      exact ⟨g.own o, by rw [lw, if_neg fun c => by have := fresh w c; omega]; exact l, sq w o t⟩
    · refine ⟨(steps y m).1, fun a ha => ⟨((steps y m).2 a ha).2.1, fun w e => ?_⟩⟩
      obtain ⟨e, f⟩ := ((steps y m).2 a ha).2.2 w e
      exact ⟨g.own f.1, by rw [lw, if_pos e, f.2.1], sq w f.1 f.2.2⟩
  · rw [A.lines] at m
    exact (List.mem_append.1 m).elim (fun m => (h.lines L m).grows g (terms_eq A.same.1)) fun m => (lines L m).1
  · rw [A.publics] at m
    exact (List.mem_append.1 m).elim (fun m => (h.publics.1 u m).trans g.top) (publics.1 u)
  · by_cases q : u < c.plan.publics.val.length
    · exact (h.publics.2 u q).imp fun s t => ⟨g.steps.subset t.1, t.2⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 q)
      exact (publics.2 i (by simpa [A.publics] using hu)).imp fun s t => ⟨by simp [A.steps, t.1], t.2⟩
  · rw [A.steps] at m
    rcases List.mem_append.1 m with m | m
    · exact t.2 y m o q
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 q
      have := ((steps y m).2 a ha).1; have := t.1; omega

/-- A wire of the present slot, with its ring, count and round. -/
def Live (c : Program) (w : Wire) (ring : Ring) (k r : ℕ) : Prop :=
  Build.Has c w.val ∧ IsWire c.plan w.val ring k ∧ (node c.plan w.val).ready.val = r ∧ (node c.plan w.val).slot = c.slot
theorem Go.live {J a b w ring k r} (g : Go J a b c c') (h : Live c w ring k r) : Live c' w ring k r :=
  ⟨g.has _ h.1, g.grows.isWire h.2.1, by rw [g.grows.ready h.1.1]; exact h.2.2.1, by rw [g.grows.slot h.1.1, g.same.2]; exact h.2.2.2⟩
/-- The last of the new wires. -/
theorem Adds.last (h : St U c n) (hn : n + 4 < 2 ^ 31) {t x us ss ls} (A : Adds c c' (t ++ [x]) us ss ls) (ht : t.length ≤ 2)
    (hs : ∀ s ∈ ss, ∀ a ∈ s.mask, a.val < c.plan.nodes.val.length + t.length) (sl : x.slot = c.slot) : let w := word (c.plan.nodes.val.length + t.length)
    Live c' w x.ring x.count.val x.ready.val ∧ node c'.plan w.val = x := by
  have := h.lengths
  intro w
  have e : w.val = c.plan.nodes.val.length + t.length := wval (by omega)
  have v : node c'.plan w.val = x := by rw [e, A.new (by simp)]; simp
  have l : w.val < c'.plan.nodes.val.length := by simp [e, A.nodes]
  refine ⟨⟨⟨l, fun s m _ q => ?_⟩, ⟨l, by rw [v], by rw [v]⟩, by rw [v], by rw [v, sl, A.same.2]⟩, v⟩
  obtain ⟨a, ha, q⟩ := Option.map_eq_some_iff.1 q
  rw [A.steps] at m
  rcases List.mem_append.1 m with m | m
  · have := ((h.steps s m).2 a ha).1; omega
  · have := hs s m a ha; omega
/-- A reply of this ring and count, which is in after round r. -/
def Told (P : Plan) (u : Public) (ring : Ring) (k r : ℕ) : Prop := IsShown P u.val ring k ∧ (shown P u.val).ready.val ≤ r
theorem Grows.told {u ring k r} (g : Grows P P') (h : Told P u ring k r) : Told P' u ring k r := ⟨g.isShown h.1, (g.shown h.1.1).2 ▸ h.2⟩
theorem Adds.told {ns ss ls y} (A : Adds c c' ns [y] ss ls) (hp : c.plan.publics.val.length < 2 ^ 31) (g : y.given = false) :
    let u := word c.plan.publics.val.length; IsShown c'.plan u.val y.ring y.count.val ∧ shown c'.plan u.val = y := by
  have v : (word c.plan.publics.val.length).val = _ := wval (by omega)
  have a : shown c'.plan c.plan.publics.val.length = y := by simp [shown, A.publics]
  simp only [v, a]
  exact ⟨⟨by simp [A.publics], by rw [a], by rw [a], by simp [IsPicks, a, g]⟩, trivial⟩
/-- A source of the caller. -/
def Sourced (P : Plan) (w : Wire) : Prop := w.val < P.nodes.val.length ∧
  ∃ r a, (node P w.val).op = .Drawn r a ∧ r.val < P.regions.val.length ∧ (region P r.val).stream = .Source
theorem Grows.sourced {w} (g : Grows P P') (h : Sourced P w) : Sourced P' w := by
  obtain ⟨a, r, i, b, d, e⟩ := h
  exact ⟨(g.node _ a).1, r, i, (g.op a).trans b, (g.region _ d).1, (g.region _ d).2.trans e⟩

end Refine.RobustPlans

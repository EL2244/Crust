import Refine.SeedEngineFirm.Proof.BuiltRules.Base
import Refine.SeedEngineFirm.Proof.Builder.Sizes
/-! # The lines that places add -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Tidy
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Build (word vec snoc need told bare addNode addShown addStep Makes word_val vec_val snoc_val vec_nil need_refused)
open Full (Firm Unturned plainUse gives mem_get get_left get_right prefix_get addRow addNodes drawnIn apart maskedIn maskedStep toldStep
  mem_vec lone slotOf)
open Build (wire head Panel card)
variable {c d e : Program} {m k : ℕ} {L : List Line} {l : Line}

/-- The line names wires and a reply that exist. -/
def Inside (P : Plan) (L : Line) : Prop := (∀ w ∈ rowWires L, w < P.nodes.val.length) ∧ ∀ u ∈ L.public, u.val < P.publics.val.length
def Claimed (P : Plan) (L : Line) : Prop := IsClaim L ∧ L.dot = none ∧ L.parts.val = [] ∧ ∃ s ∈ L.slot, ∀ w ∈ formWires L.form, At P s w
def Kinded (P : Plan) (L : Line) : Prop := Claimed P L ∨ RowOf P L ∨ LateRow P L ∨ IsCopy P L
/-- Each line has its kind, and no two lines of a batch share a wire or a reply. -/
def Rows (c : Program) : Prop := c.refused = false → (∀ L ∈ c.plan.lines.val, Inside c.plan L ∧ Kinded c.plan L) ∧
  (c.plan.run = false → (c.plan.lines.val.filterMap (·.wire)).Nodup ∧ (c.plan.lines.val.filterMap (·.public)).Nodup)
def New (c : Program) (L : Line) : Prop := (∀ w ∈ L.wire, c.plan.nodes.val.length ≤ w.val) ∧ ∀ u ∈ L.public, c.plan.publics.val.length ≤ u.val
theorem Inside.up (x : Inside c.plan l) (a : Up c d) : Inside d.plan l :=
  ⟨fun w hw => (x.1 w hw).trans_le a.nodes.1, fun u hu => (x.2 u hu).trans_le a.publics.length_le⟩
theorem rowOf_up (x : RowOf c.plan l) (a : Up c d) : RowOf d.plan l := let ⟨s, h, y⟩ := x; ⟨s, a.steps.subset h, y⟩
theorem Kinded.up (x : Kinded c.plan l) (i : IsCopy c.plan l → Inside c.plan l) (a : Up c d) : Kinded d.plan l := by
  rcases x with ⟨x1, x2, x3, s, x4, x5⟩ | x | ⟨s, h, t, h', y⟩ | x
  · exact .inl ⟨x1, x2, x3, s, x4, fun w hw => (x5 w hw).up a⟩
  · exact .inr (.inl (rowOf_up x a))
  · exact .inr (.inr (.inl ⟨s, a.steps.subset h, t, a.steps.subset h', y⟩))
  · exact .inr (.inr (.inr ⟨a.run.2.2 x.1, x.2.1, fun w hw => (a.nodes.2 w ((i x).1 w hw)).1.trans (x.2.2.1 w hw),
      fun u hu => a.shown ((i x).2 u hu) ▸ x.2.2.2 u hu⟩))
theorem New.down (x : New d l) (a : Up c d) : New c l :=
  ⟨fun w hw => a.nodes.1.trans (x.1 w hw), fun u hu => a.publics.length_le.trans (x.2 u hu)⟩
theorem nodup_new {f : Line → Option Usize} {a b : List Line} {n : ℕ} (h : (a.filterMap f).Nodup) (h1 : ∀ l ∈ a, ∀ w ∈ f l, w.val < n)
    (h2 : b.length ≤ 1) (h3 : ∀ l ∈ b, ∀ w ∈ f l, n ≤ w.val) : ((a ++ b).filterMap f).Nodup := by
  rw [List.filterMap_append]
  refine List.nodup_append.2 ⟨h, ?_, fun x hx y hy o => ?_⟩
  · have := (List.length_filterMap_le f b).trans h2
    generalize b.filterMap f = z at this
    rcases z with _ | ⟨_, _ | _⟩ <;> simp at this ⊢
  · obtain ⟨p, hp, x1⟩ := List.mem_filterMap.1 hx
    obtain ⟨q, hq, y1⟩ := List.mem_filterMap.1 hy
    have := h1 p hp x x1; have := h3 q hq y y1
    subst o; omega
/-- What the new lines L of d have to meet. -/
def Fresh (c d : Program) (L : List Line) : Prop := d.refused = false → (∀ l ∈ L, Kinded d.plan l) ∧
  (c.plan.run = false → L.length ≤ 1 ∧ ∀ l ∈ L, New c l)
theorem Neat.rows (a : Neat c d m L) (h : Fresh c d L) (i : d.refused = false → ∀ l ∈ L, Inside d.plan l) (r : Rows c) : Rows d := fun ok => by
  obtain ⟨r1, r2⟩ := r (a.up.refused ok)
  obtain ⟨h1, h2⟩ := h ok
  rw [a.lines, a.up.run.1]
  refine ⟨fun l hl => (List.mem_append.1 hl).elim (fun y => ⟨(r1 l y).1.up a.up, (r1 l y).2.up (fun _ => (r1 l y).1) a.up⟩)
    fun y => ⟨i ok l y, h1 l y⟩, fun z => ⟨nodup_new (r2 z).1 (fun l hl w hw => (r1 l hl).1.1 _ ?_) (h2 z).1 fun l hl => ((h2 z).2 l hl).1,
      nodup_new (r2 z).2 (fun l hl => (r1 l hl).1.2) (h2 z).1 fun l hl => ((h2 z).2 l hl).2⟩⟩
  simp [rowWires, nats, show l.wire = some w from hw]
theorem fresh_nil : Fresh c d [] := fun _ => by simp
/-- A call from c to d. -/
def Called (c d : Program) : Prop := ∃ m L, Neat c d m L ∧ Fresh c d L
theorem Neat.called (a : Neat c d m []) : Called c d := ⟨_, _, a, fresh_nil⟩
/-- One new line, which is the row of a place. -/
structure Row (c d : Program) (m : ℕ) (l : Line) : Prop where
  neat : Neat c d m [l]
  row : RowOf d.plan l
  new : New c l
theorem Row.fresh (a : Row c d m l) : Fresh c d [l] := fun _ => by simpa using ⟨.inr (.inl a.row), fun _ => a.new⟩
theorem Row.called (a : Row c d m l) : Called c d := ⟨_, _, a.neat, a.fresh⟩
theorem Row.then (a : Row c d m l) (b : Neat d e k []) : Row c e k l := ⟨a.neat.then b, rowOf_up a.row b.up, a.new⟩
theorem Row.packed (a : Row c d m l) (on : Bool) : Row c { d with packs := on } m l := a.then (Neat.refl a.neat.few).same

namespace Neat
variable (a : Neat c d m [])
include a
theorem keptRow {s : Step} {f : Form} (also : U32) (hk : s.kind = .Kept ∧ s.form = some f ∧ s.inner = none) (hc : Copies d also)
    (hS : d.refused = false → FormAt d.plan s ∧ (s.form.isSome → slotOf d s.ring = s.slot)) (hm : m + 240 < 2 ^ 32) {o}
    (ho : o = (maskedStep d s also).out) (rule nm) : let x := (Full.maskedIn s .All 0#u32 also d).2
    let l : Line := ⟨s.ring, s.count, f, o, none, some s.slot, rule, s.dot, s.parts, nm⟩
    Row c (Full.addRow l x) (m + 240) l ∧ maskedStep d s also ∈ x.plan.steps.val := by
  obtain ⟨b1, b2, -⟩ := a.maskedIn s .All 0#u32 also hc hS (by omega)
  have := a.few.1; have := Batch.Proof.listed_le also.val; have := a.up.nodes.1
  have mem : maskedStep d s also ∈ (Full.maskedIn s .All 0#u32 also d).2.plan.steps.val := by simp [b2]
  refine ⟨⟨b1.addRow _ (by omega), ⟨_, mem, hk.2.1, rfl, rfl, hk.2.2, rfl, rfl, rfl, .inl ⟨hk.1, ho, rfl⟩⟩, ?_, nofun⟩, mem⟩
  subst ho
  rintro _ ⟨⟩
  rw [word_val (by omega)]; omega
theorem openRow {s : Step} {f : Form} (hk : s.kind = .Open ∧ s.form = some f ∧ s.inner = none)
    (hs : s.mask = none ∧ s.out = none ∧ s.also.val = []) (hS : d.refused = false → FormAt d.plan s) (hm : m + 120 < 2 ^ 32) (rule nm) :
    let l : Line := ⟨s.ring, s.count, f, none, some (Build.told s d).1.2, some s.slot, rule, s.dot, s.parts, nm⟩
    Row c (Full.addRow l (Build.told s d).2) (m + 120) l := by
  obtain ⟨b1, b2⟩ := a.told s hs hS (by omega)
  have := a.few.2.2.1; have := a.up.publics.length_le
  refine ⟨b1.addRow _ (by omega), ⟨toldStep d s, by show _ ∈ (Build.told s d).2.plan.steps.val; rw [b2]; simp, hk.2.1, rfl, rfl, hk.2.2, rfl, rfl, rfl,
    .inr ⟨hk.1, rfl, rfl⟩⟩, nofun, ?_⟩
  rintro _ ⟨⟩
  show _ ≤ (word d.plan.publics.val.length).val
  rw [word_val (by omega)]; omega
end Neat

/-! ## Forms and dots -/
theorem decoded_of {P : Plan} {s : Step} {p : Prop} (h : (if p then 2 else 1) * P.terms.f.val < card s.senders) :
    (if p then 2 else 1) * P.terms.f.val ≤ Honest.decoded P s := by
  unfold Honest.decoded card at *
  split_ifs at * <;> omega
/-- The wires of a form exist, and a star lies in the slot of the others. -/
def Present (d : Program) (f : Form) : Prop := (∀ w ∈ formWires f, w < d.plan.nodes.val.length) ∧
  (d.refused = false → Full.Shaped d f → Build.Binary (head d f).ring → ∀ w ∈ starWires f, At d.plan (head d f).slot w)
theorem present_lone {w : Wire} (h : w.val < d.plan.nodes.val.length) : Present d (lone (some w)) :=
  ⟨by simpa [Full.lone_wires, nats] using h, fun _ _ _ => by simp [starWires, lone]⟩
theorem formAt_sends {f : Form} (hw : Present d f) (ok : d.refused = false) (y : Full.Shaped d f) {U} (p : Panel d U (f.products.val ≠ []))
    (kind after) : FormAt d.plan (Full.sends d kind f U after) := by
  rintro _ ⟨⟩
  refine ⟨fun w o => ?_, by simpa [Full.sends, Full.sent, bare] using decoded_of (s := Full.sends d kind f U after) p, hw.2 ok y, nofun⟩
  rw [Full.no_dot rfl, List.append_nil] at o
  exact ⟨hw.1 w o, (y w o).2.2.2.1⟩
theorem formAt_dot {x : Dot} {o : Option Wire} (hw : ∀ w ∈ x.left.wire :: x.right.wire :: o.toList, w.val < d.plan.nodes.val.length)
    (y : Full.Dotted d x o) {U} (p : Panel d U True) (kind after) : let s := Full.dotPlace d kind x o U after
    FormAt d.plan s ∧ slotOf d s.ring = s.slot ∧ s.slot = d.slot := by
  have z := (y.2.2.1 _ List.mem_cons_self).2.1
  refine ⟨?_, ?_, z⟩
  · rintro _ ⟨⟩
    refine ⟨fun w hw' => ?_, by simpa [Full.dotPlace, Full.sent, bare] using decoded_of (s := Full.dotPlace d kind x o U after) p,
      fun _ => by simp [starWires, lone], nofun⟩
    obtain ⟨v, hv, rfl⟩ : ∃ v ∈ x.left.wire :: x.right.wire :: o.toList, v.val = w := by
      simp only [Full.lone_wires, dotWires, Full.dotPlace, Full.sent, bare, nats, List.mem_append] at hw'
      simp at hw' ⊢; tauto
    exact ⟨hw v hv, (y.2.2.1 v hv).2.1.trans z.symm⟩
  · refine Eq.trans ?_ z.symm
    show slotOf d (wire d x.left.wire).ring = _
    unfold slotOf
    rcases y.2.1 with r | r <;> simp [r]

namespace Neat
variable (a : Neat c d m [])
include a
theorem opened {f : Form} (hw : Present d f) (U after rule) (hm : m + 120 < 2 ^ 32) :
    ∃ l, Row c (Full.opened f U after rule d).2 (m + 120) l ∧ l.form = f ∧ l.wire = none ∧ l.dot = none ∧ l.parts.val = [] ∧
      l.public = some (word d.plan.publics.val.length) :=
  ⟨_, (a.need _).openRow (s := Full.sends d .Open f U after) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, vec_nil⟩ (fun ok =>
    let y := (need_refused ..).1 ok; formAt_sends (d := d) hw y.1 y.2.1 y.2.2.1 .Open after) hm _ _, rfl, rfl, rfl, vec_nil, rfl⟩
theorem keepIn {f : Form} (hw : Present d f) (U after also) (hc : Copies d also) (hm : m + 240 < 2 ^ 32) :
    ∃ l, Row c (Full.keepIn f U after also d).2 (m + 240) l := by
  unfold Full.keepIn
  dsimp only
  generalize hp : (Full.Shaped d f ∧ _) = p
  have y (ok : (Build.need d p).refused = false) := hp ▸ ((need_refused ..).1 ok).2
  have hS (ok : (Build.need d p).refused = false) := And.intro (formAt_sends (d := d) hw ((need_refused ..).1 ok).1 (y ok).1 (y ok).2.1 .Kept after)
    fun _ : (Full.sends d .Kept f U after).form.isSome => (y ok).2.2.2.1
  have hc' : Copies (Build.need d p) also := fun ok => hc ((need_refused ..).1 ok).1
  exact ⟨_, ((a.need p).keptRow also ⟨rfl, rfl, rfl⟩ hc' hS hm ((a.need p).maskedIn _ .All 0#u32 also hc' hS (by omega)).2.2.1 _ _).1⟩
theorem keepDot {x : Dot} (hw : x.left.wire.val < d.plan.nodes.val.length ∧ x.right.wire.val < d.plan.nodes.val.length) (U after)
    (hm : m + 240 < 2 ^ 32) : let y := Full.keepDot x U after d
    ∃ l, Row c y.2 (m + 240) l ∧ ∃ t ∈ y.2.plan.steps.val, t.out = some y.1 ∧ t.kind = .Kept ∧ t.form = some (lone none) ∧ t.dot = some x ∧
      t.inner = none ∧ (y.2.refused = false → t.slot = d.slot) := by
  unfold Full.keepDot Full.masked
  dsimp only
  generalize hp : (Full.Dotted d x none ∧ _) = p
  have y (ok : (Build.need d p).refused = false) := let z := hp ▸ ((need_refused ..).1 ok).2
    formAt_dot (d := d) (o := none) (by simpa using hw) z.1 z.2.1 .Kept after
  have o : some (word ((Build.need d p).plan.nodes.val.length + 1)) = (maskedStep (Build.need d p) (Full.dotPlace d .Kept x none U after) 0#u32).out := by
    simp only [maskedStep, Full.listed_zero]; rfl
  obtain ⟨b, mem⟩ := (a.need p).keptRow (s := Full.dotPlace d .Kept x none U after) 0#u32 ⟨rfl, rfl, rfl⟩ (copies_zero _)
    (fun ok => ⟨(y ok).1, fun _ => (y ok).2.1⟩) hm o (Build.ruled 0) d.«name».1
  have c1 := ((Neat.refl (a.need p).few).maskedIn _ .All 0#u32 0#u32 (copies_zero _) (fun ok => ⟨(y ok).1, fun _ => (y ok).2.1⟩) (by omega)).1
  exact ⟨_, b, _, mem, o.symm, rfl, rfl, rfl, rfl, fun ok => (y (c1.up.refused ok)).2.2⟩
theorem underAt {f : Form} (hw : Present d f) (U) {w : Wire} (h1 : w.val < d.plan.nodes.val.length) {p : Prop}
    (after) (y : p → Full.Shaped d f ∧ Panel d U (f.products.val ≠ []) ∧ d.slot = (head d f).slot) (hm : m + 200 < 2 ^ 32) :
    ∃ l, Row c (underAt f U w p after d) (m + 200) l := by
  have l0 := a.few.1; have l1 := a.few.2.1; have := a.up.nodes.1
  unfold Builder.underAt Build.low Build.newNode
  dsimp only
  generalize hq : (Build.Binary (wire (Build.need d p) w).ring ∧ _) = q
  have z (ok : (Build.need (Build.need d p) q).refused = false) := And.intro (y ((need_refused ..).1 ((need_refused ..).1 ok).1).2)
    (hq ▸ ((need_refused ..).1 ok).2)
  set s := Full.sends d .Kept f U after
  generalize hx : (⟨.Bit, (wire (Build.need d p) w).count, _, _, _, _, _, .Low w⟩ : Node) = x0
  have s0 : x0.slot = d.slot := hx ▸ Build.slotOf_bit ..
  have b1 := (((Neat.refl a.few).need p).need q).addNode x0 (fun ok => ⟨fun v hv => ?_, by rw [← hx]; nofun⟩) (by omega)
  swap
  · obtain rfl : v = w.val := by simpa [← hx, operands] using hv
    obtain ⟨⟨j, r⟩, -, r'⟩ := (z ok).2
    exact ⟨h1, s0 ▸ r'.elim (fun e => e.trans (by rw [r]; simp [Build.slotOf])) id⟩
  have n1 : (Build.addNode x0 (Build.need (Build.need d p) q)).2.plan.nodes.val = d.plan.nodes.val ++ [x0] := snoc_val (v := d.plan.nodes) _ (by omega)
  have v1 : (Build.addNode x0 (Build.need (Build.need d p) q)).1.val = d.plan.nodes.val.length := word_val (n := d.plan.nodes.val.length) (by omega)
  have e1 : (Build.addNode x0 (Build.need (Build.need d p) q)).2.plan.steps = d.plan.steps := rfl
  have k1 : (Build.addNode x0 (Build.need (Build.need d p) q)).2.refused = false → _ := fun ok => z ((need_refused ..).1 ok).1
  generalize Build.addNode x0 (Build.need (Build.need d p) q) = r at *
  generalize hz : (⟨s.ring, s.count, s.round, 0#u32, false, d.slot, false, .Shown⟩ : Node) = x1
  have b2 := b1.addNode x1 (fun _ => nodeAt_of (by rw [← hz]; exact id)) (by omega)
  have n2 : (Build.addNode x1 r.2).2.plan.nodes.val = d.plan.nodes.val ++ [x0, x1] := by
    rw [show (Build.addNode x1 r.2).2.plan.nodes.val = _ from snoc_val (v := r.2.plan.nodes) _ (by simp [n1]; omega), n1, List.append_assoc]; rfl
  have v2 : (Build.addNode x1 r.2).1.val = d.plan.nodes.val.length + 1 := by simpa [n1] using word_val (n := r.2.plan.nodes.val.length) (by simp [n1]; omega)
  have e2 : (Build.addNode x1 r.2).2.plan.steps = d.plan.steps := e1
  have k2 : (Build.addNode x1 r.2).2.refused = false → _ := fun ok => k1 ((need_refused ..).1 ok).1
  generalize Build.addNode x1 r.2 = o at *
  set t := toldStep o.2 { s with mask := some r.1, out := some o.1, read := true }
  have gv : Full.gives t = [o.1] := by simp [Full.gives, t, toldStep, s, Full.sends, Full.sent, bare]
  have a0 : At o.2.plan d.slot r.1.val := ⟨by simp [n2, v1], by unfold node; rw [n2, v1]; exact (congrArg Node.slot (get_right _ _ 0)).trans s0⟩
  have a1 : At o.2.plan d.slot o.1.val := ⟨by simp [n2, v2], by unfold node; rw [n2, v2, get_right, ← hz]; rfl⟩
  have b3 := (b2.addShown s.ring s.count s.round false (by omega)).addStep t e2 (by simpa [gv] using ⟨by omega, a1.1⟩) (fun ok =>
    ⟨by rintro _ ⟨⟩; exact ⟨by rintro _ ⟨⟩; exact ⟨_, a0, a1⟩, fun _ => ⟨a0.1, a0.2.trans (k2 ok).1.2.2⟩⟩, by simp [t, toldStep, s, Full.sends, Full.sent, bare],
      (formAt_sends (d := d) hw (b2.up.refused ok) (k2 ok).1.1 (k2 ok).1.2.1 .Kept after).up (b2.addShown s.ring s.count s.round false (by omega)).up⟩) (by omega)
  refine ⟨_, a.trans (b3.addRow ⟨s.ring, s.count, f, some o.1, none, some s.slot, Build.ruled 0, none, vec [], 0#usize⟩ (by omega)),
    ⟨t, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩, by rintro _ ⟨⟩; omega, nofun⟩
  show t ∈ (snoc o.2.plan.steps t).val
  rw [snoc_val _ (by rw [e2]; omega)]; simp
end Neat

end Refine.SeedEngineFirm.Builder.Tidy

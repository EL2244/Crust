import Refine.SeedEngine.Proof.Full.Rules.Places
import Refine.SeedEngine.Proof.Full.FirmFirst
/-! # Wires, places and their rows keep all rules -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc most Within card addNode addShown addStep addLine told bare knows one head Rowed word_val vec_val snoc_val vec_nil
  need_refused le_most most_le)
variable [M : Mode] {c d : Program} {n : ℕ} {N U T L}

/-- The rules, where those between whole calls carry over from c. -/
def Keeps' (c d : Program) : Prop := Core d ∧ Rest d ∧ (Unclosed c → Unclosed d)
omit M in
theorem addRow_appends' (l : Line) (h : c.plan.lines.val.length + 1 < 2 ^ 32) : Appends c (addRow l c) [] [] [] [l] :=
  appends_of (List.append_nil _).symm (List.append_nil _).symm (List.append_nil _).symm (snoc_val _ h) rfl id
theorem Core.addRow' (g : Core c) (l : Line) : Core (Full.addRow l c) :=
  { g with regions := ⟨g.regions.1, g.regions.2, g.regions.3, g.regions.4, g.regions.5⟩ }
omit M in
theorem Unclosed.addRow (g : Unclosed c) (l : Line) : Unclosed (Full.addRow l c) := { g with }
theorem Rest.plain (h : Firm c n) (r : Rest c) (a : Appends c d N U T []) (x : Newer c T) (e : ∀ s ∈ T, s.form = none) : Rest d :=
  r.append h a x (by simp) fun s hs f hf => by rw [e s hs] at hf; cases hf
theorem Unclosed.plain (g : Core c) (u : Unclosed c) (a : Appends c d N U T L) (e : ∀ x ∈ N, ∀ G i, x.op ≠ .Drawn G i)
    (r : d.plan.regions.val.length = c.plan.regions.val.length) (h3 : ∀ x ∈ N, ∀ k, x.ring ≠ .L k := by simp) : Unclosed d := by
  refine u.append g a (fun w h1 h2 G x o => ?_) (fun _ _ _ => by omega) h3
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [a.node_new] at o
  exact absurd o (e _ (mem_get (by have := a.lengths.1; omega)) G x)
omit M in
theorem mem_lineWires {l : Line} {s : Step} (e : l.dot = s.dot ∧ l.parts = s.parts ∧ s.inner = none) {w : ℕ} (hw : w ∈ lineWires l) :
    w ∈ reads l.form ++ dotWires s ++ nats s.parts.val ∨ w ∈ nats l.wire.toList := by
  simp only [lineWires, dotWires, reads, e.1, e.2.1, e.2.2, List.mem_append, Option.elim_none] at hw ⊢
  tauto
/-- The row of a place. -/
theorem row_fits {s t : Step} {l : Line} (a : Appends c d N U [t] L) (nw : Newer c [t]) (x : Plainly c s)
    (e : l.ring = s.ring ∧ l.count = s.count ∧ s.form = some l.form ∧ l.slot = some s.slot ∧ l.dot = s.dot ∧ l.parts = s.parts ∧ s.inner = none)
    (et : t.round = s.round ∧ (t.kind = .Kept ∨ t.kind = .Open) ∧ t.form = s.form) (has : ∀ w ∈ reads l.form ++ dotWires s ++ nats s.parts.val, Own c w)
    (whole : Whole s.ring → s.slot.val = 0) (dp : s.dot.isSome → s.parts.val = []) (lone' : l.wire = none ∨ l.public = none)
    (hw : ∀ o ∈ l.wire, Own d o.val ∧ IsWire d.plan o.val s.ring s.count.val ∧ (node d.plan o.val).ready = s.round ∧
      t.kind = .Kept ∧ t.ring = s.ring)
    (hu : ∀ u ∈ l.public, IsShown d.plan u.val s.ring s.count.val ∧ t.kind = .Open ∧ t.public = some u) : LineFits d l := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
  have y := x.wider a.wider
  have mem : t ∈ d.plan.steps.val := a.steps ▸ List.mem_append_right _ (List.mem_singleton_self _)
  have rd : s.round.val ≤ reach d := et.1 ▸ round_le_reach mem fun v o => by rcases et.2.1 with k | k <;> rw [k] at o <;> cases o
  have f := y.form _ e3
  refine ⟨fun w m => ?_, fun p hp => ?_, fun p hp => ?_, ?_⟩
  · rcases mem_lineWires ⟨e5, e6, e7⟩ m with m | m
    · refine ⟨(has w m).append a nw, le_trans ?_ rd⟩
      rcases List.mem_append.1 m with m | m
      · exact (f.2.2 w m).2.le
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 m
        exact (y.parts.2 p hp).2.2.2.2.2.le
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 m
      have := hw o (by simpa using ho)
      exact ⟨this.1, this.2.2.1 ▸ rd⟩
  · rw [e5] at hp
    obtain ⟨z1, z2, ⟨_, z3, z4, -⟩, z5⟩ := y.dot p hp
    obtain rfl := Option.some.inj (e3.symm.trans z3)
    exact ⟨e1 ▸ z1, e1 ▸ z5 e7, e2 ▸ z2, z4, e6 ▸ dp (by rw [hp]; rfl), lone'⟩
  · have := y.parts.2 p (e6 ▸ hp)
    exact ⟨e1 ▸ this.2.2.2.1, e1 ▸ e2 ▸ this.2.2.2.2.1, e6 ▸ y.parts.1⟩
  · rw [e4]
    refine ⟨⟨y.slot, e1 ▸ y.formRing e3, fun w m => ?_, fun _ _ => .inl ⟨t, mem, et.2.2.trans e3⟩⟩, e1 ▸ whole, e1 ▸ e2 ▸ f.1,
      fun o ho => ⟨e1 ▸ e2 ▸ (hw o ho).2.1, lone'.resolve_left fun z => (nomatch z.symm.trans ho), fun _ => ⟨t, mem, e1 ▸ (hw o ho).2.2.2⟩⟩,
      fun u h => answers_of (e1 ▸ e2 ▸ (hu u h).1) ⟨t, mem, (hu u h).2⟩⟩
    have m' : w ∈ reads l.form ++ dotWires s := List.mem_append_left _ (List.mem_append_right _ m)
    exact ⟨(has w (List.mem_append_left _ m')).append a nw, (f.2.2 w m').2.le.trans rd⟩

variable (h : Firm c n) (g : Core c) (r : Rest c)
include h g r
/-- A wire that is neither drawn nor shown. -/
theorem keeps_node (p : Prop) (x : Node) (h1 : ∀ r a, x.op ≠ .Drawn r a) (h2 : x.op ≠ .Shown)
    (hx : ∀ P, Wider c.plan P → node P c.plan.nodes.val.length = x → NodeOk P c.plan.nodes.val.length)
    (h0 : ∀ k, x.ring ≠ .L k := by nofun) :
    Keeps' c (addNode x (Build.need c p)).2 := by
  have a := (addNode_appends (h.need p) x).1
  exact ⟨(g.need p).addNode (h.need p) x h1 h2 (hx _ a.wider (a.node_new 0)), (r.need p).plain (h.need p) a (newer_nil _) (by simp),
    fun u => (u.need p).plain (g.need p) a (by simpa using h1) rfl (by simpa using h0)⟩
theorem keeps_shown {ring : Ring} (hr : WireRing ring) (count ready b) : Keeps' c (addShown ring count ready b c).2 :=
  have a := (addShown_appends h ring count ready b).1
  ⟨g.addShown h hr .., r.plain h a (newer_nil _) (by simp), fun u => u.plain g a (by simp) rfl⟩
omit h g r in
theorem FormRing.small {r : Ring} (x : FormRing r) (n) : r ≠ .L n := by
  rintro rfl; simp [FormRing, Served, PlainRing] at x
omit M h g r in
theorem drawnNodes_ring {u family ring count also sealed x} (hx : x ∈ drawnNodes c u family ring count also sealed) : x.ring = ring := by
  obtain ⟨i, s, -, rfl⟩ := of_mapIdx' hx; rfl
theorem keeps_sourceIn (family : Family) {ring : Ring} (hr : FormRing ring) (count : Usize) (also : U32) (hm : n + room ring count.val < 2 ^ 32)
    (hc : count.val < cap) (ha : ∀ s ∈ listed also.val, s < c.plan.terms.slots.val) (hz : Drawsafe ring family also)
    (ok : (drawnIn .Source family ring count also false c).2.refused = false) : Keeps' c (drawnIn .Source family ring count also false c).2 := by
  have a := (drawnIn_appends h .Source family ring count also false hm).1
  have f := drawn_from h g .Source family ring count also false hm
  refine ⟨g.drawnIn h .Source family hr.wire count also false hm hc ha ok hz, r.plain h a (newer_nil _) (by simp),
    fun u => u.append g a (fun w h1 h2 _ _ _ => .inl ?_) (fun i h1 h2 => .inl (f.2 i h1 h2))
      fun x hx k => drawnNodes_ring hx ▸ hr.small k⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
  have := a.lengths.1
  rw [drawnNodes_length] at this
  exact f.1 i (by have := h2.trans_eq this; omega)
theorem keeps_source (family : Family) {ring : Ring} (hr : FormRing ring) (count : Usize) (hm : n + room ring count.val < 2 ^ 32)
    (hc : count.val < cap) (hz : Drawsafe ring family 0#u32) (ok : (source family ring count c).2.refused = false) :
    Keeps' c (source family ring count c).2 := keeps_sourceIn h g r family hr count 0#u32 hm hc (by simp [listed]) hz ok
theorem keeps_apart {ring : Ring} (hr : Served ring) (count slot : Usize) (copy : Option Usize)
    (hm : room ring count.val < 2 ^ 32) (hc : count.val < cap) (hs : slot.val < c.plan.terms.slots.val)
    (hk : ∀ i ∈ copy, i.val < c.plan.regions.val.length ∧ (region c.plan i.val).unit = unitOf ring)
    (ok : (apart .Source ring count slot copy c).2.refused = false) : Keeps' c (apart .Source ring count slot copy c).2 := by
  obtain ⟨a, -, e, -⟩ := apart_appends h .Source ring count slot copy
  have k := g.apart h .Source hr.wire count slot copy hm hc hs hk ok (hr.apartsafe (u := .Source) nofun _ _ _)
  refine ⟨k.1, r.plain h a (newer_nil _) (by simp), fun u => u.append g a (fun w h1 h2 _ _ _ => .inl ?_) (fun i h1 h2 => .inl ?_)
    (by simpa [apartNode] using hr.form.small)⟩
  · obtain rfl : w = c.plan.nodes.val.length := by have := a.lengths.1; simp only [List.length_singleton] at this; omega
    exact k.2
  · obtain rfl : i = c.plan.regions.val.length := by rw [e] at h2; simp at h2; omega
    unfold region; rw [e]; exact congrArg Region.stream (get_right _ _ 0)
/-- A place with no form whose reply all read. -/
theorem keeps_told {s : Step} (x : Plainly c s) (ok : (told s c).2.refused = false) (hf : s.form = none)
    (hk : (∃ j, s.kind = .Note j ∧ j.val < 32 ∧ s.senders = one j ∧ s.form = none ∧
      (s.ring = .Residue ∨ s.ring = .Short ∨ s.ring = .Bit ∧ ∃ F ∈ fixedOf c.plan, c.plan.steps.val.length ∈ nats F.2.2.val)) ∨
      s.kind = .Open ∧ (s.form = none → s.ring ≠ .Bit) ∨ s.kind = .Sum ∧ s.ring = .Residue ∧ s.form = none) : Keeps' c (told s c).2 :=
  have a := (told_appends h s).1
  ⟨g.told h x ok hk, r.plain h a (newer_told h s x.bare) (by simpa [toldStep] using hf), fun u => u.plain g a (by simp) rfl⟩
/-- An open place with its row. -/
theorem keeps_open {s : Step} {f : Form} (x : Plainly c s) (hk : s.kind = .Open ∧ s.form = some f ∧ s.inner = none)
    (has : ∀ w ∈ reads f ++ dotWires s ++ nats s.parts.val, Own c w) (whole : Whole s.ring → s.slot.val = 0)
    (dp : s.dot.isSome → s.parts.val = []) (rule nm) (ok : (told s c).2.refused = false) :
    Keeps' c (addRow ⟨s.ring, s.count, f, none, some (told s c).1.2, some s.slot, rule, s.dot, s.parts, nm⟩ (told s c).2) := by
  have := h.room
  have a := (told_appends h s).1
  have b := a.trans (addRow_appends' ⟨s.ring, s.count, f, none, some (told s c).1.2, some s.slot, rule, s.dot, s.parts, nm⟩
    (by show c.plan.lines.val.length + 1 < _; omega))
  have nw := newer_told h s x.bare
  have k := g.told h x ok (.inr (.inl ⟨hk.1, fun e => by rw [hk.2.1] at e; cases e⟩))
  refine ⟨k.addRow' _, r.append h b nw (fun l hl => ?_) fun t ht f' hf => ?_, fun u => u.plain g b (by simp) rfl⟩
  · obtain rfl := List.mem_singleton.1 hl
    refine row_fits b nw x ⟨rfl, rfl, hk.2.1, rfl, rfl, rfl, hk.2.2⟩ ⟨rfl, .inr hk.1, rfl⟩ has whole dp (.inl rfl) nofun ?_
    rintro _ ⟨⟩
    have wp : (told s c).1.2.val = c.plan.publics.val.length := word_val (by omega)
    have l := b.lengths.2.1
    refine ⟨?_, hk.1, rfl⟩
    rw [IsShown, wp, show shown _ c.plan.publics.val.length = _ from b.shown_new 0]
    exact ⟨by simp at l ⊢; omega, rfl, rfl, fun y => by cases y.1⟩
  · obtain rfl := List.mem_singleton.1 ht
    obtain rfl := Option.some.inj (hk.2.1.symm.trans hf)
    exact ⟨fun w hw => (has w hw).append b nw, fun _ => ⟨_, List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl, rfl, .inr ⟨hk.1, rfl, rfl⟩⟩⟩
omit r in
theorem unclosed_masked {s : Step} (family : Family) (known also : U32) (hm : n + room s.ring s.count.val < 2 ^ 32)
    (hr : FormRing s.ring) (u : Unclosed c) :
    Unclosed (maskedIn s family known also c).2 := by
  obtain ⟨a, -, er, -⟩ := maskedIn_appends h s family known also hm
  refine u.append g a (fun w h1 h2 G x o => .inr ⟨_, List.mem_singleton_self _, ?_⟩) (fun i h1 h2 => .inr ?_) fun x hx k => ?_
  · rw [(maskedStep_lists h s also).1]
    refine List.mem_range'_1.2 ⟨h1, not_le.1 fun z => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le z
    have := (masked_nodes h s family known also hm (i := 0) (by omega)).1
    rw [(masked_nodes h s family known also hm (i := i) (by omega)).2.2] at o
    cases o
  · have := (drawn_from h g .Mask family s.ring s.count also false hm).2 i h1 (er ▸ h2)
    unfold region at *
    rwa [er]
  · rcases List.mem_append.1 hx with hx | hx
    · exact drawnNodes_ring hx ▸ hr.small k
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact hr.small k
omit r in
/-- The first wire of a place with masks. -/
theorem masked_out {s : Step} (family : Family) (known also : U32) (hm : n + room s.ring s.count.val < 2 ^ 32) :
    let d := (maskedIn s family known also c).2; let o := c.plan.nodes.val.length + ((listed also.val).length + 1)
    (word o).val = o ∧ Own d o ∧ IsWire d.plan o s.ring s.count.val ∧ (node d.plan o).ready = s.round ∧ (node d.plan o).known = known := by
  obtain ⟨a, -⟩ := maskedIn_appends h s family known also hm
  obtain ⟨l, -, e⟩ := masked_nodes h s family known also hm (i := 0) (by omega)
  have := h.room; have := Proof.listed_le also.val
  rw [Nat.add_zero] at e
  refine ⟨word_val (by omega), Own.new g a (by omega) (by omega) fun t ht b hb => ?_, ⟨by omega, by rw [e], by rw [e]⟩, by rw [e], by rw [e]⟩
  obtain rfl := List.mem_singleton.1 ht
  have : b.val ∈ nats (spent (maskedStep c s also)) := List.mem_map_of_mem hb
  have := List.mem_range'_1.1 ((maskedStep_lists h s also).1 ▸ this)
  omega
/-- A place with a mask and no form. -/
theorem keeps_masked {s : Step} (family : Family) (known : U32) (x : Plainly c s) (hm : n + room s.ring s.count.val < 2 ^ 32)
    (ok : (masked s family known c).2.refused = false) (hf : s.form = none)
    (hk : (∃ j, s.kind = .Input j ∧ j.val < 32 ∧ s.senders = one j ∧ known = one j ∧ s.form = none) ∨
      s.kind = .Kept ∧ known = 0#u32 ∧ (s.form = none → s.ring ≠ .Bit)) (hz : Drawsafe s.ring family 0#u32) (hr : FormRing s.ring) :
    Keeps' c (masked s family known c).2 :=
  ⟨g.maskedIn h family known 0#u32 x hm (by simp [listed]) ok hk hz,
    r.plain h (maskedIn_appends h s family known 0#u32 hm).1 (newer_masked h s _ x.bare.2.2.2) (by simpa [maskedStep] using hf),
    unclosed_masked h g family known 0#u32 hm hr⟩
/-- A kept place with its row. -/
theorem keeps_kept {s : Step} {f : Form} (also : U32) (x : Plainly c s) (hm : n + room s.ring s.count.val < 2 ^ 32)
    (hk : s.kind = .Kept ∧ s.form = some f ∧ s.inner = none) (ha : ∀ a ∈ listed also.val, a < c.plan.terms.slots.val ∧ LaneRing s.ring)
    (has : ∀ w ∈ reads f ++ dotWires s ++ nats s.parts.val, Own c w) (whole : Whole s.ring → s.slot.val = 0)
    (dp : s.dot.isSome → s.parts.val = []) (rule nm) (ok : (maskedIn s .All 0#u32 also c).2.refused = false) (hz : Drawsafe s.ring .All also) :
    Keeps' c (addRow ⟨s.ring, s.count, f, some (word (c.plan.nodes.val.length + ((listed also.val).length + 1))), none, some s.slot, rule,
      s.dot, s.parts, nm⟩ (maskedIn s .All 0#u32 also c).2) := by
  have := h.room
  have a := (maskedIn_appends h s .All 0#u32 also hm).1
  have b := a.trans (addRow_appends' ⟨s.ring, s.count, f, some (word (c.plan.nodes.val.length + ((listed also.val).length + 1))), none,
    some s.slot, rule, s.dot, s.parts, nm⟩ (by have := a.lengths.2.2.2; simp only [List.length_nil] at this; omega))
  have nw := newer_masked h s also x.bare.2.2.2
  have k := g.maskedIn h .All 0#u32 also x hm (fun a y => ⟨(ha a y).1, hk.1, (ha a y).2⟩) ok
    (.inr ⟨hk.1, rfl, fun e => by rw [hk.2.1] at e; cases e⟩) hz
  obtain ⟨o1, o2, o3, o4, -⟩ := masked_out h g (s := s) .All 0#u32 also hm
  refine ⟨k.addRow' _, r.append h b nw (fun l hl => ?_) fun t ht f' hf => ?_, fun u => (unclosed_masked h g .All 0#u32 also hm (x.formRing hk.2.1) u).addRow _⟩
  · obtain rfl := List.mem_singleton.1 hl
    refine row_fits b nw x ⟨rfl, rfl, hk.2.1, rfl, rfl, rfl, hk.2.2⟩ ⟨rfl, .inl hk.1, rfl⟩ has whole dp (.inr rfl) ?_ nofun
    rintro _ ⟨⟩
    rw [o1]
    exact ⟨o2, o3, o4, hk.1, rfl⟩
  · obtain rfl := List.mem_singleton.1 ht
    obtain rfl := Option.some.inj (hk.2.1.symm.trans hf)
    exact ⟨fun w hw => (has w hw).append b nw, fun _ => ⟨_, List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl, rfl, .inl ⟨hk.1, rfl, rfl⟩⟩⟩

end Refine.SeedEngine.Batch.Full

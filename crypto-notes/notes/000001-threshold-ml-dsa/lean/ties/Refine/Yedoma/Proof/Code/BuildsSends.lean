import Refine.Yedoma.Proof.Code.BuildsCalls
/-! # The calls that make a place -/
noncomputable section
namespace Refine.Yedoma.Joined
open Aeneas Aeneas.Std Result Rust yedoma Classical Function Refine.SeedEngine Refine.SeedEngine.Batch
open _root_.seed_engine.program (Program Plan Wire Public Line)
open Full (Firm Marks Adds lineWires has_iff prefix_get get_left mem_get spent)
open Full (Call May of_snoc maskedIn)
open Full.Code (firstCalls_holds laterCalls_holds)
variable {aes : Cipher} {c d b : Program} {n : Net} {z k m : ℕ}

/-! ## Places with masks -/
/-- The wires that a place with masks gives. -/
theorem masked_facts (h : Firm b m) (s : seed_engine.program.Step) (f known also) : let d := maskedIn s f known also b; let j := (Batch.listed also.val).length + 1
    d.1 = (List.range' (b.plan.nodes.val.length + j) j).map word ∧ d.2.plan.nodes.val.length = b.plan.nodes.val.length + 2 * j ∧
    (∀ i < j, ∃ t, node d.2.plan (b.plan.nodes.val.length + j + i) = ⟨s.ring, s.count, s.round, known, false, t, false, .Shown⟩) ∧
    ∃ s', d.2.plan.steps.val = b.plan.steps.val ++ [s'] ∧ s'.round = s.round ∧ s'.kind = s.kind ∧ s'.out = d.1.head? ∧
      ∀ a ∈ Full.spent s', a.val < b.plan.nodes.val.length + j := by
  have := h.small; have := h.lengths; have := Proof.listed_le also.val; have := h.steps_le
  obtain ⟨a, -⟩ := h.drawnIn_grows .Mask f s.ring s.count also false
  have e := Full.drawnIn_fst (d := b) .Mask f s.ring s.count also false
  have v : (maskedIn s f known also b).2.plan.nodes.val = (Full.drawnIn .Mask f s.ring s.count also false b).2.plan.nodes.val ++
      (Full.slotsOf b s.ring also).map fun k => ⟨s.ring, s.count, s.round, known, false, k, false, .Shown⟩ :=
    Build.vec_val (by simp [Full.slotsOf_length]; omega)
  have mem : ∀ w ∈ (Full.drawnIn .Mask f s.ring s.count also false b).1, w.val < b.plan.nodes.val.length + ((Batch.listed also.val).length + 1) := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (e ▸ hw)
    exact (Full.word_le i).trans_lt (List.mem_range'_1.1 hi).2
  refine ⟨?_, (h.maskedIn_grows s f known also).1, fun i hi => ?_, _, Build.snoc_val _ (by show b.plan.steps.val.length + 1 < _; omega), rfl, rfl, rfl,
    fun y hy => ?_⟩
  · show (List.range' (Full.drawnIn .Mask f s.ring s.count also false b).2.plan.nodes.val.length _).map _ = _
    rw [a, List.length_map, Full.slotsOf_length]; rfl
  · unfold node
    rw [v, ← Nat.add_assoc b.plan.nodes.val.length, ← a, Full.get_right, getElem!_pos _ i (by simpa [Full.slotsOf_length] using hi), List.getElem_map]
    exact ⟨_, rfl⟩
  · rcases List.mem_append.1 hy with hy | hy
    · exact mem y (List.mem_of_mem_head? (by simpa using hy))
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      exact mem _ (List.of_mem_zip (List.mem_of_mem_tail (Full.mem_vec hp))).1
theorem masked_same (b : Program) (s f known also) : let d := (maskedIn s f known also b).2
    d.plan.ties = b.plan.ties ∧ d.growth = b.growth ∧ d.plan.checks = b.plan.checks ∧ d.plan.lines = b.plan.lines := by
  simp only [maskedIn, Build.addStep, Build.need, Full.addNodes, Build.addShown, Full.drawnIn, and_self]
theorem one_row (L : Line) (p : Program) : let g := Full.addRow L
    ((g p).plan.nodes = p.plan.nodes ∧ (g p).plan.steps = p.plan.steps ∧ (g p).plan.ties = p.plan.ties ∧ (g p).growth = p.growth ∧
      (g p).plan.checks = p.plan.checks) ∧ ∀ x ∈ (g p).plan.lines.val, x ∈ p.plan.lines.val ∨ x ∈ [L] :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ h => (of_snoc h).imp id List.mem_singleton.2⟩
theorem same_ahead' (c : Program) : c.growth.ahead.val.length ≤ c.growth.ahead.val.length ∧ ∀ e < c.growth.ahead.val.length,
    let (a, b) := (c.growth.ahead.val[e]!, c.growth.ahead.val[e]!)
    b.place = a.place ∧ b.dot = a.dot ∧ b.inner = a.inner ∧ b.linear = a.linear := same_ahead rfl
/-- A call whose place has masks, and which gives wires with the picture y. Its new lines read these wires and others that stand. -/
theorem Shows.masked (h : Shows c n z) (hz : z + (64 + k) ≤ room) (x : Call) (ok : x.Ok c) (h1 : x.cost c ≤ 2 ^ 28 + 2 ^ 26 + (64 + k))
    (h2 : x.adds c ≤ 64 + k) (u : Usual x) (hb : Firm b m) (eb : b.plan = c.plan ∧ b.growth.nodes = c.growth.nodes) (s f known also)
    (g : Program → Program) (R : List Line) (e : x.next c = g (maskedIn s f known also b).2)
    (hg : ∀ p, ((g p).plan.nodes = p.plan.nodes ∧ (g p).plan.steps = p.plan.steps ∧ (g p).plan.ties = p.plan.ties ∧ (g p).growth = p.growth ∧
      (g p).plan.checks = p.plan.checks) ∧ ∀ L ∈ (g p).plan.lines.val, L ∈ p.plan.lines.val ∨ L ∈ R)
    (e2 : c.growth.ahead.val.length ≤ b.growth.ahead.val.length ∧ ∀ e < c.growth.ahead.val.length,
      let (a, b) := (c.growth.ahead.val[e]!, b.growth.ahead.val[e]!)
      b.place = a.place ∧ b.dot = a.dot ∧ b.inner = a.inner ∧ b.linear = a.linear)
    {y : Node} (hy : s.ring = y.ring ∧ s.count.val = y.count ∧ s.round.val = y.ready ∧ (y.ring = .Bit ∨ y.ring = .Residue ∨ y.ring = .Short) ∧
      y.count < lanes ∧ y.output = false) (hm : y.made = .kept ∨ y.made = .input ∧ known = y.known ∧ also = 0#u32 ∧ ∃ j, s.kind = .Input j)
    (hl : ∀ L ∈ R, (∀ w ∈ lineWires L, w = c.plan.nodes.val.length + (Batch.listed also.val).length + 1 ∨
      ∃ v : Wire, v.val = w ∧ n.Has v ∧ n.ready [v] ≤ max n.last y.ready) ∧
      ∀ u ∈ L.public, u.val < c.plan.publics.val.length ∧ (Batch.shown c.plan u.val).ready.val ≤ max n.last y.ready) :
    let ws := (maskedIn s f known also b).1
    May c x ∧ ws.length = (Batch.listed also.val).length + 1 ∧ ws.Nodup ∧ (∀ w ∈ ws, n.node w = none) ∧
      Shows (x.next c) { (n.sends y.ready).tick with node := fun w => if w ∈ ws then some y else n.node w } (z + (64 + k)) := by
  obtain ⟨may, bt, hc⟩ := h.may hz x ok h1 h2
  obtain ⟨f1, f2, f3, s', f4, f5, f6, f7, f8⟩ := masked_facts hb s f known also
  have := hb.small; have := hb.lengths; have := Proof.listed_le also.val
  obtain ⟨m1, m2, m3, m4⟩ := masked_same b s f known also
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, g6⟩ := hg (maskedIn s f known also b).2
  rw [← e] at g1 g2 g3 g4 g5 g6
  have ed : (x.next c).plan.nodes = (maskedIn s f known also b).2.plan.nodes ∧ (x.next c).plan.steps = (maskedIn s f known also b).2.plan.steps ∧
      (x.next c).plan.ties = c.plan.ties ∧ (x.next c).growth.nodes = c.growth.nodes ∧ (x.next c).plan.checks = c.plan.checks :=
    ⟨g1, g2, by rw [g3, m1, eb.1], by rw [g4, m2, eb.2], by rw [g5, m3, eb.1]⟩
  rw [← m2, ← g4] at e2
  replace hl := fun L hL => (g6 L hL).imp (fun y => show L ∈ c.plan.lines.val by rwa [m4, eb.1] at y) (hl L)
  rw [eb.1] at *
  rw [← ed.2.1] at f4
  rw [← ed.1] at f2
  have nd : ∀ w, node (x.next c).plan w = node (maskedIn s f known also b).2.plan w := fun w => by unfold node; rw [ed.1]
  have old (t) (ht : t ∈ (x.next c).plan.steps.val) : t ∈ c.plan.steps.val ∨ t = s' := by simpa [f4] using ht
  obtain ⟨st, sl⟩ := h.usual ok hc u (ed.2.2.1 ▸ List.prefix_rfl) e2 (fun t ht => (old t ht).imp id fun e a ha => by
    have := f8 a.1 (List.mem_append_right _ (List.mem_map_of_mem (e ▸ ha))); omega) ed.2.2.2.1
  have mem (w) (hw : w ∈ (maskedIn s f known also b).1) : ∃ i < (Batch.listed also.val).length + 1,
      w.val = c.plan.nodes.val.length + ((Batch.listed also.val).length + 1) + i := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (f1 ▸ hw)
    have := List.mem_range'_1.1 hi
    exact ⟨i - (c.plan.nodes.val.length + ((Batch.listed also.val).length + 1)), by omega, by rw [small (by omega)]; omega⟩
  have new (w) (hw : w ∈ (maskedIn s f known also b).1) : n.node w = none := by obtain ⟨i, -, e⟩ := mem w hw; exact h.unused (by omega)
  have t := h.step st bt (by rw [st.tiedAll h.firm.1 ed.2.2.1]; exact h.ties.2.trans (by omega)) y.ready (n.calls + 1)
    (.inr ⟨s', by simp [f4], by rw [f5, hy.2.2.1]⟩) (fun L hL => (hl L hL).imp (fun e => ⟨L, e, .refl _⟩) fun e => ⟨fun w hw => ?_, fun u hu => ?_⟩) (.inl sl)
  · refine ⟨may, by simp [f1], ?_, new, t.nodes _ y new (fun w hw => ?_) hy.2.2.2⟩
    · rw [f1]
      refine List.Nodup.map_on (fun i hi j hj e => ?_) (List.nodup_range' ..)
      have a := List.mem_range'_1.1 hi
      have b := List.mem_range'_1.1 hj
      have := congrArg (·.val) e
      simp only [small (show i < 2 ^ 32 by omega), small (show j < 2 ^ 32 by omega)] at this; exact this
    · obtain ⟨i, hi, e⟩ := mem w hw
      obtain ⟨t', e'⟩ := f3 i hi
      rw [← e, ← nd] at e'
      rw [Comes, IsWire, e']
      refine ⟨⟨by omega, hy.1, hy.2.1⟩, hy.2.2.1, ?_, h.has st (by omega) (by omega) (fun t ht => (old t ht).imp id fun o a ha => by
        have := f8 a (o ▸ ha); omega) ed.2.2.2.2, fun _ => ⟨fun o => ?_, nofun⟩⟩
      · rcases hm with o | ⟨o, o1, rfl, j, o2⟩ <;> simp only [o]
        refine ⟨trivial, o1, s', by simp [f4], ?_, j, f6.trans o2⟩
        rw [f7]; rw [f1, Full.listed_none] at hw ⊢; rw [List.mem_singleton.1 hw]; rfl
      · rcases hm with o' | o' <;> simp [o'] at o
  · rcases e.1 w hw with rfl | ⟨v, rfl, hv, r⟩
    · obtain ⟨t', e'⟩ := f3 0 (by omega)
      rw [nd, Nat.add_assoc c.plan.nodes.val.length, ← Nat.add_zero (_ + _), e']
      exact hy.2.2.1.le.trans (le_max_right ..)
    · rw [st.node (h.lt hv), (h.wire hv).2.2.1]; exact r
  · rw [st.shown (e.2 u hu).1]; exact (e.2 u hu).2
/-- The same for one wire. -/
theorem Shows.maskedOne {y : Node} {s f known} (hb : b.plan.nodes = c.plan.nodes) (hf : Firm b m) {p : Prop}
    (t : let ws := (maskedIn s f known 0#u32 b).1
      p ∧ ws.length = (Batch.listed (0#u32 : U32).val).length + 1 ∧ ws.Nodup ∧ (∀ w ∈ ws, n.node w = none) ∧
        Shows d { (n.sends y.ready).tick with node := fun w => if w ∈ ws then some y else n.node w } z) :
    p ∧ ∃ n', Shows d n' z ∧ (n.sends y.ready).Adds (word (c.plan.nodes.val.length + 1)) y n' := by
  have e : (maskedIn s f known 0#u32 b).1 = [word (c.plan.nodes.val.length + 1)] := by
    rw [(masked_facts hf s f known 0#u32).1, Full.listed_none, hb]; rfl
  dsimp only at t
  rw [e, ← update_one] at t
  exact ⟨t.1, _, t.2.2.2.2, t.2.2.2.1 _ (by simp), rfl⟩

/-! ## Places with no mask -/
/-- A call whose place has no mask, and which gives a reply with the picture y. -/
theorem Shows.told (h : Shows c n z) (hz : z + (64 + k) ≤ room) (x : Call) (ok : x.Ok c) (h1 : x.cost c ≤ 2 ^ 28 + 2 ^ 26 + (64 + k))
    (h2 : x.adds c ≤ 64 + k) (u : Usual x) (s : seed_engine.program.Step)
    (ed : (x.next c).plan.publics = Build.snoc c.plan.publics ⟨s.ring, s.count, s.round, false⟩ ∧
      (x.next c).plan.steps = Build.snoc c.plan.steps { s with «public» := some (word c.plan.publics.val.length) } ∧
      (x.next c).plan.ties = c.plan.ties ∧ (x.next c).growth.nodes = c.growth.nodes ∧ (x.next c).plan.seals = Build.enrolled c.plan)
    (e2 : c.growth.ahead.val.length ≤ (x.next c).growth.ahead.val.length ∧ ∀ e < c.growth.ahead.val.length,
      let (a, b) := (c.growth.ahead.val[e]!, (x.next c).growth.ahead.val[e]!)
      b.place = a.place ∧ b.dot = a.dot ∧ b.inner = a.inner ∧ b.linear = a.linear)
    {y : Shown} (hy : s.ring = y.ring ∧ s.count.val = y.count ∧ s.round.val = y.ready ∧ y.count < lanes ∧ y.reply = true ∧ s.mask = none ∧
      s.also = Build.vec [] ∧ (s.kind = .Open ∨ s.kind = .Sum))
    (hl : ∀ L ∈ (x.next c).plan.lines.val, L ∈ c.plan.lines.val ∨ (∀ w ∈ lineWires L, ∃ v : Wire, v.val = w ∧ n.Has v ∧ n.ready [v] ≤ y.ready) ∧
      L.public = some (word c.plan.publics.val.length)) :
    May c x ∧ n.shown (word c.plan.publics.val.length) = none ∧ Joined.Step c (x.next c) ∧
      Batch.step (x.next c).plan (word c.plan.steps.val.length).val = { s with «public» := some (word c.plan.publics.val.length) } ∧
      (word c.plan.steps.val.length).val = c.plan.steps.val.length ∧ c.plan.steps.val.length < (x.next c).plan.steps.val.length ∧
      (Batch.shown (x.next c).plan (word c.plan.publics.val.length).val).ready.val = y.ready ∧
      Shows (x.next c) { (n.sends y.ready).tick with
        shown := update n.shown (word c.plan.publics.val.length) (some y)
        forced := if n.sealing ∧ y.reply then (word c.plan.publics.val.length, y.ready) :: n.forced else n.forced } (z + (64 + k)) := by
  obtain ⟨may, bt, hc⟩ := h.may hz x ok h1 h2
  have := h.firm.2; have := h.firm.1.lengths; have := h.firm.1.steps_le
  have w : (word c.plan.publics.val.length).val = c.plan.publics.val.length := small (by omega)
  have w' : (word c.plan.steps.val.length).val = c.plan.steps.val.length := small (by omega)
  have e1 := (congrArg (·.val) ed.1).trans (Build.snoc_val _ (by omega))
  have e3 := (congrArg (·.val) ed.2.1).trans (Build.snoc_val _ (by omega))
  have sh : Batch.shown (x.next c).plan (word c.plan.publics.val.length).val = ⟨s.ring, s.count, s.round, false⟩ := by
    unfold Batch.shown; rw [w, e1, Build.getElem!_snoc]
  obtain ⟨st, sl⟩ := h.usual ok hc u (ed.2.2.1 ▸ List.prefix_rfl) e2 (fun t ht => (of_snoc (ed.2.1 ▸ ht)).imp id fun e a ha => by
    rw [e, show _ = s.also from rfl, hy.2.2.2.2.2.2.1, Build.vec_nil] at ha; cases ha) ed.2.2.2.1
  have t := h.step st bt (by rw [st.tiedAll h.firm.1 ed.2.2.1]; exact h.ties.2.trans (by omega)) y.ready (n.calls + 1)
    (.inr ⟨{ s with «public» := some (word c.plan.publics.val.length) }, by rw [e3]; simp, hy.2.2.1⟩)
    (fun L hL => (hl L hL).imp (fun e => ⟨L, e, .refl _⟩) fun e => ⟨fun w hw => ?_, fun u hu => ?_⟩) (.inl sl)
  · refine ⟨may, by_contra fun o => ?_, st, by unfold Batch.step; rw [w', e3, Build.getElem!_snoc], w', by simp [e3], by rw [sh]; exact hy.2.2.1,
      t.shown _ y ?_ fun o yes _ => ?_⟩
    · obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 o
      have := (h.plan.1.shown _ y e).1; omega
    · rw [sh]
      exact ⟨by rw [w, e1]; simp, hy.1, hy.2.1, hy.2.2.2.1, hy.2.2.1, by simp [hy.2.2.2.2.1], fun _ =>
        ⟨{ s with «public» := some (word c.plan.publics.val.length) }, by rw [e3]; simp, rfl, hy.2.2.2.2.2.1, hy.2.2.2.2.2.2.2, hy.2.2.1⟩⟩
    · have a := (h.sealing o).1.trans yes
      obtain ⟨S, e⟩ : ∃ S, c.plan.seals = some S := Option.ne_none_iff_exists'.1 fun e => by simp [e] at a
      have := h.firm.1.forced S e
      rw [e] at a
      refine ⟨_, by rw [ed.2.2.2.2, Build.enrolled, e, Option.map_some, if_pos (show S.on = true from a)]; rfl, word c.plan.steps.val.length, ?_, by simp [w', e3], ?_⟩
      · dsimp only; rw [Build.snoc_val _ (by omega)]; exact List.mem_append_right _ (List.mem_singleton.2 rfl)
      · unfold Batch.step; rw [w', e3, Build.getElem!_snoc]; exact ⟨rfl, hy.2.2.1⟩
  · obtain ⟨v, rfl, hv, r⟩ := e.1 w hw
    rw [st.node (h.lt hv), (h.wire hv).2.2.1]; exact r.trans (le_max_right ..)
  · cases Option.mem_unique hu e.2
    rw [sh]; exact hy.2.2.1.le.trans (le_max_right ..)

/-! ## Forms and dots -/
theorem one_le {l : List Wire} {w} (hw : w ∈ l) : n.ready [w] ≤ n.ready l := by
  have := Build.le_most (l := l.map fun w => (n.node w).elim 0 (·.ready)) (List.mem_map_of_mem hw)
  simpa [Net.ready, Build.most] using this
theorem Shows.formed (h : Shows c n z) {l a} (x : n.Names l a) : let f := form l a; let y := n.kept l a
    f.products.val = l ∧ formWires f = nats (Net.wires l a) ∧ Full.Named c f ∧ (Build.head c f).ring = y.ring ∧ (Build.head c f).count.val = y.count ∧
      Full.readyOf c f + 1 = y.ready ∧ y.count < lanes ∧ (y.ring = .Bit ∨ y.ring = .Residue ∨ y.ring = .Short) ∧ y.ready ≤ 2 ^ 31 := by
  have e : (form l a).products.val = l := vec_val (by have := lanes_le; have := x.2.1; unfold lanes at *; omega)
  have e' : formWires (form l a) = nats (Net.wires l a) := by
    simp only [formWires, e, nats, Net.wires, List.map_append, List.map_flatMap]; rfl
  have m := List.head!_mem_self x.1
  obtain ⟨a1, a2, -, a4, a5⟩ := h.wire (x.2.2 _ m)
  have hd : Build.head c (form l a) = node c.plan (Net.wires l a).head!.val := by
    unfold Build.head; rw [e']; obtain ⟨w, t, o⟩ := List.exists_cons_of_ne_nil x.1; rw [o]; rfl
  refine ⟨e, e', ⟨rfl, by simpa [e', nats] using x.1, fun w hw => ?_⟩, hd ▸ a1, hd ▸ a2, ?_, a4, a5, h.ready_le x.2.2⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (e' ▸ hw); exact h.plan.2 v (x.2.2 v hv)
  · unfold Full.readyOf; rw [e', nats, List.map_map]; exact congrArg (· + 1) (h.most x.2.2)
theorem Shows.dot (h : Shows c n z) {a b : Side Wire} {s : Sizes} (x : n.Dots a b s) (e : d.plan.nodes = c.plan.nodes) : let y := dotOf a b s
    Full.Sized d y ∧ (Full.lanes d y).val = s.rows * s.cols * s.outer ∧ Full.dotCost c y ≤ s.price + 12 ∧ y.cols.val = s.cols ∧
      y.cols.val ≤ y.rows.val * y.cols.val ∧ 3 * (y.rows.val * y.cols.val) ≤ s.price := by
  obtain ⟨h1, h2, -⟩ := x.2.2.1
  simp only [List.forall_mem_cons] at h1
  have w {n : ℕ} (h : 0 < n ∧ n ≤ 2 ^ 20) : (word n).val = n := small (by omega)
  obtain ⟨r, -, -, -, rs⟩ := h.wire x.1
  have sz : Full.Sized d (dotOf a b s) := by
    refine ⟨by simp only [dotOf, List.forall_mem_cons, w h1.1, w h1.2.1, w h1.2.2.1, w h1.2.2.2.1]; exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, nofun⟩, ?_⟩
    simp only [dotOf, view, Build.wire, node, e, w h1.2.2.1]
    exact (show c.plan.nodes.val[a.wire.val]!.ring = _ from r) ▸ x.2.2.2
  have rm := room_le rs (s.rows * s.cols * s.outer + 1)
  have sp : Full.room (n.ring a.wire) (s.rows * s.cols * s.outer + 1) ≤ s.rows * s.cols * s.outer + 1 := by
    rcases rs with o | o | o <;> simp [o, Full.room, Build.room]; omega
  have p1 : s.rows * s.cols ≤ s.rows * s.cols * s.outer := Nat.le_mul_of_pos_right _ h1.1.1
  have p2 : s.cols ≤ s.rows * s.cols := Nat.le_mul_of_pos_left _ h1.2.1.1
  refine ⟨sz, ?_, ?_, w h1.2.2.1, ?_, ?_⟩
  · rw [Full.lanes, if_pos sz]; simp only [dotOf, w h1.1, w h1.2.1, w h1.2.2.1]; exact lane h2
  · simp only [Full.dotCost, dotOf, view, Build.wire, r, w h1.1, w h1.2.1, w h1.2.2.1, w h1.2.2.2.1, Sizes.price, Nat.succ_mul, Nat.mul_assoc] at *
    omega
  all_goals simp only [dotOf, w h1.2.1, w h1.2.2.1, Sizes.price]; omega

variable [X : seed_engine.Ext] (W : Words64)
include W
theorem input_law (j a r) (hj : j < 32) (ha : a < lanes) (hr : r < late) : (sight aes).Makes n (a + a / 64) (Build.input j .Bit a r) fun w =>
    (n.sends r).Adds w ⟨.Bit, a, r, .input, .free, word32 (2 ^ j), false⟩ := fun c z h hz => by
  have f := h.firm.1.need ((.Bit : seed_engine.program.Ring) = .Bit ∨ (.Bit : seed_engine.program.Ring) = .Residue)
  obtain ⟨m, n', t, a⟩ := Shows.maskedOne rfl f (Shows.masked h hz (.first (.input (word j) .Bit (word a) (word r))) (served (.inl rfl))
    (by simp only [Call.cost, Build.Call.cost, lane ha, round hr, Full.room, Build.room]; unfold lanes late at *; simp; omega)
    (by simp only [Call.adds, lane ha, Full.room, Build.room]; simp; omega) ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩ f ⟨rfl, rfl⟩
    (Build.bare (word r) (.Input (word j)) .Bit (word a) (Build.one (word j))) (.Known (word j) 0#u32) (Build.one (word j)) 0#u32
    id [] (by simp only [Call.next, Full.input, Full.entered, Full.masked, id]) (fun _ => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => .inl⟩) (same_ahead' c)
    (y := ⟨.Bit, a, r, .input, .free, word32 (2 ^ j), false⟩)
    ⟨Eq.refl _, lane ha, round hr, .inl rfl, ha, rfl⟩
    (.inr ⟨rfl, by simp only [Build.one, small (show j < 2 ^ 32 by omega), Nat.mod_eq_of_lt hj, Build.set, word32], Eq.refl _, word j, Eq.refl _⟩)
    fun _ h => absurd h List.not_mem_nil)
  exact ⟨_, _, n', made ⟨hj, ha, hr⟩ ((firstCalls_holds W c).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ m), t, a⟩
omit X W in
theorem Shows.keeps (h : Shows c n z) (hz : z + (64 + k) ≤ room) {l a U} (hn : n.Names l a) (also) (x : Call) (ok : x.Ok c)
    (h1 : x.cost c ≤ 2 ^ 28 + 2 ^ 26 + (64 + k)) (h2 : x.adds c ≤ 64 + k) (u : Usual x) (e : x.next c = (Full.keepIn (form l a) U 0#usize also c).2) :
    ∃ b s, b.plan.nodes = c.plan.nodes ∧ Firm b (2 ^ 28 + 2 ^ 26 + z) ∧ (Full.keepIn (form l a) U 0#usize also c).1 = Build.vec (maskedIn s .All 0#u32 also b).1 ∧
      let ws := (maskedIn s .All 0#u32 also b).1
      May c x ∧ ws.length = (Batch.listed also.val).length + 1 ∧ ws.Nodup ∧ (∀ w ∈ ws, n.node w = none) ∧
        Shows (x.next c) { (n.sends (n.kept l a).ready).tick with node := fun w => if w ∈ ws then some (n.kept l a) else n.node w } (z + (64 + k)) := by
  obtain ⟨f1, f2, -, f4, f5, f6, f7, f8, f9⟩ := h.formed hn
  unfold Full.keepIn at e ⊢
  dsimp only at e ⊢
  generalize (Full.Shaped c (form l a) ∧ _) = p at e ⊢
  refine ⟨Build.need c p, Full.sends c .Kept (form l a) U 0#usize, rfl, h.firm.1.need p, rfl, h.masked hz x ok h1 h2 u (h.firm.1.need p) ⟨rfl, rfl⟩ _ _ _ _
    (Full.addRow _) [_] (e.trans (by rw [Build.addLine, Full.addRow])) (one_row _) (same_ahead' c)
    ⟨f4, f5, by rw [← f6]; exact (small (by simp; omega)).trans (by simp), f8, f7, rfl⟩ (.inl rfl) fun L hL => ?_⟩
  have o := List.mem_singleton.1 hL
  refine ⟨fun w hw => ?_, by rw [o]; nofun⟩
  rw [o, Full.line_wires _ _ _ _ _ _ _ [] (by simp), ((h.firm.1.need p).maskedIn_grows ..).2.2.2.2, f2] at hw
  simp only [nats, Option.toList, List.map_cons, List.map_nil, List.append_nil, List.mem_append, List.mem_singleton, List.mem_map] at hw
  rcases hw with ⟨v, hv, rfl⟩ | rfl
  · exact .inr ⟨v, rfl, hn.2.2 v hv, (one_le hv).trans ((Nat.le_succ _).trans (le_max_right ..))⟩
  · exact .inl (small (by have := h.firm.1.lengths; have := h.firm.2; have := Proof.listed_le also.val; simp; omega))
theorem keep_law (l a U) (hn : n.Names l a) : (sight aes).Makes n ((n.kept l a).price l.length) (Build.keep l a U) fun w =>
    (n.sends (n.kept l a).ready).Adds w (n.kept l a) := fun c z h hz => by
  obtain ⟨f1, -, f3, f4, f5, -, f7, f8, -⟩ := Shows.formed h hn
  have r := room_le f8 (n.kept l a).count
  obtain ⟨b, s, e, f, -, t⟩ := Shows.keeps h hz (U := U) hn 0#u32 (.first (.keep (form l a) U 0#usize)) f3
    (by simp only [Call.cost, Build.Call.cost, f1, f4, f5, Node.price, starWires, form, Nat.succ_mul] at *; unfold lanes at f7; simp; omega)
    (by simp only [Call.adds, f1, f4, f5, Node.price]; omega) ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩ rfl
  obtain ⟨m, n', t, a⟩ := Shows.maskedOne e f t
  exact ⟨_, _, n', made (hn.2.1.trans (by decide)) ((firstCalls_holds W c).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ m), t, a⟩
theorem keepIn_law (l a U slots) (hn : n.Names l a) : let y := n.kept l a
    (sight aes).Makes n (y.price (l.length + 1) + 33 * span y.ring y.count + 128) (Build.keepIn l a U slots) fun ws n' =>
      ws.length = 1 + card slots ∧ ws.Nodup ∧ (∀ w ∈ ws, n.node w = none) ∧
        n' = { (n.sends (n.kept l a).ready).tick with node := fun w => if w ∈ ws then some (n.kept l a) else n.node w } := fun c z h hz => by
  obtain ⟨f1, -, f3, f4, f5, -, f7, f8, -⟩ := Shows.formed h hn
  have r := room_le f8 (n.kept l a).count
  have cost : Call.cost c (.keepIn (form l a) U 0#usize slots) ≤
      64 + ((n.kept l a).price (l.length + 1) + 33 * span (n.kept l a).ring (n.kept l a).count + 128) := by
    simp only [Call.cost, Build.Call.cost, f1, f4, f5, Node.price, starWires, form, Nat.add_assoc l.length] at *; simp; omega
  obtain ⟨b, s, -, -, e, m, t1, t2, t3, t4⟩ := Shows.keeps h hz (U := U) hn slots (.keepIn (form l a) U 0#usize slots) f3 (by omega) cost
    ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩ rfl
  have := Proof.listed_le slots.val
  refine ⟨_, _, _, run_map.2 ⟨_, _, made (hn.2.1.trans (by decide)) ((laterCalls_holds W c).2.2.2.2.1 _ _ _ _ m), ?_⟩, t4, t1.trans (Nat.add_comm ..), t2, t3, rfl⟩
  exact Prod.ext ((Build.vec_val (by rw [t1]; omega)).symm.trans (congrArg (·.val) e.symm)) rfl
theorem keepDot_law (a b s U r) (hd : n.Dots a b s) (hr : r < late) : let k := max (n.ready [a.wire, b.wire]) r + 1
    (sight aes).Makes n s.price (Build.keepDot a b s U r) fun w =>
      (n.sends k).Adds w ⟨n.ring a.wire, s.rows * s.cols * s.outer, k, .kept, .dot a b s none, 0#u32, false⟩ := fun c z h hz => by
  obtain ⟨d1, d2, d3, -⟩ := Shows.dot h hd rfl
  have has : ∀ w ∈ [a.wire, b.wire], n.Has w := by simp [hd.1, hd.2.1]
  have := Shows.ready_le h has
  obtain ⟨r1, -, -, -, r2⟩ := Shows.wire h hd.1
  have f := h.firm.1.need (Full.Dotted c (dotOf a b s) none ∧ Build.Panel c U True ∧ Full.Lies c (Full.dotPlace c .Kept (dotOf a b s) none U (word r)))
  obtain ⟨m, n', t, x⟩ := Shows.maskedOne rfl f (Shows.masked h hz (.keepDot (dotOf a b s) U (word r)) ⟨h.plan.2 _ hd.1, h.plan.2 _ hd.2.1⟩
    (by simp only [Call.cost, round hr]; unfold late at hr; omega) (by simp only [Call.adds]; omega) ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩ f
    ⟨rfl, rfl⟩ (Full.dotPlace c .Kept (dotOf a b s) none U (word r)) .All 0#u32 0#u32 (Full.addRow _) [_] (by simp only [Call.next, Full.keepDot, Full.masked]; rfl) (one_row _) (same_ahead' c)
    (y := ⟨n.ring a.wire, s.rows * s.cols * s.outer, max (n.ready [a.wire, b.wire]) r + 1, .kept, .dot a b s none, 0#u32, false⟩)
    ⟨r1, d2, by
      show (word (max (Full.dotReady c _ none) (word r).val + 1)).val = _
      rw [Full.dotReady, if_pos d1, round hr]
      exact (congrArg (fun x => (word (max x r + 1)).val) (Shows.most h has)).trans (small (by unfold late at hr; omega)), r2, hd.2.2.1.2.1, rfl⟩
    (.inl rfl) fun L hL => ⟨fun w hw => by
      simp only [List.mem_singleton.1 hL, lineWires, Full.lone, formWires, nats, Build.vec_nil] at hw
      simp at hw
      rcases hw with rfl | rfl | rfl
      · exact .inl (small (by have := h.firm.1.lengths; have := h.firm.2; simp; omega))
      · exact .inr ⟨a.wire, rfl, hd.1, (one_le (l := [a.wire, b.wire]) (by simp)).trans (by simp only; omega)⟩
      · exact .inr ⟨b.wire, rfl, hd.2.1, (one_le (l := [a.wire, b.wire]) (by simp)).trans (by simp only; omega)⟩,
      by rw [List.mem_singleton.1 hL]; nofun⟩)
  exact ⟨_, _, n', made ⟨hd.2.2.1, hr⟩ ((laterCalls_holds W c).2.2.2.2.2.2.2.1 _ _ _ m), t, x⟩
theorem open_law (l a U r) (hn : n.Names l a) (hr : r < late) : let y := n.kept l a
    (sight aes).Makes n (y.price (l.length + 1)) (Build.open l a U r) fun u =>
      (n.sends (max y.ready (r + 1))).Shows u ⟨y.ring, y.count, max y.ready (r + 1), true, y.rule⟩ := fun c z h hz => by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := Shows.formed h hn
  have r' := room_le f8 (n.kept l a).count
  obtain ⟨m, t0, -, -, -, -, -, t⟩ := Shows.told h hz (.first (.open (form l a) U (word r))) f3
    (by simp only [Call.cost, Build.Call.cost, f1, f4, f5, Node.price, starWires, form, round hr, Nat.add_assoc l.length] at *; unfold late at hr; unfold lanes at f7; simp; omega)
    (by simp only [Call.adds, f1, f5, Node.price, Nat.add_assoc l.length, Nat.reduceAdd]; omega) ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩ (Full.sends c .Open (form l a) U (word r)) ⟨rfl, rfl, rfl, rfl, rfl⟩
    (same_ahead' c) (y := ⟨(n.kept l a).ring, (n.kept l a).count, max (n.kept l a).ready (r + 1), true, (n.kept l a).rule⟩)
    ⟨f4, f5, by
      show (word (max _ (word r).val + 1)).val = _
      rw [round hr, small (by unfold late at hr; omega)]; simp only; omega, f7, rfl, rfl, rfl, .inl rfl⟩
    fun L hL => (of_snoc hL).imp id fun o => ⟨fun w hw => by
      rw [o, Full.line_wires _ _ _ _ _ _ _ [] (by simp), f2] at hw
      simp only [nats, Option.toList, List.map_nil, List.append_nil, List.mem_map] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact ⟨v, rfl, hn.2.2 v hv, (one_le hv).trans ((Nat.le_succ _).trans (le_max_left ..))⟩, by rw [o]; rfl⟩
  exact ⟨_, _, _, made ⟨hn.2.1.trans (by decide), hr⟩ ((firstCalls_holds W c).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ m), t, t0, rfl⟩
theorem openParts_law (l U r) (h0 : l ≠ []) (h1 : l.length < lanes) (h2 : ∀ w ∈ l, n.Has w) (hr : r < late) : let k := max (n.ready l) r + 1
    (sight aes).Makes n (l.length + 2 * n.count l.head! + r) (Build.openParts l U r) fun u =>
      (n.sends k).Shows u ⟨n.ring l.head!, n.count l.head!, k, true, .sum l⟩ := fun c z h hz => by
  have v : (slice l).val = l := slice_val (h1.le.trans lanes_le)
  have := Shows.ready_le h h2
  obtain ⟨w, rest, rfl⟩ := List.exists_cons_of_ne_nil h0
  obtain ⟨a1, a2, -, a4, -⟩ := Shows.wire h (h2 w (by simp))
  have cost : Call.cost c (.openParts (w :: rest) U (word r)) ≤ 64 + ((w :: rest).length + 2 * n.count w + r) := by
    simp only [Call.cost, round hr, List.getElem!_cons_zero, Build.wire, a2]; omega
  obtain ⟨m, t0, -, -, -, -, -, t⟩ := Shows.told h hz (.openParts (w :: rest) U (word r)) ⟨h0, fun x m => h.plan.2 _ (h2 x m)⟩
    (cost.trans (Nat.le_add_left ..)) cost ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
    (same_ahead' c) (y := ⟨n.ring w, n.count w, max (n.ready (w :: rest)) r + 1, true, .sum (w :: rest)⟩)
    ⟨a1, a2, by
      show (word (max (word r).val _ + 1)).val = _
      simp only [Build.wire]
      rw [round hr, Shows.most h h2, small (by unfold late at hr; omega), max_comm], a4, rfl, rfl, rfl, .inl rfl⟩
    fun L hL => (of_snoc hL).imp id fun o => ⟨fun x hx => by
      simp only [o, lineWires, Full.lone, formWires, nats, Build.vec_nil] at hx
      simp at hx
      have : ∃ y ∈ w :: rest, y.val = x := by
        rcases hx with rfl | ⟨y, hy, rfl⟩
        exacts [⟨w, by simp, rfl⟩, ⟨y, by simp [Full.mem_vec hy], rfl⟩]
      obtain ⟨y, hy, rfl⟩ := this
      exact ⟨y, rfl, h2 y hy, (one_le hy).trans (by simp only; omega)⟩, by rw [o]; rfl⟩
  rw [← v] at m t
  exact ⟨_, _, _, made ⟨h1, hr⟩ ((laterCalls_holds W c).2.2.2.2.2.1 _ _ _ m), by rw [v] at t ⊢; exact t, t0, rfl⟩
theorem openDot_law (a b s e U r) (hd : n.Dots a b s) (he : n.Has e) (hr : r < late) : let k := max (n.ready [a.wire, b.wire, e]) r + 1
    (sight aes).Makes n s.price (Build.openDot a b s e U r) fun u =>
      (n.sends k).Shows u ⟨n.ring a.wire, s.rows * s.cols * s.outer, k, true, .dot a b s (some e)⟩ := fun c z h hz => by
  obtain ⟨d1, d2, d3, -⟩ := Shows.dot h hd rfl
  have has : ∀ w ∈ [a.wire, b.wire, e], n.Has w := by simp [hd.1, hd.2.1, he]
  have := Shows.ready_le h has
  obtain ⟨m, t0, -, -, -, -, -, t⟩ := Shows.told h hz (.openDot (dotOf a b s) (some e) U (word r))
    ⟨⟨h.plan.2 _ hd.1, h.plan.2 _ hd.2.1⟩, fun _ o => Option.some.inj o ▸ h.plan.2 _ he⟩
    (by simp only [Call.cost, round hr]; unfold late at hr; omega) (by simp only [Call.adds]; omega) ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
    (same_ahead' c) (y := ⟨n.ring a.wire, s.rows * s.cols * s.outer, max (n.ready [a.wire, b.wire, e]) r + 1, true, .dot a b s (some e)⟩)
    ⟨(Shows.wire h hd.1).1, d2, by
      show (word (max (Full.dotReady c _ (some e)) (word r).val + 1)).val = _
      rw [Full.dotReady, if_pos d1, round hr]
      exact (congrArg (fun x => (word (max x r + 1)).val) (Shows.most h has)).trans (small (by unfold late at hr; omega)),
      hd.2.2.1.2.1, rfl, rfl, rfl, .inl rfl⟩
    fun L hL => (of_snoc hL).imp id fun o => ⟨fun x hx => by
      simp only [o, lineWires, Full.lone, formWires, nats, Build.vec_nil] at hx
      simp at hx
      have : ∃ y ∈ [a.wire, b.wire, e], y.val = x := by
        rcases hx with rfl | rfl | rfl
        exacts [⟨e, by simp, rfl⟩, ⟨a.wire, by simp, rfl⟩, ⟨b.wire, by simp, rfl⟩]
      obtain ⟨y, hy, rfl⟩ := this
      exact ⟨y, rfl, has y hy, (one_le hy).trans (by simp only; omega)⟩, by rw [o]; rfl⟩
  exact ⟨_, _, _, made ⟨hd.2.2.1, hr⟩ ((laterCalls_holds W c).2.2.2.2.2.2.2.2 _ _ _ _ m), t, t0, rfl⟩
theorem sum_law (U a r) (ha : a < lanes) (hr : r < late) : (sight aes).Makes n a (Build.sum U a r) fun y n' => n.sum y.1 = none ∧
    Net.Shows { n.sends r with sum := update n.sum y.1 (some (a, r)) } y.2 ⟨.Residue, a, r, true, .free⟩ n' := fun c z h hz => by
  obtain ⟨m, t0, -, t1, t2, t3, -, t⟩ := Shows.told h hz (.first (.sum U (word a) (word r))) trivial
    (by simp only [Call.cost, Build.Call.cost, lane ha, round hr]; unfold late at hr; omega) (by simp only [Call.adds, lane ha]; omega)
    ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ (same_ahead' c) (y := ⟨.Residue, a, r, true, .free⟩)
    ⟨rfl, lane ha, round hr, ha, rfl, rfl, rfl, .inr rfl⟩ fun _ => .inl
  refine ⟨_, _, _, made ⟨ha, hr⟩ ((firstCalls_holds W c).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ m),
    t.sum (word c.plan.steps.val.length) (a, r) ?_, by_contra fun o => ?_, t0, rfl⟩
  · rw [IsPlace, t1, t2]; exact ⟨⟨t3, rfl, rfl, lane ha⟩, round hr⟩
  · obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 o
    exact absurd (h.plan.1.sums _ y e).1.1 (not_lt.2 t2.ge)

end Refine.Yedoma.Joined

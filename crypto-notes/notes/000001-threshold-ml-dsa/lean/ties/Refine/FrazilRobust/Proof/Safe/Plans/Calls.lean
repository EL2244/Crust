import Refine.FrazilRobust.Proof.Safe.Plans.State
import Refine.Frazil.Statement.Script
import Refine.SeedEngine.Proof.Plan.Calls
/-! # The calls of the scripts return and break no rule -/
noncomputable section
namespace Refine.RobustPlans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region Line)
open Refine.SeedEngine.Batch.Build (word vec snoc most card)
open Refine.SeedEngineFirm (span)
open Refine.SeedEngineFirm.Builder (Built May Call)
open Refine.Frazil (Script.source Script.given Script.low Script.keep Script.keepUnder Script.opens Script.output Script.turnTo Script.readyAt)
open Refine.SeedEngineFirm (Builder.source Builder.keep Builder.keepUnder Builder.open)
set_option maxRecDepth 8000
variable {c c' : Program} {n k K : ℕ} {U V : U32} {f : Form} {ring : Ring}

/-- The calls that the scripts make. -/
structure Made (c : Program) : Prop where
  turnTo : ∀ s, May c (.old (.first (.turnTo s))) → Program.turn_to c s = ok (Build.turnTo s c)
  output : ∀ w, May c (.old (.first (.output w))) → Program.output c w = ok (Build.output w c)
  source : ∀ y r k, May c (.old (.first (.source y r k))) → Program.source c y r k = ok (Builder.source y r k c)
  given : ∀ r k t U, May c (.old (.first (.given r k t U))) → Program.given c r k t U = ok (Full.given r k t U c)
  keep : ∀ f U t, May c (.old (.first (.keep f U t))) → Program.keep c f U t = ok (Builder.keep f U t c)
  opens : ∀ f U t, May c (.old (.first (.open f U t))) → Program.open c f U t = ok (Builder.open f U t c)
  sumOf : ∀ (l : Slice _) b, May c (.old (.first (.sumOf l.val b))) → Program.sum_of c l b = ok (Build.sumOf l.val b c)
  checkRing : ∀ b, May c (.old (.first (.checkRing b))) → Program.check_ring c b = ok (Build.checkRing b c)
  low : ∀ a, May c (.old (.first (.low a))) → Program.low c a = ok (Build.low a c)
  keepUnder : ∀ f U t w, May c (.old (.first (.keepUnder f U t w))) → Program.keep_under c f U t w = ok (Builder.keepUnder f U t w c)
theorem made (E : Engine) (W : Words64) (c : Program) : Made c := by
  obtain ⟨a1, a2, a3, -, a5, -, -, -, -, -, -, -, -, a14, a15, -, -, -, -, -, -, -, -, a24, -, -, b1, b2, b3⟩ := E.first W c
  exact ⟨a1, a2, a3, a5, a14, a15, a24, b1, b2, b3⟩

/-! ## Forms and places -/
/-- The form names live wires of this ring and count. -/
structure Names (c : Program) (f : Form) (ring : Ring) (k : ℕ) : Prop where
  some : formWires f ≠ []
  wires : ∀ w ∈ formWires f, Build.Has c w ∧ IsWire c.plan w ring k ∧ (node c.plan w).slot = c.slot ∧ (node c.plan w).sealed = false
theorem Names.head (h : Names c f ring k) : (Build.head c f).ring = ring ∧ (Build.head c f).count.val = k ∧ (Build.head c f).slot = c.slot :=
  let ⟨_, a, b, _⟩ := h.wires _ (bang_mem (List.length_pos_iff.2 h.some)); ⟨a.2.1, a.2.2, b⟩
theorem Names.shaped (h : Names c f ring k) (s : Short c) : Full.Shaped c f := fun w hw =>
  let ⟨_, a, b, d⟩ := h.wires w hw
  ⟨a.2.1.trans h.head.1.symm, UScalar.eq_of_val_eq (a.2.2.trans h.head.2.1.symm),
    .inr (by rw [Build.wire, wval (by have := a.1; have := s.1; omega)]; exact b), b.trans h.head.2.2.symm, d⟩
/-- The program inside a call on a form, and the place that the call adds. -/
def inner (c : Program) (f : Form) (U : U32) : Program :=
  { Build.need c (Build.Starred c f ∧ (f.star.isSome → Build.Panel c U True)) with
    packs := c.packs && decide (SeedEngineFirm.Builder.Spans c (Build.head c f).slot) }
def later (c : Program) (f : Form) : Usize := word (max (0#usize).val (most ((starWires f).map fun w => (node c.plan w).ready.val)))
def placeOf (c : Program) (kind : seed_engine.program.Kind) (f : Form) (U : U32) : Step := Full.sends (inner c f U) kind f U (later c f)
theorem open_adds (h : Short c) (f U) : let s := placeOf c .Open f U; let u := word c.plan.publics.val.length; let a := Builder.open f U 0#usize c
    a.1 = u ∧ Adds c a.2 [] [⟨s.ring, s.count, s.round, false⟩] [{ s with «public» := some u }]
      [⟨s.ring, s.count, f, none, some u, some s.slot, Build.ruled 1, none, vec [], 0#usize⟩] ∧
    ((inner c f U).refused = false → Full.Shaped c f ∧ Build.Panel c U (f.products.val ≠ []) ∧ Full.Lies c s →
      0 < s.round.val ∧ 0 < s.count.val ∧ U.val ≠ 0 ∧ Build.Within U c.plan.parties.preparers → a.2.refused = false) :=
  ⟨rfl, (((told_adds (c := inner c f U) h _ _).line (by have := h.2.2.2.1; change c.plan.lines.val.length + 1 < _; omega) ..).packed rfl :),
    fun a b d => need_ok.2 ⟨need_ok.2 ⟨a, b⟩, d⟩⟩
theorem keep_adds (h : Short c) (f U) : let s := placeOf c .Kept f U; let k := c.plan.nodes.val.length; let a := Builder.keep f U 0#usize c
    let sl := Full.slotOf c s.ring
    a.1 = word (k + 1) ∧ ((inner c f U).refused = false → Full.Shaped c f ∧ Build.Panel c U (f.products.val ≠ []) ∧ Full.Lies c s ∧ sl = s.slot →
      0 < s.count.val → 0 < s.round.val → U.val ≠ 0 → Build.Within U c.plan.parties.preparers → a.2.refused = false) ∧
    ∃ r i, Adds c a.2 ([⟨s.ring, s.count, 0#usize, 0#u32, false, sl, false, .Drawn r i⟩] ++ [⟨s.ring, s.count, s.round, 0#u32, false, sl, false, .Shown⟩])
      [⟨s.ring, s.count, s.round, false⟩]
      [{ s with mask := some (word k), «public» := some (word c.plan.publics.val.length), out := some (word (k + 1)), also := vec [] }]
      [⟨s.ring, s.count, f, some (word (k + 1)), none, some s.slot, Build.ruled 0, none, vec [], 0#usize⟩] := by
  intro s k a sl
  obtain ⟨e, fine, r, i, A, -⟩ := masked_adds (c := inner c f U) h s (Full.Shaped c f ∧ Build.Panel c U (f.products.val ≠ []) ∧ Full.Lies (inner c f U) s ∧
    sl = s.slot ∧ ((0#u32).val = 0 ∨ (0#u32).val < 2 ^ c.plan.terms.slots.val ∧ ¬ (0#u32).val.testBit s.slot.val ∧ ¬ Full.Whole s.ring))
  refine ⟨rfl, fun x y => fine x ⟨y.1, y.2.1, y.2.2.1, y.2.2.2, .inl rfl⟩, r, i, ?_⟩
  have B := fun w => (A.line (by have := h.2.2.2.1; rw [A.lines]; change (c.plan.lines.val ++ []).length + 1 < _; simp; omega) s.ring s.count f w none
    (some s.slot) 0).packed (b := c) rfl
  exact ⟨(B none).nodes, (B none).publics, (B none).steps, by
    have := (B [word ((inner c f U).plan.nodes.val.length + 1)].head?).lines
    conv_lhs at this => rw [← e]
    exact this, (B none).same, (B none).units⟩
theorem under_eq (c : Program) (f U w) : Builder.keepUnder f U 0#usize w c = let s := placeOf c .Kept f U; let d := inner c f U
  let a := Build.low w (Build.need d (Full.Shaped d f ∧ Build.Panel d U (f.products.val ≠ []) ∧ Full.Lies d s ∧ s.ring = .Bit ∧ d.slot = s.slot ∧
    (Build.wire d w).count = s.count ∧ ∃ r i b, (Build.wire d w).op = .Drawn r i ∧ (region d.plan r.val).unit = .Number b))
  let o := Build.addNode ⟨s.ring, s.count, s.round, 0#u32, false, d.slot, false, .Shown⟩ a.2
  let p := Build.told { s with mask := some a.1, out := some o.1, read := true } o.2
  ((o.1, p.1.2), { Build.addLine s.ring s.count f (some o.1) none (some s.slot) 0 p.2 with packs := c.packs }) := rfl
theorem under_adds (h : Short c) (f U w) : let s := placeOf c .Kept f U; let k := c.plan.nodes.val.length
    Adds c (Builder.keepUnder f U 0#usize w c).2 ([⟨.Bit, (node c.plan w.val).count, (node c.plan w.val).ready, 0#u32, false, Build.slotOf c .Bit, false, .Low w⟩] ++
      [⟨s.ring, s.count, s.round, 0#u32, false, c.slot, false, .Shown⟩]) [⟨s.ring, s.count, s.round, false⟩]
      [{ s with mask := some (word k), out := some (word (k + 1)), read := true, «public» := some (word c.plan.publics.val.length) }]
      [⟨s.ring, s.count, f, some (word (k + 1)), none, some s.slot, Build.ruled 0, none, vec [], 0#usize⟩] := by
  intro s k
  obtain ⟨l1, l2, l3, l4, l5⟩ := h
  rw [under_eq]
  extract_lets d a o p
  have A : Adds d a.2 [_] [] [] [] := (node_adds (c := Build.need d _) ⟨l1, l2, l3, l4, l5⟩ _ _).needs rfl
  have e2 : k + 1 = a.2.plan.nodes.val.length := by rw [A.nodes, List.length_append]; rfl
  have B := (((A.addNode (by omega) ⟨s.ring, s.count, s.round, 0#u32, false, d.slot, false, .Shown⟩).addTold (by change c.plan.publics.val.length + 1 < _; omega)
    (by change c.plan.steps.val.length + 1 < _; omega) { s with mask := some a.1, out := some o.1, read := true }).line
    (by change c.plan.lines.val.length + 1 < _; omega) s.ring s.count f (some o.1) none (some s.slot) 0).packed (b := c) rfl
  rw [e2]
  exact B
theorem place_facts (hf : Names c f ring k) (kind U) {r : ℕ} (hr : max (Full.readyOf c f) (later c f).val = r) (h : r < 1000) : let s := placeOf c kind f U
    s.ring = ring ∧ s.count.val = k ∧ s.round.val = r + 1 ∧ s.slot = c.slot :=
  ⟨hf.head.1, hf.head.2.1, hr ▸ wval (n := max (Full.readyOf c f) (later c f).val + 1) (by omega), hf.head.2.2⟩
theorem later_zero (h : f.star = none) : (later c f).val = 0 := by rw [later, starWires, h]; exact wval (n := 0) (by norm_num)
theorem reads_eq (h : f.star = none) : reads f = formWires f := by simp [reads, starWires, h]
theorem bit_slot (c : Program) : Build.slotOf c .Bit = c.slot := by simp [Build.slotOf]
theorem slotOf_eq (h : St U c n) (ring) : Full.slotOf c ring = c.slot := by simp [Full.slotOf, h.ok.2.1.2.1]
theorem packed_lt (h : St U c n) {kind a} (e : a ∈ (placeOf c kind f V).packed) : a.val < span c.plan := by
  simp only [placeOf, Full.sends, Full.sent, Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨⟨-, p, -⟩, rfl⟩ := e
  have := of_decide_eq_true (Bool.and_eq_true_iff.1 p).2
  exact (this.resolve_left (by rw [h.ok.2.1.2.2.2.2]; nofun)).2
theorem top_last {ns us ls s} (A : Adds c c' ns us [s] ls) : s.round.val ≤ top c'.plan :=
  le_most (List.mem_map_of_mem (A.steps ▸ List.mem_append_right _ (List.mem_singleton_self _)))
theorem readyOf_le (h : St U c n) (hf : Names c f ring k) : Full.readyOf c f ≤ 180 := most_map fun w m => h.ready (hf.wires w m).1.1
/-- The panel V may send a form. -/
def Sends (c : Program) (V : U32) (products : Prop) : Prop := V.val ≠ 0 ∧ Build.Within V c.plan.parties.preparers ∧ Build.Panel c V products
theorem Sends.same {q} (h : Sends c V q) (e : shell c' = shell c) : Sends c' V q := (e ▸ h : Sends (shell c') V q)
theorem St.sends (h : St U c n) (q : Prop) : Sends c U q := by
  obtain ⟨a, b, d⟩ := h.ok.2.1.1
  exact ⟨b, by rw [a]; exact Nat.and_self _, by unfold Build.Panel; split <;> omega⟩
theorem St.inner (h : St U c n) (hf : Names c f ring k) (st : f.star = none) (r : ring = .Bit ∨ Build.Binary ring) : (inner c f V).refused = false :=
  need_ok.2 ⟨h.ok.1, ⟨by rw [hf.head.1]; rcases r with rfl | ⟨_, rfl⟩ <;> simp [Build.Inner], by simp [st]⟩, by simp [st]⟩
theorem St.lies (h : St U c n) {s : Step} (r : s.ring = .Bit ∨ Build.Binary s.ring) : Full.Lies c s :=
  .inr (.inr ⟨h.ok.2.1.2.1, by rcases r with r | ⟨_, r⟩ <;> simp [r, Full.Whole]⟩)
theorem Names.line (hf : Names c f ring k) (h : St U c n) (st : f.star = none) {ns us ss ls} (A : Adds c c' ns us ss ls) {s : Step} (e : s.ring = ring ∧ s.count.val = k)
    (sl : s.slot = c.slot) {w u r} (p : (w.isSome ∨ u.isSome) ∧ (∀ x ∈ w, x.val < c'.plan.nodes.val.length) ∧ ∀ x ∈ u, x.val < c'.plan.publics.val.length) :
    LineOk c'.plan ⟨s.ring, s.count, f, w, u, Option.some s.slot, r, none, vec [], 0#usize⟩ :=
  ⟨⟨hf.some, st, rfl, nil_val⟩, ⟨_, rfl, by rw [sl, terms_eq A.same.1]; exact h.ok.2.2.2, fun x m =>
    ⟨by rw [e.1, e.2]; exact A.grows.isWire (hf.wires x m).2.1, by rw [A.old (hf.wires x m).1.1, sl]; exact (hf.wires x m).2.2.1⟩⟩, p⟩
theorem Names.named (hf : Names c f ring k) (h : St U c n) (st : f.star = none) : SeedEngineFirm.Builder.Named c f :=
  ⟨hf.some, fun w m => h.has (hf.wires w (reads_eq st ▸ m)).1⟩

variable (E : Engine) (W : Words64) (h : St U c n)
include E W h
/-! ## Wires -/
omit E W in
/-- One new wire, with no place. -/
theorem node_go {x : Call} {y : Node} {r} (A : Adds c c' [y] [] [] []) (j : Option Wire) (ok : x.Ok c) (hk : x.cost c ≤ K)
    (ek : y.count.val = k) (er : y.ready.val = r) (hy : k + 4 ≤ K) (hn : n + K < 2 ^ 31)
    (e : x.next c = c') (fine : c'.refused = false) (o : NodeOk c'.plan y) (low : ∀ w, y.op = .Low w ↔ j = some w)
    (fresh : ∀ w ∈ j, lows c.plan w = 0) (sl : y.slot = c.slot) : let w := word c.plan.nodes.val.length
    St U c' (n + K) ∧ Go (j = some ·) 0 0 c c' ∧ Live c' w y.ring k r ∧ node c'.plan w.val = y ∧ w.val = c.plan.nodes.val.length := by
  subst ek er
  obtain ⟨a, b⟩ := h.next j ok hk hn e A fine (by simp; omega) (by simpa using o) (fun w => by by_cases e : j = some w <;> simp [low, e])
    fresh (by simp) (by simp) (by simp)
  obtain ⟨d, g⟩ := Adds.last (t := []) h (by omega) A (by simp) (by simp) sl
  exact ⟨a, b, d, g, wval (by have := h.lengths; omega)⟩
theorem source_go (hr : ring = .Bit ∨ ∃ m, ring = .Z m ∧ 1 ≤ m.val ∧ m.val ≤ 22) (h0 : 0 < k) (hk : k + 2 * Build.room ring k + 4 ≤ K) (hn : n + K < 2 ^ 31) :
    Script.source ring k c ⦃ w c' => St U c' (n + K) ∧ Still 0 0 c c' ∧ Live c' w ring k 0 ∧ Sourced c'.plan w ∧
      (Build.Binary ring → Fresh c'.plan w) ∧ c.plan.nodes.val.length ≤ w.val ⦄ := by
  have v : (word k).val = k := wval (by omega)
  have ok : (Call.old (.first (.source .All ring (word k)))).Ok c := by
    rcases hr with rfl | ⟨m, rfl, a⟩
    exacts [.inl (.inl (.inl rfl)), .inr ⟨m, rfl, by omega⟩]
  have ck : (Call.old (.first (.source .All ring (word k)))).cost c ≤ K := by
    have : Full.room ring k = Build.room ring k := by rcases hr with rfl | ⟨m, rfl, -⟩ <;> simp [Full.room]
    simp only [Call.cost, Full.Call.cost, Build.Call.cost, v]; omega
  obtain ⟨-, fine, r, i, A, a, b, d⟩ := drawn_adds (h.short (by omega)) .Source ring (word k) _ (.inr (.inr ⟨rfl, h.ok.2.1.2.2.2.2⟩))
  obtain ⟨s, g, l, e, z⟩ := node_go h A none ok ck v (r := 0) rfl (by omega) hn rfl (fine.2 ⟨⟨h.ok.1, .inl rfl⟩, v.symm ▸ h0⟩)
    ⟨⟨rfl, Nat.zero_le _⟩, hr.imp_right fun ⟨m, a, b⟩ => ⟨m, a, b.2⟩, nofun, nofun, fun _ _ m e1 e2 => by
      cases e1; cases e2; exact ⟨a, _, d.trans (by simp [Full.unitOf, Build.unitOf]; rfl)⟩⟩ (by simp) (by simp) (slotOf_eq h _)
  refine of_eq ((made E W c).source _ _ _ (h.may ok ck hn)) ⟨s, g.weaken nofun le_rfl le_rfl, l, ⟨l.1.1, r, i, congrArg (·.op) e, a, b⟩,
    fun t => ⟨⟨l.1.1, (congrArg (·.ring) e).symm ▸ t, by erw [e]; nofun⟩, List.length_eq_zero_iff.2 (List.filter_eq_nil_iff.2 fun x m t => ?_),
      fun L m r => ?_⟩, z.ge⟩
  · erw [A.nodes] at m
    rcases List.mem_append.1 m with m | m
    · have := ((h.nodes x m).low _ (of_decide_eq_true t)).1
      exact absurd z this.ne
    · rw [List.mem_singleton.1 m] at t; simp at t
  · erw [A.lines, List.append_nil] at m
    exact absurd z ((h.lines L m).reads r).ne
theorem given_go {r : ℕ} (h0 : 0 < k) (hr : r ≤ top c.plan) (hk : k + 200 ≤ K) (hn : n + K < 2 ^ 31) :
    Script.given (.Z 22#usize) k r c ⦃ w c' => St U c' (n + K) ∧ Still 0 0 c c' ∧ Live c' w (.Z 22#usize) k r ∧ (node c'.plan w.val).op = .Given ⦄ := by
  have t := h.top
  have v : (word k).val = k := wval (by omega)
  have v' : (word r).val = r := wval (by omega)
  have ok : (Call.old (.first (.given (.Z 22#usize) (word k) (word r) 0#u32))).Ok c := .inr ⟨_, rfl, by decide⟩
  have ck : (Call.old (.first (.given (.Z 22#usize) (word k) (word r) 0#u32))).cost c ≤ K := by
    simp only [Call.cost, Full.Call.cost, Build.Call.cost, v, v']; omega
  have A := node_adds (h.short (by omega)) ⟨.Z 22#usize, word k, word r, 0#u32, false, Full.slotOf c (.Z 22#usize), false, .Given⟩
    ((0#u32).val = 0 ∨ seed_engine.program.Ring.Z 22#usize = .Bit)
  obtain ⟨s, g, l, e, -⟩ := node_go h A none ok ck v v' (by omega) hn rfl (need_ok.2 ⟨need_ok.2 ⟨h.ok.1, .inl rfl⟩, v.symm ▸ h0⟩)
    ⟨⟨rfl, v'.trans_le (hr.trans A.grows.top)⟩, .inr ⟨_, rfl, by decide⟩, fun _ => ⟨rfl, rfl⟩, nofun, nofun⟩ (by simp) (by simp) (slotOf_eq h _)
  exact of_eq ((made E W c).given _ _ _ _ (h.may ok ck hn)) ⟨s, g.weaken nofun le_rfl le_rfl, l, congrArg (·.op) e⟩
theorem low_go {a : Wire} {m} (ha : Live c a (.Z m) k 0) (sa : Sourced c.plan a) (h0 : 0 < k) (fr : lows c.plan a = 0) (hk : k + 4 ≤ K) (hn : n + K < 2 ^ 31) :
    Script.low a c ⦃ w c' => St U c' (n + K) ∧ Go (a = ·) 0 0 c c' ∧ Live c' w .Bit k 0 ⦄ := by
  have ok : (Call.old (.first (.low a))).Ok c := h.has ha.1
  have ck : (Call.old (.first (.low a))).cost c ≤ K := by simp only [Call.cost, Full.Call.cost, Build.Call.cost]; omega
  have A := node_adds (h.short (by omega)) ⟨.Bit, (node c.plan a.val).count, (node c.plan a.val).ready, 0#u32, false, Build.slotOf c .Bit, false, .Low a⟩
    (Build.Binary (Build.wire c a).ring ∧ (Build.wire c a).sealed = false ∧ Build.Here c a)
  obtain ⟨s, g, l, -⟩ := node_go h A (some a) ok ck ha.2.1.2.2 ha.2.2.1 hk hn rfl
    (need_ok.2 ⟨need_ok.2 ⟨h.ok.1, ⟨m, ha.2.1.2.1⟩, (h.node ha.1.1).plain.1, .inr ha.2.2.2⟩, ha.2.1.2.2 ▸ h0⟩)
    ⟨⟨rfl, ha.2.2.1.trans_le (Nat.zero_le _)⟩, .inl rfl, nofun, fun _ e => by
      cases e; obtain ⟨x, r, i, y, -⟩ := A.grows.sourced sa; exact ⟨x, r, i, y⟩, nofun⟩ (by simp) (by simpa using fr) (bit_slot c)
  exact of_eq ((made E W c).low _ (h.may ok ck hn))
    ⟨s, g.weaken (fun _ _ e => Option.some.inj e) le_rfl le_rfl, l⟩
theorem sumOf_go {l : Slice Wire} (one : Bool) (h0 : l.val ≠ []) (hl : ∀ w ∈ l.val, ∃ r, Live c w .Bit k r) (k0 : 0 < k)
    (hk : l.val.length + 1 ≤ K ∧ k + 4 ≤ K) (hn : n + K < 2 ^ 31) : Program.sum_of c l one ⦃ w c' => St U c' (n + K) ∧ Still 0 0 c c' ∧
      Live c' w .Bit k (most (l.val.map fun x => (node c.plan x.val).ready.val)) ⦄ := by
  have ok : (Call.old (.first (.sumOf l.val one))).Ok c := ⟨h0, fun x hx => h.has (hl x hx).choose_spec.1⟩
  have ck : (Call.old (.first (.sumOf l.val one))).cost c ≤ K := by simp only [Call.cost, Full.Call.cost, Build.Call.cost]; omega
  have r : most (l.val.map fun x => (node c.plan x.val).ready.val) ≤ top c.plan := most_map fun w hw => (h.node (hl w hw).choose_spec.1.1).plain.2
  have v := wval (r.trans_lt (h.top.trans_lt (by norm_num : 180 < 2 ^ 32)))
  have f := (hl _ (bang_mem (List.length_pos_iff.2 h0))).choose_spec.2.1.2.2
  have A := node_adds (h.short (by omega)) ⟨.Bit, (node c.plan (l.val[0]!).val).count, word (most (l.val.map fun x => (node c.plan x.val).ready.val)),
    l.val.foldl (fun k x => k &&& (Build.wire c x).known) (Build.set (2 ^ 32 - 1)), false, Build.slotOf c .Bit, false, .Sum (vec l.val) one⟩
    (∀ x ∈ l.val, Build.IsBits c x (Build.wire c l.val[0]!).count)
  obtain ⟨s, g, x, -⟩ := node_go h A none ok ck f v hk.2 hn rfl
    (need_ok.2 ⟨need_ok.2 ⟨h.ok.1, fun x hx => let i := (hl x hx).choose_spec.2
      ⟨i.1.2.1, UScalar.eq_of_val_eq (i.1.2.2.trans f.symm), .inr i.2.2⟩⟩, f ▸ k0⟩)
    ⟨⟨rfl, v.trans_le (r.trans A.grows.top)⟩, .inl rfl, nofun, nofun, nofun⟩ (by simp) (by simp) (bit_slot c)
  exact of_eq ((made E W c).sumOf _ _ (h.may ok ck hn)) ⟨s, g.weaken nofun le_rfl le_rfl, x⟩
theorem output_go {w : Wire} (hw : Build.Has c w.val) (hn : n + 1 < 2 ^ 31) : Script.output w c ⦃ _a c' => St U c' (n + 1) ∧ Still 0 0 c c' ⦄ := by
  have l := h.lengths
  have ok : (Call.old (.first (.output w))).Ok c := h.has hw
  have e : (Build.output w c).plan.nodes.val = c.plan.nodes.val.set w.val { Build.wire c w with output := true } := vec_val (by simp; omega)
  have len : (Build.output w c).plan.nodes.val.length = c.plan.nodes.val.length := by rw [e]; simp
  have mp {β : Type} (φ : Node → β) (hφ : ∀ x, φ { x with output := true } = φ x) : (Build.output w c).plan.nodes.val.map φ = c.plan.nodes.val.map φ := by
    rw [e, List.map_set, hφ, show Build.wire c w = _ from getElem!_pos c.plan.nodes.val w.val hw.1, ← List.getElem_map φ (h := by simpa using hw.1), List.set_getElem_self]
  have g : Grows c.plan (Build.output w c).plan := ⟨fun u hu => ⟨len ▸ hu, by
    by_cases q : w.val = u <;> simp [node, e, q, hu, Build.wire]⟩, List.prefix_rfl, List.prefix_rfl, fun _ h => ⟨h, rfl⟩⟩
  have lw (y : Wire) : lows (Build.output w c).plan y = lows c.plan y := by
    have := congrArg (List.count (.Low y)) (mp (·.op) fun _ => rfl)
    simpa [lows, List.count, List.countP_map, ← List.countP_eq_length_filter, Function.comp_def, Bool.beq_eq_decide_eq] using this
  obtain ⟨k, a, d⟩ := h.built
  have u := h.mono (Nat.le_succ n)
  unfold Script.output
  refine of_eq (a := ((), Build.output w c)) (by erw [(made E W c).output _ (h.may ok le_rfl hn)]; exact map_pure _ _)
    ⟨⟨⟨n + 1, le_rfl, .call _ d ok (Nat.succ_le_succ a) hn⟩, h.ok, ⟨by rw [mp _ fun _ => rfl]; exact u.sizes.1, u.sizes.2⟩, fun x hx => ?_,
      fun s m => ⟨(h.steps s m).1, fun a ha => ?_⟩, fun L m => (h.lines L m).grows g rfl, h.publics⟩,
    g, ⟨rfl, rfl⟩, fun _ t => ⟨len ▸ t.1, t.2⟩, fun _ _ q => q, fun y _ _ => lw y, id, le_rfl, le_rfl⟩
  · obtain ⟨i, hi, rfl⟩ := bang_of hx
    have o := h.node (len ▸ hi)
    rw [show (Build.output w c).plan.nodes.val[i]! = _ from (g.node i (len ▸ hi)).2]
    exact ⟨o.plain, o.ring, o.given, fun a e => let ⟨p, q⟩ := o.low a e; ⟨len ▸ p, g.op p ▸ q⟩, o.numbers⟩
  · obtain ⟨p, q⟩ := (h.steps s m).2 a ha
    exact ⟨len ▸ p, fun y t => let ⟨o, u, v⟩ := q y (g.op p ▸ t); ⟨g.own o, (lw y).trans u, v⟩⟩
theorem turn_go {s : ℕ} (hs : s < c.plan.terms.slots.val) (hn : n + 1 < 2 ^ 31) :
    Program.turn_to c (word s) ⦃ c' => St U c' (n + 1) ∧ c' = { c with slot := word s } ⦄ := by
  have v : (word s).val = s := Nat.mod_eq_of_lt (hs.trans c.plan.terms.slots.bv.isLt)
  have ok : (Call.old (.first (.turnTo (word s)))).Ok c := v.trans_lt hs
  obtain ⟨k, a, d⟩ := h.built
  have u := h.mono (Nat.le_succ n)
  exact of_eq ((made E W c).turnTo _ (h.may ok le_rfl hn)) ⟨⟨⟨n + 1, le_rfl, .call _ d ok (Nat.succ_le_succ a) hn⟩,
    ⟨h.ok.1, h.ok.2.1, h.ok.2.2.1, ok⟩, u.sizes, h.nodes, h.steps, h.lines, h.publics⟩, rfl⟩
omit E W h in
theorem readyAt_go {u : Public} (hu : u.val < c.plan.publics.val.length) : Script.readyAt u c ⦃ a c' => c' = c ∧ a = (shown c.plan u.val).ready.val ⦄ := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists (Batch.Proof.ready_public_spec c.plan u hu)
  unfold Script.readyAt Program.ready_public
  exact of_eq (a := (_, c)) (by rw [e]; exact map_pure _ _) ⟨rfl, rfl⟩

/-! ## Places -/
variable (hf : Names c f ring k) (st : f.star = none) (k0 : 0 < k) (d : Full.readyOf c f + 1 ≤ 180)
include hf st k0 d
theorem opens_go {m V} (hr : ring = .Z m ∧ m.val ≤ 22) (hV : Sends c (Build.set V) (f.products.val ≠ []))
    (rows : ∀ w ∈ reads f, Own c.plan w → ∃ x, f.products.val = [(x, x)] ∧ f.linear = some x ∧ f.star = none)
    (hk : (f.products.val.length + 3) * (k + 1) + 5 ≤ K) (hn : n + K < 2 ^ 31) : Script.opens f V 0 c ⦃ u c' =>
      St U c' (n + K) ∧ Still 0 k c c' ∧ Told c'.plan u ring k (Full.readyOf c f + 1) ∧ c'.plan.lines.val ≠ [] ⦄ := by
  obtain ⟨rfl, m22⟩ := hr
  obtain ⟨s1, s2, s3, s4⟩ := place_facts hf .Open (Build.set V) (r := Full.readyOf c f) (by rw [later_zero st]; omega) (by omega)
  have sh := h.short (by omega)
  obtain ⟨e, A, fine⟩ := open_adds sh f (Build.set V)
  have ok : (Call.old (.first (.open f (Build.set V) 0#usize))).Ok c := hf.named h st
  have ck : (Call.old (.first (.open f (Build.set V) 0#usize))).cost c ≤ K := by
    simp only [Call.cost, Full.Call.cost, Build.Call.cost, hf.head.1, hf.head.2.1, starWires, st, Build.room]; simp; nlinarith
  obtain ⟨t1, t2⟩ := A.told sh.2.1 rfl
  obtain ⟨a, g⟩ := h.next none ok ck hn rfl A
    (fine (h.inner hf st (.inr ⟨_, rfl⟩)) ⟨hf.shaped sh, hV.2.2, h.lies (.inr ⟨_, s1⟩)⟩ ⟨by omega, by omega, hV.1, hV.2.1⟩)
    (by simp [weight, s2]; constructor <;> nlinarith) (by simp) (by simp) (by simp)
    (by simpa using ⟨⟨s3.trans_le d, ⟨.inr (.inl rfl), nil_val⟩, .inr ⟨m, s1, m22, rfl, nil_val⟩, fun _ => packed_lt h⟩, nofun⟩)
    (by simpa [Square] using ⟨hf.line h st A ⟨s1, s2⟩ s4 (by simpa using t1.1), rows⟩)
    (by simpa using ⟨(top_last A :), wval (by have := sh.2.1; omega)⟩)
  refine of_eq (((made E W c).opens _ _ _ (h.may ok ck hn)) :) ⟨a, g.weaken nofun (by simp [bitsOf, s1]) (by simp [wideOf, s1, s2]),
    ⟨s1 ▸ s2 ▸ t1, (congrArg (·.ready.val) t2).trans_le s3.le⟩, by erw [A.lines]; simp⟩
variable (bit : ring = .Bit) (hk : (f.products.val.length + 4) * (k + 1024) ≤ K) (hn : n + K < 2 ^ 31)
include bit hk hn
omit d in
theorem keep_run : (Call.old (.first (.keep f U 0#usize))).cost c ≤ K ∧ Script.keep f U.val c = ok (Builder.keep f U 0#usize c) := by
  subst bit
  have ck : (Call.old (.first (.keep f U 0#usize))).cost c ≤ K := by
    simp only [Call.cost, Full.Call.cost, Build.Call.cost, hf.head.1, hf.head.2.1, starWires, st, Build.room, Full.room]; simp
    have : (k + 63) / 64 ≤ k := by omega
    nlinarith
  unfold Script.keep
  rw [show Frazil.Script.set U.val = U from set_self U]
  exact ⟨ck, (made E W c).keep _ _ _ (h.may (x := .old (.first (.keep f U 0#usize))) (hf.named h st) ck hn)⟩
theorem keep_go : Script.keep f U.val c ⦃ w c' => St U c' (n + K) ∧ Still (k + 8) 0 c c' ∧ Live c' w .Bit k (Full.readyOf c f + 1) ∧
    (node c'.plan w.val).op = .Shown ⦄ := by
  subst bit
  have b1 : 4 * (k + 1024) ≤ K := (Nat.mul_le_mul_right _ (by omega)).trans hk
  have b2 : (k + 1) * (f.products.val.length + 1) ≤ K := by nlinarith
  obtain ⟨s1, s2, s3, s4⟩ := place_facts hf .Kept U (r := Full.readyOf c f) (by rw [later_zero st]; omega) (by omega)
  have sh := h.short (by omega)
  have hV := h.sends (f.products.val ≠ [])
  have ok : (Call.old (.first (.keep f U 0#usize))).Ok c := hf.named h st
  obtain ⟨ck, R⟩ := keep_run E W h hf st k0 rfl hk hn
  obtain ⟨e, fine, r, i, A'⟩ := keep_adds sh f U
  have l := sh.1
  have sl := slotOf_eq h (placeOf c .Kept f U).ring
  rw [sl] at A'
  generalize hq : Builder.keep f U 0#usize c = q at e fine A' R
  have v : (word c.plan.nodes.val.length).val = _ := wval (by omega)
  obtain ⟨x, y⟩ := Adds.last (t := [_]) h (by omega) A' (by simp) (by simp; exact v.le) rfl
  obtain ⟨a, g⟩ := h.next none ok ck hn (congrArg Prod.snd hq) A'
    (fine (h.inner hf st (.inl rfl)) ⟨hf.shaped sh, hV.2.2, h.lies (.inl s1), sl.trans s4.symm⟩ (by omega) (by omega) hV.1 hV.2.1)
    (by simp [weight, s2]; omega)
    (by simpa using ⟨⟨⟨rfl, Nat.zero_le _⟩, .inl s1, nofun, nofun, fun _ _ _ _ e => by rw [s1] at e; cases e⟩,
      ⟨⟨rfl, (top_last A' :)⟩, .inl s1, nofun, nofun, nofun⟩⟩) (by simp) (by simp)
    (fun s m => by
      rw [List.mem_singleton.1 m]
      refine ⟨⟨s3.trans_le d, ⟨.inl rfl, nil_val⟩, .inl s1, fun _ => packed_lt h⟩, ?_⟩
      rintro _ ⟨⟩
      exact ⟨v.ge, by erw [v, A'.nodes]; simp, fun w e => by erw [v, A'.new (i := 0) (by simp)] at e; cases e⟩)
    (fun L m => by
      rw [List.mem_singleton.1 m]
      exact ⟨hf.line h st A' ⟨s1, s2⟩ s4 ⟨.inl rfl, by rintro _ ⟨⟩; exact x.1.1, nofun⟩, fun w hw o => by
        simpa [Build.Binary, (hf.wires w (reads_eq st ▸ hw)).2.1.2.1] using o.2.1⟩)
    (by simpa using ⟨(top_last A' :), wval (by have := sh.2.1; omega)⟩)
  obtain ⟨_, q⟩ := q
  cases e
  exact of_eq R ⟨a, g.weaken nofun (by simp [bitsOf, s1, s2]) (by simp [wideOf, s1]), s1 ▸ s2 ▸ s3 ▸ x, congrArg (·.op) y⟩
theorem keepUnder_go {w : Wire} {m} (hw : Live c w (.Z m) k 0) (sw : Sourced c.plan w) (fw : Fresh c.plan w) : Script.keepUnder f U.val w c ⦃ u c' =>
    St U c' (n + K) ∧ Go (w = ·) (k + 8) 0 c c' ∧ IsShown c'.plan u.val .Bit k ∧ (shown c'.plan u.val).ready.val = Full.readyOf c f + 1 ⦄ := by
  subst bit
  have b1 : 4 * (k + 1024) ≤ K := (Nat.mul_le_mul_right _ (by omega)).trans hk
  have b2 : (k + 1) * (f.products.val.length + 1) ≤ K := by nlinarith
  obtain ⟨s1, s2, s3, s4⟩ := place_facts hf .Kept U (r := Full.readyOf c f) (by rw [later_zero st]; omega) (by omega)
  have sh := h.short (by omega)
  have hV := h.sends (f.products.val ≠ [])
  have ok : (Call.old (.first (.keepUnder f U 0#usize w))).Ok c := ⟨hf.named h st, h.has hw.1⟩
  have ck : (Call.old (.first (.keepUnder f U 0#usize w))).cost c ≤ K := by
    simp only [Call.cost, Full.Call.cost, Build.Call.cost, hf.head.1, hf.head.2.1, starWires, st, Build.room]; simp
    have : (k + 63) / 64 ≤ k := by omega
    nlinarith
  obtain ⟨l1, l2, l3, l4, -⟩ := id sh
  have A := under_adds sh f U w
  dsimp only at A
  generalize hs : placeOf c .Kept f U = s at s1 s2 s3 s4 A
  obtain ⟨sw1, G, i, op, -⟩ := id sw
  obtain ⟨-, nb, un⟩ := (h.node sw1).numbers G i m op hw.2.1.2.1
  have fine : (Builder.keepUnder f U 0#usize w c).2.refused = false := by
    subst hs
    rw [under_eq]
    exact need_ok.2 ⟨need_ok.2 ⟨need_ok.2 ⟨need_ok.2 ⟨need_ok.2 ⟨h.inner hf st (.inl rfl), hf.shaped sh, hV.2.2, h.lies (.inl s1), s1, s4.symm,
      UScalar.eq_of_val_eq (hw.2.1.2.2.trans s2.symm), G, i, nb, op, un⟩, ⟨m, hw.2.1.2.1⟩, (h.node sw1).plain.1, .inr hw.2.2.2⟩,
      k0.trans_eq hw.2.1.2.2.symm⟩, k0.trans_eq s2.symm⟩, (Nat.succ_pos _).trans_eq s3.symm, k0.trans_eq s2.symm, hV.1, hV.2.1⟩
  have R := (made E W c).keepUnder _ _ _ _ (h.may ok ck hn)
  have e : (Builder.keepUnder f U 0#usize w c).1.2 = word c.plan.publics.val.length := rfl
  generalize hq : Builder.keepUnder f U 0#usize w c = q at e fine A R
  have v : (word c.plan.nodes.val.length).val = _ := wval (by omega)
  obtain ⟨x, -⟩ := Adds.last h (by omega) A (by simp) (by simp; exact v.le) rfl
  obtain ⟨t1, t2⟩ := A.told l2 rfl
  obtain ⟨a, g⟩ := h.next (some w) ok ck hn (congrArg Prod.snd hq) A fine
    (by simp [weight, s2, hw.2.1.2.2]; omega)
    (by simpa using ⟨⟨⟨rfl, hw.2.2.1.trans_le (Nat.zero_le _)⟩, .inl rfl, nofun, fun _ e => by
        cases e; obtain ⟨x, r, i, y, -⟩ := A.grows.sourced sw; exact ⟨x, r, i, y⟩, nofun⟩,
      ⟨⟨rfl, (top_last A :)⟩, .inl s1, nofun, nofun, nofun⟩⟩)
    (fun y => by by_cases q : w = y <;> simp [q]) (by simpa using fw.2.1)
    (fun s m => by
      rw [List.mem_singleton.1 m]
      refine ⟨⟨s3.trans_le d, ⟨.inl (hs ▸ rfl), hs ▸ nil_val⟩, .inl s1, fun _ e => packed_lt h (hs ▸ e :)⟩, ?_⟩
      rintro _ ⟨⟩
      exact ⟨v.ge, by rw [v, A.nodes]; simp, fun y e => by erw [v, A.new (i := 0) (by simp)] at e; cases e; exact ⟨rfl, fw⟩⟩)
    (fun L m => by
      rw [List.mem_singleton.1 m]
      exact ⟨hf.line h st A ⟨s1, s2⟩ s4 ⟨.inl rfl, by rintro _ ⟨⟩; exact x.1.1, nofun⟩, fun w hw o => by
        simpa [Build.Binary, (hf.wires w (reads_eq st ▸ hw)).2.1.2.1] using o.2.1⟩)
    (by simpa using ⟨(top_last A :), wval (by omega)⟩)
  unfold Script.keepUnder
  rw [show Frazil.Script.set U.val = U from set_self U, R]
  rw [← e] at t1 t2
  exact of_eq (map_pure _ _) ⟨a, g.weaken (fun _ _ e => Option.some.inj e) (by simp [bitsOf, s1, s2]) (by simp [wideOf, s1]), s1 ▸ s2 ▸ t1,
    (congrArg (·.ready.val) t2).trans s3⟩

end Refine.RobustPlans

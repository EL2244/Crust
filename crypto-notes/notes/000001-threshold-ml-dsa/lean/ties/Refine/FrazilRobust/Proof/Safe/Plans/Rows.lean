import Refine.FrazilRobust.Proof.Safe.Plans.Laid
/-! # The rows of the run for u -/
noncomputable section
namespace Refine.RobustPlans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region Line)
open Refine.SeedEngine.Batch.Build (word vec snoc most card)
open Refine.SeedEngineFirm (span)
open Refine.SeedEngineFirm.Builder (Built May Call)
open Refine.Frazil (Script.given Script.opens Script.turnTo Script.star)
open frazil_robust.batch (Row)
open Refine.FrazilRobust (inSlotOf crew rowCalls)
open Refine.FrazilRobust.Proof (Gave)
variable {t : seed_engine.keys.Terms} {U : U32} {s : frazil_robust.items.Source} {c c' : Program} {n a : ℕ} {rs : List Row}

/-- What a run holds beside its lists, before its check. -/
def Ran (c : Program) (t : seed_engine.keys.Terms) (U : U32) : Prop := c.plan.terms = t ∧
  (c.plan.parties.preparers = U ∧ c.plan.parties.wide = U ∧ c.plan.parties.narrow = U) ∧ (c.follows = true ∧ c.packs = true ∧ c.plan.run = true) ∧
  (c.plan.ties.val = [] ∧ c.plan.numbers.val = [] ∧ c.plan.checks.val = []) ∧ (c.wide = some 17#usize ∧ c.«name» = (0#usize, 0#usize)) ∧
  (c.growth.covered.val = [] ∧ c.growth.regions.val = 0) ∧
  ∃ F, c.plan.firm = some F ∧ F.tallies.val = [] ∧ F.bare.val = [] ∧ F.audit = false ∧ F.appended = (0#usize, 0#usize)
theorem Ran.same (h : Ran c t U) (e : shell c' = shell c) : Ran c' t U := (e ▸ h : Ran (shell c') t U)
/-- The wires and the reply of a row on k attempts. -/
def RowAt (P : Plan) (k : ℕ) (r : Row) : Prop := (Gave P r.x (.Z 17#usize) (2816 * k) ∧ Gave P r.key (.Z 17#usize) 2816 ∧ Gave P r.minus (.Z 17#usize) (256 * k) ∧
  IsShown P r.shown.val (.Z 17#usize) (256 * k)) ∧ (∀ w ∈ [r.x, r.key, r.minus], (node P w.val).ready.val = 0) ∧ (shown P r.shown.val).ready.val = 1
theorem Grows.gave {P P' w r k} (g : Grows P P') (h : Gave P w r k) : Gave P' w r k := ⟨g.isWire h.1, (g.op h.1.1).trans h.2⟩
theorem Grows.rowAt {P P' k r} (g : Grows P P') (h : RowAt P k r) : RowAt P' k r := by
  obtain ⟨⟨a, b, d, e⟩, f, j⟩ := h
  simp only [List.forall_mem_cons] at f
  exact ⟨⟨g.gave a, g.gave b, g.gave d, g.isShown e⟩, by simpa [g.ready a.1.1, g.ready b.1.1, g.ready d.1.1] using f, (g.shown e.1).2 ▸ j⟩
def GivenIs (x : Node) : Prop := x.ring = .Z 17#usize ∧ x.op = .Given ∧ x.known.val = 0 ∧ x.ready.val = 0 ∧ x.sealed = false ∧ x.count.val ≤ 2 ^ 19
def OpenIs (U : U32) (s : Step) : Prop := (s.ring = .Z 17#usize ∧ s.kind = .Open ∧ s.round.val = 1 ∧ s.senders = U ∧ s.packed.isSome) ∧
  (s.mask = none ∧ s.dot = none ∧ s.parts.val = [] ∧ s.also.val = []) ∧ ∃ f ∈ s.form, f.products.val = []
def LineIs (P : Plan) (rs : List Row) (L : Line) : Prop := (L.ring = .Z 17#usize ∧ L.wire = none ∧ L.dot = none ∧ L.parts.val = [] ∧ L.«name» = 0#usize) ∧
  (∃ k ∈ L.slot, k.val < P.terms.slots.val) ∧ ∃ r ∈ rs, L.form = Script.star r.x r.key r.minus ∧ L.public = some r.shown
/-- The run after the rows rs, at a size of n at most and with a lanes at most in its places. -/
structure RSt (t : seed_engine.keys.Terms) (U : U32) (rs : List Row) (c : Program) (n a : ℕ) : Prop where
  built : ∃ k ≤ n, Built c k
  ok : c.refused = false ∧ Ran c t U ∧ c.plan.regions.val = []
  sizes : c.plan.nodes.val.length ≤ 3 * rs.length + 3 ∧ c.plan.steps.val.length = rs.length ∧ c.plan.publics.val.length = rs.length ∧
    c.plan.lines.val.length = rs.length ∧ (c.plan.steps.val.map (·.count.val)).sum ≤ a
  parts : (∀ x ∈ c.plan.nodes.val, GivenIs x) ∧ (∀ x ∈ c.plan.steps.val, OpenIs U x) ∧ (∀ L ∈ c.plan.lines.val, LineIs c.plan rs L) ∧
    (∀ u ∈ c.plan.publics.val, u.ready.val = 1) ∧ Replies c.plan
theorem RSt.short (h : RSt t U rs c n a) (hr : rs.length ≤ 11) : Short c := by have := h.sizes; simp only [Short, h.ok.2.2, List.length_nil]; omega
theorem RSt.may (h : RSt t U rs c n a) {x : Call} {K} (ok : x.Ok c) (hk : x.cost c ≤ K) (hn : n + K < 2 ^ 31) : May c x :=
  let ⟨k, a, b⟩ := h.built; ⟨k, b, ok, by omega⟩
theorem RSt.has (h : RSt t U rs c n a) {w} (hw : w < c.plan.nodes.val.length) : SeedEngineFirm.Builder.Has c w := by
  obtain ⟨-, -, -, ⟨-, -, e⟩, -, -, F, a, b, -⟩ := h.ok.2.1
  exact ⟨⟨⟨⟨hw, fun s m => by simp [(h.parts.2.1 s m).2.1.1]⟩, fun s m => by simp [(h.parts.2.1 s m).2.1.2.2.2], by simp [e]⟩,
    by simp [SeedEngineFirm.tallies, a, b]⟩, fun k e => by cases (h.parts.1 _ (bang_mem hw)).1.symm.trans e⟩

variable (E : Engine) (W : Words64) (hr : rs.length < 11)
include E W hr
theorem give_run {k : ℕ} (h : RSt t U rs c n a) (hl : c.plan.nodes.val.length < 3 * rs.length + 3) (hk : 0 < k ∧ k ≤ 2 ^ 19) (hn : n + 2 ^ 20 < 2 ^ 31) :
    Script.given (.Z 17#usize) k 0 c ⦃ w c' => RSt t U rs c' (n + 2 ^ 20) a ∧ Grows c.plan c'.plan ∧ c'.slot = c.slot ∧
      c'.plan.nodes.val.length = c.plan.nodes.val.length + 1 ∧ Gave c'.plan w (.Z 17#usize) k ∧ (node c'.plan w.val).slot = c.slot ⦄ := by
  have v : (word k).val = k := wval (by omega)
  have v' : (word 0).val = 0 := wval (by omega)
  have ok : (Call.old (.first (.given (.Z 17#usize) (word k) (word 0) 0#u32))).Ok c := .inr ⟨_, rfl, by decide⟩
  have ck : (Call.old (.first (.given (.Z 17#usize) (word k) (word 0) 0#u32))).cost c ≤ 2 ^ 20 := by
    simp only [Call.cost, Full.Call.cost, Build.Call.cost, v, v']; omega
  have A := node_adds (h.short hr.le) ⟨.Z 17#usize, word k, word 0, 0#u32, false, Full.slotOf c (.Z 17#usize), false, .Given⟩
    ((0#u32).val = 0 ∨ seed_engine.program.Ring.Z 17#usize = .Bit)
  obtain ⟨j, hj, B⟩ := h.built
  have e := A.new (i := 0) (by simp)
  have z : (word c.plan.nodes.val.length).val = c.plan.nodes.val.length + 0 := wval (by omega)
  have l := congrArg List.length A.nodes
  rw [List.length_append, List.length_singleton] at l
  refine of_eq ((made E W c).given _ _ _ _ (h.may ok ck hn)) ⟨⟨⟨_, le_rfl, .call _ B ok (by omega) hn⟩,
    ⟨need_ok.2 ⟨need_ok.2 ⟨h.ok.1, .inl rfl⟩, v.symm ▸ hk.1⟩, h.ok.2.1, h.ok.2.2⟩, ⟨l.trans_le (by omega), h.sizes.2⟩,
    A.nodes ▸ List.forall_mem_append.2 ⟨h.parts.1, List.forall_mem_singleton.2 ⟨rfl, rfl, rfl, v', rfl, v.trans_le hk.2⟩⟩, h.parts.2⟩, A.grows, rfl, l, ?_⟩
  erw [Gave, IsWire, z, e]
  exact ⟨⟨⟨l.symm ▸ Nat.lt_succ_self _, rfl, v⟩, rfl⟩, by simp [Full.slotOf, h.ok.2.1.2.2.1.1]⟩
theorem row_go {k m : ℕ} (S : Seats t U) (hU : s.birth.preparers = U) (h : RSt t U rs c n a) (hl : c.plan.nodes.val.length ≤ 3 * rs.length) (hk : k < t.slots.val)
    (hm : inSlotOf s.order.attempts.val s.slots.val k = m) (m0 : 0 < m ∧ m ≤ 128) (hn : n + 2 ^ 23 < 2 ^ 31) :
    rowCalls s k c ⦃ r c' => RSt t U (rs ++ [r]) c' (n + 2 ^ 23) (a + 256 * m) ∧ Grows c.plan c'.plan ∧
      c'.plan.nodes.val.length ≤ 3 * (rs ++ [r]).length ∧ RowAt c'.plan m r ⦄ := by
  have v : (word k).val = k := Nat.mod_eq_of_lt (hk.trans t.slots.bv.isLt)
  have ok : (Call.old (.first (.turnTo (word k)))).Ok c := v.trans_lt (h.ok.2.1.1 ▸ hk)
  unfold rowCalls
  rw [hm]
  refine then_spec (P := fun _ d => d = { c with slot := word k }) (by
    unfold Script.turnTo
    erw [(made E W c).turnTo _ (h.may ok (K := 1) le_rfl (by omega))]
    exact of_eq (map_pure _ _) rfl) ?_
  rintro _ _ rfl
  obtain ⟨j, hj, B⟩ := h.built
  have h0 : RSt t U rs { c with slot := word k } (n + 1) a := ⟨⟨_, le_rfl, .call _ B ok (Nat.succ_le_succ hj) (by omega)⟩, h.ok, h.sizes, h.parts⟩
  refine then_spec (give_run E W hr h0 (by dsimp only; omega) (by omega) (by omega)) fun x c1 ⟨s1, g1, e1, l1, x1, y1⟩ => ?_
  dsimp only at l1 e1 y1 g1
  refine then_spec (give_run E W hr s1 (by omega) (by omega) (by omega)) fun key c2 ⟨s2, g2, e2, l2, x2, y2⟩ => ?_
  refine then_spec (give_run E W hr s2 (by omega) (by omega) (by omega)) fun minus d ⟨s3, g3, e3, l3, x3, y3⟩ => ?_
  have x1' := (g2.trans g3).gave x1
  have x2' := g3.gave x2
  have sl : d.slot = word k := e3.trans (e2.trans e1)
  have nd (w) (hw : w < d.plan.nodes.val.length) : GivenIs (node d.plan w) := s3.parts.1 _ (bang_mem hw)
  generalize hf : Script.star x key minus = f
  have fp : f.products.val = [] := hf ▸ nil_val
  have fw : formWires f = [minus.val] := by rw [formWires, fp, ← hf]; rfl
  have sw : starWires f = [x.val, key.val] := hf ▸ rfl
  have nm : Names d f (.Z 17#usize) (256 * m) := ⟨by simp [fw], by simpa [fw] using ⟨(s3.has x3.1.1).1.1.1, x3.1, y3.trans e3.symm, (nd _ x3.1.1).2.2.2.2.1⟩⟩
  obtain ⟨p1, p2, p3, p4⟩ := place_facts nm .Open U (r := 0) (by
    simp [Full.readyOf, later, fw, sw, most, (nd _ x3.1.1).2.2.2.1, (nd _ x1'.1.1).2.2.2.1, (nd _ x2'.1.1).2.2.2.1, wval]) (by omega)
  have sh := s3.short hr.le
  obtain ⟨tm, ⟨pre, -⟩, ⟨fol, pk, run⟩, -⟩ := s3.ok.2.1
  obtain ⟨e, A, fine⟩ := open_adds sh f U
  have f2 : Build.Panel d U True := by simpa [Build.Panel, tm] using S.2.2.2.2
  have packed : (placeOf d .Open f U).packed.isSome := by
    have := S.1.1; have := S.2.2.1
    simp only [placeOf, Full.sends, Full.sent]
    rw [if_pos ⟨by erw [tm]; omega, by simp [inner, pk, SeedEngineFirm.Builder.Spans, run], by erw [nm.head.1]; simp [Full.Whole, Build.bare],
      .inr (.inl rfl), pre.symm⟩]; rfl
  have fine := fine (need_ok.2 ⟨s3.ok.1, ⟨by rw [nm.head.1]; simp [Build.Inner], by
      rw [nm.head.1, nm.head.2.1, ← hf]
      rintro _ ⟨⟩
      refine ⟨⟨11, x2'.1, .inl ⟨⟨_, rfl⟩, Nat.dvd_mul_right .., by rw [show 11 * (256 * m) = 2816 * m by omega]; exact x1'.1⟩⟩, ?_⟩
      exact List.forall_mem_cons.2 ⟨⟨.inr (((g2.trans g3).slot x1.1.1).trans (y1.trans sl.symm)), (nd _ x1'.1.1).2.2.2.2.1⟩, List.forall_mem_singleton.2
        ⟨.inr ((g3.slot x2.1.1).trans (y2.trans (e1.trans sl.symm))), (nd _ x2'.1.1).2.2.2.2.1⟩⟩⟩, fun _ => f2⟩)
    ⟨nm.shaped sh, by have := S.2.2.2.2; simp [Build.Panel, fp, tm]; omega, .inl packed⟩ ⟨by omega, by omega, ne_zero S.2.2.2.2, pre ▸ Nat.and_self _⟩
  have ok : (Call.old (.first (.open f U 0#usize))).Ok d := ⟨nm.some, by simp [reads, fw, sw, s3.has x3.1.1, s3.has x1'.1.1, s3.has x2'.1.1]⟩
  have ck : (Call.old (.first (.open f U 0#usize))).cost d ≤ 2 ^ 20 := by
    simp [Call.cost, Full.Call.cost, Build.Call.cost, nm.head.1, nm.head.2.1, sw, fp, Build.room, x1'.1.2.2, x2'.1.2.2]; omega
  have R := (made E W d).opens _ _ _ (s3.may ok ck (by omega))
  obtain ⟨j, hj, B⟩ := s3.built
  have B' := Built.call (m := n + 2 ^ 23) _ B ok (by omega) hn
  change Built (SeedEngineFirm.Builder.open f U 0#usize d).2 _ at B'
  have rg : (SeedEngineFirm.Builder.open f U 0#usize d).2.plan.regions = d.plan.regions := rfl
  generalize SeedEngineFirm.Builder.open f U 0#usize d = q at e A fine R B' rg
  obtain ⟨u, q⟩ := q
  cases e
  obtain ⟨t1, t2⟩ := A.told sh.2.1 rfl
  have z := s3.sizes
  refine map_spec (P := fun w c => w = word d.plan.publics.val.length ∧ c = q) (of_eq (by
    rw [Script.opens, show Frazil.Script.set (crew s) = U from hU ▸ set_self _]; exact R) ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨⟨⟨_, le_rfl, B'⟩, ⟨fine, s3.ok.2.1.same A.same.1, rg ▸ s3.ok.2.2⟩, by simp [A.nodes, A.steps, A.publics, A.lines, p2]; omega,
    by rw [A.nodes, List.append_nil]; exact s3.parts.1, A.steps ▸ List.forall_mem_append.2 ⟨s3.parts.2.1, List.forall_mem_singleton.2
      ⟨⟨p1, rfl, p3, rfl, packed⟩, ⟨rfl, rfl, nil_val, nil_val⟩, f, rfl, fp⟩⟩, A.lines ▸ List.forall_mem_append.2 ⟨fun L m => ?_, List.forall_mem_singleton.2
      ⟨⟨p1, rfl, rfl, nil_val, rfl⟩, ⟨_, rfl, by rw [p4, sl, v, terms_eq A.same.1, tm]; exact hk⟩, _, List.mem_append_right _ (List.mem_singleton_self _), hf.symm, rfl⟩⟩,
    A.publics ▸ List.forall_mem_append.2 ⟨s3.parts.2.2.2.1, List.forall_mem_singleton.2 p3⟩, fun u hu => ?_⟩,
    g1.trans (g2.trans (g3.trans A.grows)), by simp [A.nodes]; omega, ⟨A.grows.gave x1', A.grows.gave x2', A.grows.gave x3, p1 ▸ p2 ▸ t1⟩, ?_,
    (congrArg (·.ready.val) t2).trans p3⟩
  · obtain ⟨a, b, r, m, e⟩ := s3.parts.2.2.1 L m
    exact ⟨a, terms_eq A.same.1 ▸ b, r, List.mem_append_left _ m, e⟩
  · by_cases y : u < d.plan.publics.val.length
    · exact (s3.parts.2.2.2.2 u y).imp fun _ t => ⟨A.grows.steps.subset t.1, t.2⟩
    · rw [A.publics, List.length_append, List.length_singleton] at hu
      rw [A.steps]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
        congrArg some ((wval (n := d.plan.publics.val.length) (by omega)).trans (by omega))⟩
  · simp [A.old x1'.1.1, A.old x2'.1.1, A.old x3.1.1, (nd _ x3.1.1).2.2.2.1, (nd _ x1'.1.1).2.2.2.1, (nd _ x2'.1.1).2.2.2.1]
omit hr in
theorem rows_go (S : Seats t U) (hU : s.birth.preparers = U) (ha : s.order.attempts.val ≤ 128) : ∀ (ks : List ℕ) {rs c n a}, RSt t U rs c n a →
    c.plan.nodes.val.length ≤ 3 * rs.length → rs.length + ks.length ≤ 11 → (∀ k ∈ ks, k < t.slots.val ∧ k < s.slots.val ∧ k < s.order.attempts.val) →
    n + ks.length * 2 ^ 23 < 2 ^ 31 → ks.mapM (rowCalls s) c ⦃ x c' => RSt t U (rs ++ x) c' (n + ks.length * 2 ^ 23)
      (a + 256 * (ks.map (inSlotOf s.order.attempts.val s.slots.val)).sum) ∧ Grows c.plan c'.plan ∧
      List.Forall₂ (fun k => RowAt c'.plan (inSlotOf s.order.attempts.val s.slots.val k)) ks x ⦄
  | [], _, _, _, _, h, _, _, _, _ => .ret ⟨by simpa using h, .refl _, .nil⟩
  | k :: ks, rs, c, n, a, h, hl, hr, hk, hn => by
    obtain ⟨k1, k2, k3⟩ := hk k (by simp)
    rw [List.length_cons] at hr
    rw [List.length_cons, show n + (ks.length + 1) * 2 ^ 23 = n + 2 ^ 23 + ks.length * 2 ^ 23 by omega] at *
    rw [List.mapM_cons]
    refine then_spec (row_go E W (by omega) S hU h hl k1 rfl ⟨inSlot_pos k2 k3, (inSlot_le k2).trans ha⟩ (by omega)) fun r c1 ⟨s1, g1, l1, r1⟩ => ?_
    exact then_spec (rows_go S hU ha ks s1 l1 (by simp; omega) (fun j m => hk j (by simp [m])) hn) fun x c2 ⟨s2, g2, r2⟩ =>
      .ret ⟨by simpa [Nat.mul_add, Nat.add_assoc] using s2, g1.trans g2, .cons (g2.rowAt r1) r2⟩

end Refine.RobustPlans

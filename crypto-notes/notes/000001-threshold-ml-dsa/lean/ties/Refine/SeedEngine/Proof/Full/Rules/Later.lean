import Refine.SeedEngine.Proof.Full.Rules.Calls
import Refine.SeedEngine.Proof.Full.FirmLater
/-! # The calls of sections 10 and 11 keep all rules -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc most Within card wire addNode addShown addStep told bare one head word_val vec_val snoc_val
  vec_nil need_refused le_most most_le)
variable {c d : Program} {n : ℕ}

theorem reads_lone (a : Option Wire) : reads (lone a) = nats a.toList := by rw [Build.reads_none rfl, lone_wires]
theorem formOk_lone {P : Plan} {a : Option Wire} {ring k} (x : ∀ w ∈ a, IsWire P w.val ring k) : FormOk P (lone a) ring k :=
  ⟨nofun, by simp [lone, cap], fun w hw => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (lone_wires a ▸ hw : w ∈ nats a.toList)
    exact x v (by simpa using hv)⟩
theorem dot_fits {x : Dot} {a : Option Wire} (y : Dotted c x a) (s : Sides c x) (hm : dotCost c x < 2 ^ 32) :
    DotFits c.plan (wire c x.left.wire).ring x ∧ SideOk c.plan (wire c x.left.wire).ring x x.right ∧
    (lanes c x).val = x.rows.val * x.cols.val * x.outer.val ∧ (lanes c x).val < cap ∧
    Served (wire c x.left.wire).ring ∧ ¬ Whole (wire c x.left.wire).ring ∧ room (wire c x.left.wire).ring (lanes c x).val ≤ dotCost c x := by
  obtain ⟨y1, y2, y3, y4, -⟩ := y
  unfold dotCost at *
  dsimp only at *
  have l : (lanes c x).val = x.rows.val * x.cols.val * x.outer.val := by rw [lanes, if_pos y1]; exact word_val (by omega)
  have v (w) (hw : w ∈ [x.left, x.right]) : ViewOk w := ⟨(y4 w hw).2 _ (by simp), (y4 w hw).2 _ (by simp), (y4 w hw).2 _ (by simp)⟩
  have := room_mono (wire c x.left.wire).ring (Nat.le_add_right (x.rows.val * x.cols.val * x.outer.val) 1)
  refine ⟨⟨y2, ⟨v _ (by simp), v _ (by simp), ⟨y1.1 _ (by simp), y1.1 _ (by simp), y1.1 _ (by simp), y1.1 _ (by simp)⟩, by unfold cap; omega⟩,
    y1.2, by unfold cap; omega, s.1.lt, rfl, (y4 _ (by simp)).1⟩, ⟨s.2.lt, (y3 _ (by simp)).1, (y4 _ (by simp)).1⟩, l, by unfold cap; omega,
    y2.elim (· ▸ served_bit) fun e => .inr (.inl e), by rcases y2 with e | e <;> simp [e, Whole], by rw [l]; omega⟩
theorem Fits.get [Mode] {P : Plan} {p : ℕ} (x : Fits P p) (hr : (step P p).round.val < 2 ^ 32) : ∃ v b, StepOk (tuned P v b) p :=
  ⟨vec (List.replicate (step P p).round.val (vec [])), match (step P p).ring with | .L n => n | _ => 0#usize,
    x.2.1 _ _ (by rw [vec_val (by simpa using hr)]; simp) fun n e => by rw [e]⟩
theorem mem_later {α : Type} {k : ℕ} {f : α → α} {v : alloc.vec.Vec α} (h : v.val.length < 2 ^ 32) :
    (∀ y ∈ (later k f v).val, ∃ x ∈ v.val, y = x ∨ y = f x) ∧ ∀ x ∈ v.val, ∃ y ∈ (later k f v).val, y = x ∨ y = f x := by
  rw [later_val k f v h]
  refine ⟨fun y hy => ?_, fun x hx => ?_⟩
  · obtain ⟨i, x, hx, rfl⟩ := of_mapIdx hy
    exact ⟨x, hx, by split <;> simp⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨_, List.mem_mapIdx.2 ⟨i, hi, rfl⟩, by split <;> simp⟩

variable [M : Mode] (h : Firm c n) (g : Core c) (r : Rest c)
include h g
theorem plainly_dot {x : Dot} {a : Option Wire} (y : Dotted c x a) (s : Sides c x) (ha : ∀ w ∈ a, Own c w.val) {kind : Kind}
    (hk : kind = .Kept ∨ kind = .Open) (U : U32) {after : Usize} (hm : n + dotCost c x + after.val < 2 ^ 32)
    (pk : Packs c (wire c x.left.wire).slot) : let t := dotPlace c kind x a U after
    Plainly c t ∧ ∀ w ∈ reads (lone a) ++ dotWires t ++ nats t.parts.val, Own c w := by
  intro t
  obtain ⟨z1, z2, z3, z4, z5, -⟩ := dot_fits y s (by omega)
  have all : ∀ w ∈ x.left.wire :: x.right.wire :: a.toList, Own c w.val := by
    simpa using ⟨s.1, s.2, fun w hw => ha w hw⟩
  have le := h.dotReady_le (d := x) (a := a) fun w hw => (all w hw).lt
  have rd : t.round.val = max (dotReady c x a) after.val + 1 := word_val (by unfold dotCost at hm; dsimp only at hm; omega)
  have mem : ∀ w ∈ reads (lone a) ++ dotWires t, w ∈ nats (x.left.wire :: x.right.wire :: a.toList) := fun w hw => by
    simp only [reads_lone, dotWires, t, dotPlace, sent, bare, nats, List.mem_append, List.map_cons, List.mem_cons] at hw ⊢
    simp at hw ⊢; tauto
  refine ⟨⟨⟨z5.wire, fun _ => hk.imp id .inl⟩, z4, ⟨rfl, rfl, vec_nil, rfl⟩, (g.nodes _ s.1.lt).2.2.2.1, ?_, ⟨nofun, fun _ => rfl⟩,
    ⟨by simp [t, dotPlace, sent, bare], by simp [t, dotPlace, sent, bare]⟩, ?_, fun k e => ?_, absurd z5, fun F hF k e => ?_, nofun, nofun⟩,
    fun w hw => ?_⟩
  · rintro _ ⟨⟩
    exact ⟨z1, z3, ⟨_, rfl, vec_nil, rfl⟩, fun _ => z2⟩
  · rintro _ ⟨⟩
    refine ⟨formOk_lone fun w hw => ⟨(ha w hw).lt, (y.2.2.1 w (by simp [show a = some w from hw])).1, congrArg (·.val) (y.2.2.2.2 w hw)⟩, nofun, fun w hw => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (mem w hw)
    refine ⟨(all v hv).lt, rd ▸ Nat.lt_succ_of_le (le_trans ?_ (le_max_left ..))⟩
    rw [dotReady, if_pos y.1]
    exact le_most (List.mem_map_of_mem (f := fun w : Wire => (wire c w).ready.val) hv)
  · obtain ⟨a, b, d, e, -⟩ := sent_packed z5.form e
    exact ⟨a, b, d, rfl, e, hk⟩
  · obtain ⟨rfl, -, -, -, a, -⟩ := sent_packed z5.form e
    exact pk.span a F hF
  · rw [show t.parts.val = [] from vec_nil, nats, List.map_nil, List.append_nil] at hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (mem w hw)
    exact all v hv
include r
theorem keeps_keepDot {x : Dot} (s : Sides c x) (U : U32) (after : Usize) (hm : n + dotCost c x + after.val < 2 ^ 32)
    (pk : Packs c (wire c x.left.wire).slot) (ok : (keepDot x U after c).2.refused = false) : let y := keepDot x U after c
    Keeps' c y.2 ∧ Holds' c y.2 ∧ y.2.growth = c.growth ∧ Dotted c x none ∧ Own y.2 y.1.val ∧
      IsWire y.2.plan y.1.val (wire c x.left.wire).ring (x.rows.val * x.cols.val * x.outer.val) ∧ (node y.2.plan y.1.val).ready.val ≤ reach y.2 := by
  have rm : n + room (dotPlace c .Kept x none U after).ring (dotPlace c .Kept x none U after).count.val < 2 ^ 32 := by
    have := room_mono (wire c x.left.wire).ring (lanes_le c x)
    unfold dotCost at hm
    show n + room (wire c x.left.wire).ring (lanes c x).val < _
    dsimp only at hm; omega
  unfold keepDot masked at *
  dsimp only at *
  generalize hp : (Dotted c x none ∧ Build.Panel c U True ∧ Lies c (dotPlace c .Kept x none U after)) = p at *
  replace ok : (maskedIn (dotPlace c .Kept x none U after) .All 0#u32 0#u32 (Build.need c p)).2.refused = false := ok
  have y := masked_need h p _ _ _ _ rm ok
  rw [← hp] at y
  obtain ⟨z1, z2⟩ := plainly_dot h g y.1 s nofun (.inl rfl) U (after := after) hm pk
  have f := dot_fits y.1 s (by omega)
  have k := keeps_kept (h.need p) (g.need p) (r.need p) (f := lone none) 0#u32 { z1 with } rm ⟨rfl, rfl, rfl⟩ (by simp [listed]) z2
    (fun w => absurd w f.2.2.2.2.2.1) (fun _ => vec_nil) (Build.ruled 0) c.«name».1 ok (safe_all _)
  have o := masked_out (h.need p) (g.need p) (s := dotPlace c .Kept x none U after) .All 0#u32 0#u32 rm
  have a := (maskedIn_appends (h.need p) (dotPlace c .Kept x none U after) .All 0#u32 0#u32 rm).1
  have nw := newer_masked (h.need p) (dotPlace c .Kept x none U after) 0#u32 rfl
  simp only [listed_none, List.length_nil, Nat.zero_add] at k o
  have := h.room
  have b := a.trans (addRow_appends' ⟨(dotPlace c .Kept x none U after).ring, (dotPlace c .Kept x none U after).count, lone none,
    some (word (c.plan.nodes.val.length + 1)), none, some (dotPlace c .Kept x none U after).slot, Build.ruled 0, some x, vec [], c.«name».1⟩
    (by have := a.lengths.2.2.2; simp only [List.length_nil, Build.need_plan] at this; omega))
  have H := b.holds (h.need p) nw
  have rd := round_le_reach (c := addRow _ _) (s := maskedStep (Build.need c p) (dotPlace c .Kept x none U after) 0#u32)
    (b.steps ▸ List.mem_append_right _ (by simp)) nofun
  refine ⟨k.of_need, { H with }, b.modes.2.2.2.2, y.1, ?_⟩
  rw [show (word ((Build.need c p).plan.nodes.val.length + 1)).val = _ from o.1]
  exact ⟨o.2.1, f.2.2.1 ▸ o.2.2.1, le_of_eq_of_le (congrArg (·.val) o.2.2.2.1) rd⟩
theorem keeps_openDot {x : Dot} {a : Option Wire} (s : Sides c x) (ha : ∀ w ∈ a, Own c w.val) (U : U32) (after : Usize)
    (hm : n + dotCost c x + after.val < 2 ^ 32) (pk : Packs c (wire c x.left.wire).slot)
    (ok : (openDot x a U after c).2.refused = false) : Keeps' c (openDot x a U after c).2 := by
  have y := ((need_refused ..).1 (((told_appends (h.need _) _).2.2.1 ok).1)).2
  obtain ⟨z1, z2⟩ := plainly_dot h g y.1 s ha (.inr rfl) U (after := after) hm pk
  exact (keeps_open (h.need _) (g.need _) (r.need _) (s := dotPlace c .Open x a U after) { z1 with } ⟨rfl, rfl, rfl⟩ z2
    (fun w => absurd w (dot_fits y.1 s (by omega)).2.2.2.2.2.1) (fun _ => vec_nil) _ _ ok).of_need
theorem keeps_openParts {l : List Wire} (h1 : l ≠ []) (h2 : ∀ w ∈ l, Own c w.val) (U : U32) (after : Usize)
    (hm : n + l.length + after.val + 1 < 2 ^ 32) (hr : FormRing (wire c l[0]!).ring ∧ (c.refused = false → ¬ Build.Binary (wire c l[0]!).ring))
    (ok : (openParts l U after c).2.refused = false) : Keeps' c (openParts l U after c).2 := by
  obtain ⟨y0, -, y1, y2, y3⟩ := (need_refused ..).1 (((told_appends (h.need _) _).2.2.1 ok).1)
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h1
  have lane : LaneRing (wire c a).ring := hr.1.lane y1 (hr.2 y0)
  have m := h.most_ready fun w hw => (h2 w hw).lt
  have rd : (word (max after.val (most ((a :: l).map fun x => (wire c x).ready.val)) + 1)).val = _ := word_val (by omega)
  have lv : (vec l).val = l := vec_val (by simp at hm; omega)
  have z := h.wire (h2 a List.mem_cons_self).lt
  have each (w) (hw : w ∈ a :: l) : IsWire c.plan w.val (wire c a).ring (wire c a).count.val ∧
      (node c.plan w.val).ready.val < (word (max after.val (most ((a :: l).map fun x => (wire c x).ready.val)) + 1)).val :=
    ⟨⟨(h2 w hw).lt, (y3 w hw).1, congrArg (·.val) (y3 w hw).2.1⟩, lt_of_lt_of_eq (Nat.lt_succ_of_le
      ((le_most (List.mem_map_of_mem (f := fun x : Wire => (wire c x).ready.val) hw)).trans (le_max_right ..))) rd.symm⟩
  have few : (a :: l).length ≤ 16 := by
    have := (y2.map (f := (·.val)) fun _ _ => UScalar.eq_of_val_eq).length_le_of_subset (l₂ := List.range 16) fun s hs => by
      simp only [List.map_map, List.mem_map] at hs
      obtain ⟨w, hw, rfl⟩ := hs
      exact List.mem_range.2 ((g.nodes _ (h2 w hw).lt).2.2.2.1.trans_le h.slots_le.1)
    simpa using this
  refine (keeps_open (h.need _) (g.need _) (r.need _) (f := lone (some a)) (s := { bare _ .Open (wire c a).ring (wire c a).count U with
    form := some (lone (some a)), slot := (wire c a).slot, parts := vec l }) ⟨⟨z.1, fun _ => .inr (.inl rfl)⟩, h.capped z.2.1,
      ⟨rfl, rfl, vec_nil, rfl⟩, (g.nodes _ (h2 a List.mem_cons_self).lt).2.2.2.1, nofun, ⟨nofun, fun _ => rfl⟩,
      ⟨by rw [lv]; simp at few; omega, fun w hw => ?_⟩, ?_, nofun,
      fun o => absurd (by rcases lane with e | e | e <;> simp [bare, e, Served, PlainRing]) o, fun _ _ => nofun, nofun, nofun⟩ ⟨rfl, rfl, rfl⟩ (fun w hw => ?_) (fun w => absurd w y1) nofun _ _ ok).of_need
  · exact ⟨rfl, rfl, rfl, lane, each w (List.mem_cons_of_mem _ (lv ▸ hw))⟩
  · rintro _ ⟨⟩
    refine ⟨formOk_lone (by rintro _ ⟨⟩; exact (each a List.mem_cons_self).1), fun _ => by simp [lone_wires, nats], fun w hw => ?_⟩
    obtain rfl : w = a.val := by simpa [reads_lone, dotWires, bare, nats] using hw
    exact ⟨(h2 a List.mem_cons_self).lt, (each a List.mem_cons_self).2⟩
  · have : w ∈ nats (a :: l) := by simpa [reads_lone, dotWires, bare, nats, lv] using hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 this
    exact h2 v hv
theorem keeps_pick {l : List Wire} {y : Picks} (h1 : ∀ w ∈ l, Own c w.val) (h2 : y.val < c.plan.publics.val.length)
    (h3 : IsPicks (shown c.plan y.val)) (hm : l.length + (l.map fun w => (wire c w).count.val).sum < 2 ^ 32)
    (ok : (pick l y c).2.refused = false) : Keeps' c (pick l y c).2 := by
  obtain ⟨⟨-, z⟩, z0⟩ := of_need ok
  have m := h.most_ready fun w hw => (h1 w hw).lt
  have u := h.shown h2
  have := h.small
  have t : (word (max (shown c.plan y.val).ready.val (most (l.map fun x => (wire c x).ready.val)))).val = _ := word_val (by omega)
  have lv : (vec l).val = l := vec_val (by omega)
  refine keeps_node h g r _ _ nofun nofun (fun P W e => ?_)
  have f : ∀ x ∈ l, Feeds P c.plan.nodes.val.length x.val := fun x hx => feeds W e (h1 x hx) (z x hx).1
    (((le_most (List.mem_map_of_mem (f := fun x : Wire => (wire c x).ready.val) hx)).trans (le_max_right ..)).trans t.ge) (by simp)
  unfold NodeOk; simp only [e, lv, W.shown h2]
  refine ⟨ok_bit, z0, h.capped u.1, W.terms ▸ g.slot, trivial, rfl, h2.trans_le W.publics.length_le, h3, trivial, (le_max_left ..).trans t.ge, f, ?_⟩
  rw [List.map_congr_left (g := fun a : Wire => (wire c a).count.val + 1) fun a ha => by rw [(W.fields (h1 a ha).lt).2.1]; rfl,
    List.sum_map_add]
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one, cap]
  omega
/-- A change of names, rules, marks, early places and the slot. -/
theorem keeps_marks (e : d = { c with plan := { c.plan with lines := d.plan.lines, checks := d.plan.checks, firm := d.plan.firm }, slot := d.slot
                                      packs := d.packs, «name» := d.«name», growth := d.growth, refused := d.refused })
    (h0 : d.slot.val < c.plan.terms.slots.val)
    (h1 : (∀ l ∈ c.plan.lines.val, ∃ l' ∈ d.plan.lines.val, Alike l l') ∧ ∀ l ∈ d.plan.lines.val, ∃ l' ∈ c.plan.lines.val, Alike l' l)
    (h2 : (∀ k ∈ c.plan.checks.val, ∃ k' ∈ d.plan.checks.val, k'.wires = k.wires) ∧
      ∀ k ∈ d.plan.checks.val, ∃ k' ∈ c.plan.checks.val, k'.wires = k.wires)
    (h3 : ∀ a ∈ d.growth.ahead.val, (∃ b ∈ c.growth.ahead.val, ∃ x y, a = { b with kept := x, rule := y }) ∨ c.plan.run = true ∧ AheadFits c a ∧
      a.place.val < c.plan.steps.val.length)
    (h4 : c.plan.run = false → d.«name» = c.«name») (h5 : fixedOf d.plan = fixedOf c.plan := by rfl)
    (h6 : (tallies d.plan).map (·.wires) = (tallies c.plan).map (·.wires) := by rfl) : Keeps' c d ∧ Holds' c d := by
  obtain ⟨W, k⟩ := g.same (d := d) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) h0
    (fun k hk => let ⟨k', a, b⟩ := h2.2 k hk; b ▸ g.checks k' a) (fun x => by
      obtain ⟨b1, b2, b3, -⟩ := g.batch x
      refine ⟨(h4 x).trans b1, List.eq_nil_iff_forall_not_mem.2 fun k hk => ?_, List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_⟩
      · obtain ⟨_, a, -⟩ := h2.2 k hk; simp [b2] at a
      · rcases h3 a ha with ⟨_, y, -⟩ | ⟨y, -⟩
        · simp [b3] at y
        · cases x.symm.trans y) h5 fun x k hk => let ⟨j, hj, y⟩ := wires_of h6 hk; y ▸ x j hj
  have H : Holds' c d := ⟨W, fun w x => by
    obtain ⟨x1, x2, x3⟩ := has_iff.1 x.1
    refine ⟨has_iff.2 ⟨by rwa [e], by rwa [e], fun k hk => ?_⟩, fun k hk => let ⟨j, hj, y⟩ := wires_of h6 hk; y ▸ x.2 j hj⟩
    obtain ⟨k', a, b⟩ := h2.2 k hk
    exact b ▸ x3 k' a, reach_le h W h1.1, by rw [e], by rw [e]⟩
  exact ⟨⟨k, r.grow h H h1.1 (fun l hl => .inl (h1.2 l hl)) (fun s hs => .inl (by rwa [e] at hs)) (fun t ht => .inl (by rwa [e] at ht))
    (fun x hx => .inl (by rwa [e] at hx)) fun a ha => (h3 a ha).imp id fun y => y.2.1.mono H y.2.2,
    fun u => u.same g W (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) h2.1 fun _ hk => wires_of h6.symm hk⟩, H⟩
omit M h g r in
theorem alike_all (l : List Line) : (∀ a ∈ l, ∃ b ∈ l, Alike a b) ∧ ∀ a ∈ l, ∃ b ∈ l, Alike b a :=
  ⟨fun a h => ⟨a, h, .refl a⟩, fun a h => ⟨a, h, .refl a⟩⟩
omit M h g r in
theorem wires_all (l : List runs.Checked) : (∀ a ∈ l, ∃ b ∈ l, b.wires = a.wires) ∧ ∀ a ∈ l, ∃ b ∈ l, b.wires = a.wires :=
  ⟨fun a h => ⟨a, h, rfl⟩, fun a h => ⟨a, h, rfl⟩⟩
theorem keeps_tag (rule : U64) : Keeps' c (tag rule c) := by
  have := h.room; have := h.lengths; have := h.small
  have a := mem_later (k := c.growth.tagged.1.val) (f := fun L : Line => if L.rule.val.testBit 39 then L else { L with rule := L.rule ||| rule })
    (v := c.plan.lines) (by omega)
  have b := mem_later (k := c.growth.tagged.2.1.val) (f := fun k : runs.Checked => { k with rule := k.rule ||| rule }) (v := c.plan.checks) (by omega)
  have e := mem_later (k := c.growth.tagged.2.2.val) (f := fun a : runs.Ahead => { a with rule := a.rule ||| rule }) (v := c.growth.ahead) (by omega)
  have al {x y : Line} (o : y = x ∨ y = if x.rule.val.testBit 39 then x else { x with rule := x.rule ||| rule }) : Alike x y := by
    rcases o with rfl | rfl
    · exact .refl _
    · split
      · exact .refl _
      · exact ⟨_, _, rfl⟩
  refine (keeps_marks h g r (d := tag rule c) rfl g.slot ⟨fun l hl => ?_, fun l hl => ?_⟩ ⟨fun l hl => ?_, fun l hl => ?_⟩
    (fun x hx => .inl ?_) (fun _ => rfl)).1
  · obtain ⟨y, hy, o⟩ := a.2 l hl; exact ⟨y, hy, al o⟩
  · obtain ⟨y, hy, o⟩ := a.1 l hl; exact ⟨y, hy, al o⟩
  · obtain ⟨y, hy, rfl | rfl⟩ := b.2 l hl <;> exact ⟨_, hy, rfl⟩
  · obtain ⟨y, hy, rfl | rfl⟩ := b.1 l hl <;> exact ⟨_, hy, rfl⟩
  · obtain ⟨y, hy, rfl | rfl⟩ := e.1 x hx <;> exact ⟨_, hy, _, _, rfl⟩
theorem keeps_early {L : View} {ψ : Dot} {μ : Wire} {round : Usize} (h1 : Own c L.wire.val) (h2 : Sides c ψ) (h3 : Own c μ.val)
    (hm : n + (dotCost c ψ + dotCost c (outerDot L ψ μ) + round.val) < 2 ^ 32 - 2 ^ 22) (ok : (early L ψ μ round c).2.refused = false) :
    Keeps' c (early L ψ μ round c).2 := by
  have k : 2 * ψ.cols.val + 9 ≤ dotCost c (outerDot L ψ μ) := by simp [dotCost, outerDot]; omega
  have := h.lengths; have := h.room
  unfold early at *
  dsimp only at *
  generalize hp : (c.plan.run = true ∧ _) = p at *
  generalize hS : ({ bare _ .Open _ _ _ with form := _, slot := _, dot := _, inner := _ } : Step) = S at *
  obtain ⟨a, a1, a2⟩ := told_appends (h.need p) S
  have y : p := ((need_refused ..).1 (a2.1 ok).1).2
  rw [← hp] at y
  obtain ⟨y1, -, y2, y3, y4, y5⟩ := y
  have f1 := dot_fits y3 h2 (by omega)
  have f2 := dot_fits y4 ⟨h1, h3⟩ (by omega)
  rw [(y5 ψ.left.wire (by simp)).1] at f1
  rw [show (wire c (outerDot L ψ μ).left.wire).ring = .Short from (y5 L.wire (by simp)).1] at f2
  have all : ∀ w ∈ [μ, L.wire, ψ.left.wire, ψ.right.wire], Own c w.val := by simpa using ⟨h3, h1, h2.1, h2.2⟩
  have mem : reads (lone (some μ)) ++ dotWires S = nats [μ, L.wire, ψ.left.wire, ψ.right.wire] := by
    subst hS; simp [reads_lone, dotWires, nats, outerDot]
  have cnt : ψ.cols.val = (outerDot L ψ μ).rows.val * (outerDot L ψ μ).cols.val * (outerDot L ψ μ).outer.val := by simp [outerDot]
  have x : Plainly (Build.need c p) S := by
    subst hS
    refine ⟨⟨Served.wire (.inr (.inl rfl)), fun _ => .inr (.inl rfl)⟩, by show ψ.cols.val < _; unfold cap; omega, ⟨rfl, rfl, vec_nil, rfl⟩, g.slot, ?_,
      ⟨?_, fun z => by cases y1.symm.trans z⟩, ⟨by simp [bare], by simp [bare]⟩, ?_, nofun, absurd (.inr (.inl rfl)), fun _ _ => nofun,
      by rintro _ ⟨⟩; exact ⟨⟨y2, _, _, rfl, rfl⟩, rfl⟩, nofun⟩
    · rintro _ ⟨⟩; exact ⟨f2.1, cnt, ⟨_, rfl, vec_nil, rfl⟩, nofun⟩
    · rintro _ ⟨⟩; exact ⟨rfl, rfl, f1.1, f1.2.1⟩
    · rintro _ ⟨⟩
      refine ⟨formOk_lone ?_, nofun, fun w hw => ?_⟩
      · rintro _ ⟨⟩
        exact ⟨h3.lt, (y5 μ (by simp)).1, (congrArg (·.val) (y4.2.2.2.2 μ rfl)).trans (f2.2.2.1.trans cnt.symm)⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (mem ▸ hw : w ∈ nats _)
        exact ⟨(all v hv).lt, (y5 v (by simp at hv ⊢; tauto)).2⟩
  have nw := newer_told (h.need p) S x.bare
  have h' := (h.need p).told hm (s := S) (by subst hS; show n + ψ.cols.val + 2 ≤ _; omega)
    (by subst hS; exact ⟨by show round.val ≤ _; omega, h.slot, nofun, rfl⟩)
  have g' := (g.need p).told (h.need p) x ok (.inr (.inl (by subst hS; exact ⟨rfl, nofun⟩)))
  have r' : Rest (told S (Build.need c p)).2 := (r.need p).append (h.need p) a nw (by simp) fun t ht f hf => by
    obtain rfl := List.mem_singleton.1 ht
    subst hS
    cases hf
    refine ⟨fun w hw => ?_, nofun⟩
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (mem ▸ hw : w ∈ nats _)
      exact (all v hv).append a nw
    · simp [toldStep, bare, nats] at hw
  have e (z) : (snoc c.growth.ahead z).val = c.growth.ahead.val ++ [z] := snoc_val _ (by omega)
  refine (Keeps'.of_need (p := p) ⟨g', r', fun u => u.plain (g.need p) a (by simp) rfl⟩).trans
    (keeps_marks h' g' r' (d := { (told S (Build.need c p)).2 with
      growth.ahead := snoc c.growth.ahead ⟨(told S (Build.need c p)).1.1, outerDot L ψ μ, ψ, μ, c.«name».1, false, 0#u64⟩ })
      rfl g.slot (alike_all _) (wires_all _) (fun z hz => ?_) (fun _ => rfl)).1
  refine (List.mem_append.1 (e _ ▸ hz)).imp (fun o => ⟨z, o, _, _, rfl⟩) fun o => ?_
  obtain rfl := List.mem_singleton.1 o
  have w : (told S (Build.need c p)).1.1.val = c.plan.steps.val.length := word_val (n := c.plan.steps.val.length) (by omega)
  have l := a.lengths.2.2.1
  refine ⟨y1, ?_, by simp only [List.length_singleton, Build.need_plan] at l ⊢; omega⟩
  unfold AheadFits
  simp only [w, show step _ c.plan.steps.val.length = _ from a.step_new 0]
  subst hS
  exact ⟨rfl, rfl, rfl, rfl, rfl, y2, fun v hv => (all v hv).append a nw⟩
omit r in
/-- The row of an early place, once the wire y holds its inner dot. -/
theorem late_line {a : runs.Ahead} (ha : a ∈ c.growth.ahead.val) (x : AheadFits c a) (H : Holds' c d) {y : Wire} (y1 : Own d y.val)
    (y2 : IsWire d.plan y.val (wire c a.inner.left.wire).ring (a.inner.rows.val * a.inner.cols.val * a.inner.outer.val))
    (y3 : (node d.plan y.val).ready.val ≤ reach d) (rule) : let s := step c.plan a.place.val
    LineFits d ⟨.Short, a.dot.outer, lone (some a.linear), none, s.public, some s.slot, rule, some { a.dot with right.wire := y }, vec [], 0#usize⟩ := by
  obtain ⟨a1, a2, a3, -⟩ := h.ahead _ ha
  have ms : step c.plan a.place.val ∈ c.plan.steps.val := mem_get a1
  have s1 := (h.steps _ ms).1
  have := h.small
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := x
  obtain ⟨vr, vb, -, -, -, -, -, -, -, x8, x9, x10, -, -, -, -, x15, x16, -⟩ := (g.steps _ a1).get (by omega)
  replace x8 : (step c.plan a.place.val).slot.val < c.plan.terms.slots.val := x8
  obtain ⟨d1, d2, -⟩ : DotFits c.plan (step c.plan a.place.val).ring a.dot ∧ (step c.plan a.place.val).count.val = _ ∧ _ := x9 _ b3
  have rs : (step c.plan a.place.val).ring = .Short := (x10 _ b4).2.1
  have rl : (wire c a.inner.left.wire).ring = .Short := (x10 _ b4).2.2.1.2.2.2.2.2.1
  obtain ⟨f1, -, f2⟩ : FormOk c.plan _ (step c.plan a.place.val).ring (step c.plan a.place.val).count.val ∧ _ ∧
    ∀ w ∈ _ ++ dotWires (step c.plan a.place.val), (node c.plan w).ready.val < (step c.plan a.place.val).round.val := x16 _ b2
  replace x15 : ∀ u ∈ (step c.plan a.place.val).public, IsShown c.plan u.val (step c.plan a.place.val).ring (step c.plan a.place.val).count.val :=
    fun u hu => (x15 u hu).1
  have rd := round_le_reach ms fun v o => by rw [b1] at o; cases o
  clear x9 x10 x16
  generalize step c.plan a.place.val = s at *
  rw [rs] at d1 f1 x15
  rw [a2, a3, Nat.one_mul] at d2
  rw [rl] at y2
  have W := H.wider
  refine ⟨fun w hw => ?_, ?_, by simp, ⟨W.terms ▸ x8, .inl (.inr (.inl rfl)), by simp [starWires, lone], by simp [lone]⟩, by simp [Whole], d2 ▸ W.formOk f1, nofun, fun u hu => ?_⟩
  · have old (v : Wire) (hv : v = a.linear ∨ v = a.dot.left.wire) : Own d v.val ∧ (node d.plan v.val).ready.val ≤ reach d := by
      have z := b7 v (by rcases hv with rfl | rfl <;> simp)
      refine ⟨H.has _ z, W.ready z.lt ▸ (f2 _ ?_).le.trans (rd.trans H.reach)⟩
      rw [reads_lone, dotWires, b3]
      rcases hv with rfl | rfl <;> simp [nats]
    simp only [lineWires, lone_wires, vec_nil, nats, Option.toList_none, Option.toList_some, List.map_nil, List.map_cons, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [old _ (.inl rfl), old _ (.inr rfl), ⟨y1, y3⟩]
  · rintro _ ⟨⟩
    have z := W.dotFits d1
    refine ⟨⟨z.1, ⟨z.2.1.left, z.2.1.right, z.2.1.sizes, z.2.1.lanes⟩, z.2.2⟩, ⟨y2.1, y2.2.1, ?_⟩, by simp [a2, a3], vec_nil, vec_nil, .inl rfl⟩
    show a.dot.outer.val ∣ _
    rw [y2.2.2, b6, show a.dot.outer = a.inner.cols from congrArg Dot.outer b5, Nat.mul_one]
    exact Dvd.intro_left _ rfl
  · exact answers_of (d2 ▸ W.isShown (x15 u hu)) ⟨s, W.steps.subset ms, b1, hu⟩
theorem keeps_lateAt {e t : Usize} {on : Bool} (he : e.val < c.growth.ahead.val.length) {after : ℕ} (u : t.val ≤ max after n)
    (hm : n + (dotCost c c.growth.ahead.val[e.val]!.inner + dotCost c c.growth.ahead.val[e.val]!.dot + after) < 2 ^ 31)
    (pk : Packs { c with packs := on } (wire c c.growth.ahead.val[e.val]!.inner.left.wire).slot)
    (ok : (lateAt e t on c).2.refused = false) : Keeps' c (lateAt e t on c).2 := by
  have ma := mem_get he
  obtain ⟨s1, s2, -⟩ := h.steps (step c.plan c.growth.ahead.val[e.val]!.place.val) (mem_get (h.ahead _ ma).1)
  have b := r.ahead _ ma
  have h0 := (((h.kept he).atSlot s2).packed on).need (c.growth.ahead.val[e.val]!.kept = false ∧ c.growth.ahead.val[e.val]!.«name» = c.«name».1)
  have v : (vec (c.growth.ahead.val.set e.val { c.growth.ahead.val[e.val]! with kept := true })).val = _ :=
    vec_val (by have := h.lengths; have := h.small; simp; omega)
  obtain ⟨vr, vb, -, -, -, -, -, -, -, x8, -⟩ := (g.steps _ (h.ahead _ ma).1).get (by omega)
  replace x8 : (step c.plan c.growth.ahead.val[e.val]!.place.val).slot.val < c.plan.terms.slots.val := x8
  have line := fun d H y => late_line h g (d := d) ma b H (y := y)
  unfold lateAt at *
  dsimp only at *
  generalize c.growth.ahead.val[e.val]! = a at *
  have b7 := b.2.2.2.2.2.2
  generalize step c.plan a.place.val = s at *
  obtain ⟨k1, H1⟩ := keeps_marks h g r (d := Build.need { c with
    slot := s.slot, packs := on, growth.ahead := vec (c.growth.ahead.val.set e.val { a with kept := true }) } (a.kept = false ∧ a.«name» = c.«name».1))
    rfl x8 (alike_all _) (wires_all _) (fun z hz => .inl (by
      rcases List.mem_or_eq_of_mem_set (v ▸ hz) with o | rfl
      exacts [⟨z, o, _, _, rfl⟩, ⟨a, ma, _, _, rfl⟩])) (fun _ => rfl)
  have sd : Sides _ a.inner := ⟨H1.has _ (b7 _ (by simp)), H1.has _ (b7 _ (by simp))⟩
  have h1 := h0.keepDot (m := n + dotCost c a.inner + after + 1) (by omega) a.inner c.plan.parties.preparers t ⟨sd.1.lt, sd.2.lt⟩ (by show n + dotCost c a.inner ≤ _; omega) (by omega)
  obtain ⟨k2, H2, -, -, y1, y2, y3⟩ := keeps_keepDot h0 k1.1 k1.2.1 sd c.plan.parties.preparers t
    (by show n + dotCost c a.inner + _ < _; omega) pk ok
  have H : Holds' c _ := ⟨H1.wider.trans H2.wider, fun w x => H2.has w (H1.has w x), H1.reach.trans H2.reach, H1.ties.trans H2.ties,
    H1.factors.trans H2.factors⟩
  have fit := line _ H _ y1 y2 y3 (Build.ruled 39 ||| a.rule)
  have k := k1.trans k2
  clear k1 H1 H2 y1 y2 y3 sd ok line
  generalize keepDot a.inner c.plan.parties.preparers t _ = Y at *
  obtain ⟨k3, H3⟩ := keeps_marks h1 k2.1 k2.2.1 (d := { Y.2 with slot := c.slot, packs := c.packs }) rfl (H.wider.terms ▸ g.slot) (alike_all _) (wires_all _)
    (fun z hz => .inl ⟨z, hz, _, _, rfl⟩) (fun _ => rfl)
  have h2 := (h1.atSlot h.slot).packed c.packs
  generalize ({ Y.2 with slot := c.slot, packs := c.packs } : Program) = Z at *
  have b := addRow_appends h2 ⟨.Short, a.dot.outer, lone (some a.linear), none, s.public, some s.slot, Build.ruled 39 ||| a.rule,
    some { a.dot with right.wire := Y.1 }, vec [], 0#usize⟩
  refine (k.trans k3).trans ⟨k3.1.addRow' _, k3.2.1.append h2 b (newer_nil _) (fun l hl => ?_) (by simp), fun u => u.addRow _⟩
  rw [List.mem_singleton.1 hl]
  exact (fit.mono H3).mono (b.holds h2 (newer_nil _))

end Refine.SeedEngine.Batch.Full

import Refine.SeedEngine.Proof.Full.Defs
/-! # The parts of calls keep Firm -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes most need wire addNode addShown bare addStep addLine told head word_val vec_val snoc_val le_most most_le
  most_append length_le_sum upto knows Admits)

variable [M : Mode] {c : Program} {n m : ℕ}

/-! ## One list changes -/
theorem Firm.withNodes (h : Firm c n) (v : alloc.vec.Vec Node) (h1 : c.plan.nodes.val.length ≤ v.val.length) (h2 : v.val.length ≤ n)
    (hv : ∀ x ∈ v.val, WireRing x.ring ∧ x.count.val ≤ n ∧ x.ready.val ≤ n ∧ x.slot.val < 32 ∧ (∀ a b, x.op = .Second a b ∨ x.op = .Drawn a b → x.op = .Drawn a b ∧ a.val < c.plan.regions.val.length) ∧
      ∀ a, x.op = .Low a → M.firm = true ∧ a.val < v.val.length)
    (hc : ∀ w < c.plan.nodes.val.length, v.val[w]!.count = (node c.plan w).count ∧ v.val[w]!.ring = (node c.plan w).ring) :
    Firm { c with plan.nodes := v } n :=
  { h with
    lengths := ⟨h2, h.lengths.2⟩, nodes := hv
    steps := fun s hs => by obtain ⟨a, b, d, e, f, g⟩ := h.steps s hs; exact ⟨a, b, d, e, fun x hx => (f x hx).trans_le h1, g⟩
    lines := fun s hs => by
      obtain ⟨a, b, d, e, f⟩ := h.lines s hs
      exact ⟨a, fun x hx => ⟨(b x hx).1, (b x hx).2.trans_le h1⟩, d, fun x hx => (e x hx).trans_le h1, f⟩
    ties := fun t ht => by
      obtain ⟨a, b⟩ := h.ties t ht
      refine ⟨le_of_eq_of_le ?_ a, fun w hw => (b w hw).trans_le h1⟩
      exact congrArg List.sum (List.map_congr_left fun w hw => congrArg (·.val) (hc w (b w hw)).1)
    numbers := fun s hs => by obtain ⟨a, b, d⟩ := h.numbers s hs; exact ⟨a, b, fun x hx => (d x hx).trans_le h1⟩
    grown := by have := h.grown; simp only; omega
    ahead := fun s hs => by
      obtain ⟨a, b, d, e, f⟩ := h.ahead s hs
      exact ⟨a, b, d, fun x hx => (e x hx).trans_le h1, (congrArg FormRing (hc _ (e s.inner.left.wire (by simp))).2).mpr f⟩
    stars := le_of_eq_of_le (congrArg List.sum (List.map_congr_left fun L hL => congrArg List.sum (List.map_congr_left fun w hw =>
      congrArg (·.val) (hc w ((h.lines L hL).2.1 w hw).2).1))) h.stars
    extra := fun F e => { h.extra F e with tallies := fun k hk => let y := (h.extra F e).tallies k hk; ⟨y.1, y.2.trans h1⟩ } }
theorem Firm.addNodes (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) (l : List Node) (hm : n ≤ m) (hl : c.plan.nodes.val.length + l.length ≤ m)
    (hx : ∀ x ∈ l, WireRing x.ring ∧ x.count.val ≤ m ∧ x.ready.val ≤ m ∧ x.slot.val < 32 ∧ (∀ a b, x.op = .Second a b ∨ x.op = .Drawn a b → x.op = .Drawn a b ∧ a.val < c.plan.regions.val.length) ∧
      ∀ a, x.op = .Low a → M.firm = true ∧ a.val < c.plan.nodes.val.length) :
    Firm (addNodes l c).2 m := by
  have e : (vec (c.plan.nodes.val ++ l)).val = _ := vec_val (by simp; omega)
  have h' := h.mono hm hs
  refine h'.withNodes _ (by simp [e]) (by simpa [e] using hl) (fun x hy => ?_) fun w hw => by rw [e, get_left _ hw]; exact ⟨rfl, rfl⟩
  rw [e] at hy ⊢
  obtain ⟨a, b, d, f, g, k⟩ := (List.mem_append.1 hy).elim (h'.nodes x) (hx x)
  exact ⟨a, b, d, f, g, fun y z => ⟨(k y z).1, by have := (k y z).2; simp; omega⟩⟩
theorem Firm.withRegions (h : Firm c n) (v : alloc.vec.Vec Region) (h1 : c.plan.regions.val.length ≤ v.val.length)
    (h2 : (v.val.map fun G => G.len.val + 1).sum ≤ n) (hv : Laid v.val n) : Firm { c with plan.regions := v } n :=
  { h with sums := ⟨h.sums.1, h2, h.sums.2.2⟩, regions := hv, grown := by have := h.grown; simp only; omega
           nodes := fun x hx => let ⟨a, b, d, e, f, g⟩ := h.nodes x hx; ⟨a, b, d, e, fun y z o => ⟨(f y z o).1, (f y z o).2.trans_le h1⟩, g⟩ }
theorem Firm.withLines (h : Firm c n) (v : alloc.vec.Vec Line) (h1 : c.plan.lines.val.length ≤ v.val.length)
    (h2 : (v.val.map fun L => (L.count.val + 1) * (L.form.products.val.length + 1) + joinedOf L).sum ≤ n)
    (hv : ∀ L ∈ v.val, WireRing L.ring ∧ (∀ w ∈ starWires L.form, M.firm = true ∧ w < c.plan.nodes.val.length) ∧
      (L.dot = none → formWires L.form ≠ []) ∧
      (∀ w ∈ lineWires L, w < c.plan.nodes.val.length) ∧ (∀ u ∈ L.public, u.val < c.plan.publics.val.length) ∧ ∀ s ∈ L.slot, s.val < 32)
    (h3 : (v.val.map (starOf c.plan)).sum ≤ n) : Firm { c with plan.lines := v } n :=
  { h with sums := ⟨h.sums.1, h.sums.2.1, h2, h.sums.2.2.2⟩, lines := hv, grown := by have := h.grown; simp only; omega
           stars := h3 }
theorem Firm.addShown' (h : Firm c n) (hm : c.plan.publics.val.length + 1 ≤ n) (ring : Ring) {count ready : Usize} (b : Bool)
    (hc : count.val ≤ n ∧ ready.val ≤ n) : Firm (Build.addShown ring count ready b c).2 n := by
  have e : (Build.addShown ring count ready b c).2.plan.publics.val = c.plan.publics.val ++ [⟨ring, count, ready, b⟩] :=
    snoc_val (v := c.plan.publics) _ (by have := h.small; omega)
  have l : c.plan.publics.val.length + 1 = (Build.addShown ring count ready b c).2.plan.publics.val.length := by rw [e]; simp
  exact { h with
    lengths := ⟨h.lengths.1, l ▸ hm, h.lengths.2.2⟩
    publics := fun x hx => by
      rw [e] at hx
      exact (List.mem_append.1 hx).elim (h.publics x) fun y => by rw [List.mem_singleton.1 y]; exact hc
    steps := fun s hs => by
      obtain ⟨a, b, d, e, f, g⟩ := h.steps s hs; exact ⟨a, b, d, e, f, fun x hx => l ▸ Nat.lt_succ_of_lt (g x hx)⟩
    lines := fun s hs => by
      obtain ⟨a, b, d, e, f, g⟩ := h.lines s hs; exact ⟨a, b, d, e, fun x hx => l ▸ Nat.lt_succ_of_lt (f x hx), g⟩ }
theorem Firm.addShown (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) (hm : n + 1 ≤ m) (ring : Ring) {count ready : Usize} (b : Bool)
    (hc : count.val ≤ m ∧ ready.val ≤ m) : Firm (addShown ring count ready b c).2 m :=
  (h.mono (by omega) hs).addShown' (by have := h.lengths; omega) ring b hc
theorem Firm.addNode (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) (hm : n + 1 ≤ m) {x : Node} (hx : WireRing x.ring ∧ x.count.val ≤ m ∧
    x.ready.val ≤ m ∧ x.slot.val < 32 ∧ (∀ a b, x.op = .Second a b ∨ x.op = .Drawn a b → x.op = .Drawn a b ∧ a.val < c.plan.regions.val.length) ∧ ∀ a, x.op = .Low a → M.firm = true ∧ a.val < c.plan.nodes.val.length) :
    Firm (addNode x c).2 m :=
  (h.addNodes hs [x] (by omega) (by have := h.lengths; simp; omega) (by simpa using hx)).need _
theorem Firm.addStep' (h : Firm c n) {s : Step} (hm : (c.plan.steps.val.map fun s => s.count.val + 1).sum + s.count.val + 1 ≤ n)
    (hx : s.round.val ≤ n ∧ s.slot.val < 32 ∧ (s.form.isSome → s.dot = none → 0 < s.round.val) ∧
      (∀ a ∈ s.mask, a.val < c.plan.nodes.val.length) ∧ ∀ u ∈ s.public, u.val < c.plan.publics.val.length) : Firm (Build.addStep s c).2 n := by
  have e : (Build.addStep s c).2.plan.steps.val = c.plan.steps.val ++ [s] :=
    snoc_val (v := c.plan.steps) _ (by have := h.steps_le; have := h.small; omega)
  have l : c.plan.steps.val.length ≤ (Build.addStep s c).2.plan.steps.val.length := by rw [e]; simp
  have old {p} (hp : p < c.growth.steps.val) : step (Build.addStep s c).2.plan p = step c.plan p := by
    unfold step; rw [e, get_left _ (hp.trans_le h.grown.2.1)]
  exact { h with
    sums := ⟨by rw [e]; simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega,
      h.sums.2⟩
    steps := fun x hy => by
      rw [e] at hy
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨a, b, d, e, f⟩ := h.steps x hy
        exact ⟨a, b, d, fun r => e ((Build.addStep_refused ..).1 r).1, f⟩
      · rw [List.mem_singleton.1 hy]
        exact ⟨hx.1, hx.2.1, hx.2.2.1, fun r => ((Build.addStep_refused ..).1 r).2.1, hx.2.2.2⟩
    grown := ⟨h.grown.1, h.grown.2.1.trans l, h.grown.2.2⟩
    ahead := fun a ha => ⟨(h.ahead a ha).1.trans_le l, (h.ahead a ha).2⟩
    rounds := by
      obtain ⟨a, b, d⟩ := h.rounds
      refine ⟨a.trans ?_, fun p hp => by rw [old hp]; exact b p hp, d.trans ?_⟩
      · unfold lastRound
        rw [e, most_append, most_append, List.map_append, most_append]
        exact max_le_max (max_le_max (le_max_left ..) le_rfl) le_rfl
      · exact List.map_congr_left fun r _ => List.filter_congr fun p hp => by rw [old (List.mem_range.1 hp)]
    forced := fun S hS => by
      obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.1 (show c.plan.seals.map _ = some S from hS)
      have := h.forced T hT; have := h.steps_le; have := h.small
      rw [e, List.length_append]
      split
      · show (snoc _ _).val.length ≤ _
        rw [snoc_val _ (by omega)]; simpa using h.forced T hT
      · omega
    extra := fun F e => { h.extra F e with
      summed := ⟨fun a ha => let y := (h.extra F e).summed.1 a ha; ⟨y.1, y.2.trans_le l⟩, (h.extra F e).summed.2⟩ } }
theorem Firm.addStep (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) {s : Step} (hm : n + s.count.val + 1 ≤ m) (hx : s.round.val ≤ m ∧
    s.slot.val < 32 ∧ (s.form.isSome → s.dot = none → 0 < s.round.val) ∧ (∀ a ∈ s.mask, a.val < c.plan.nodes.val.length) ∧
    ∀ u ∈ s.public, u.val < c.plan.publics.val.length) : Firm (addStep s c).2 m :=
  (h.mono (by omega) hs).addStep' (by have := h.sums; omega) hx
/-- A line with a star or none. -/
theorem Firm.addStarred (h : Firm c n) {L : Line}
    (hm : (c.plan.lines.val.map fun L => (L.count.val + 1) * (L.form.products.val.length + 1) + joinedOf L).sum +
      ((L.count.val + 1) * (L.form.products.val.length + 1) + joinedOf L) ≤ n)
    (hz : (c.plan.lines.val.map (starOf c.plan)).sum + starOf c.plan L ≤ n)
    (hx : WireRing L.ring ∧ (∀ w ∈ starWires L.form, M.firm = true ∧ w < c.plan.nodes.val.length) ∧ (L.dot = none → formWires L.form ≠ []) ∧
      (∀ w ∈ lineWires L, w < c.plan.nodes.val.length) ∧ (∀ u ∈ L.public, u.val < c.plan.publics.val.length) ∧ ∀ s ∈ L.slot, s.val < 32) :
    Firm (addRow L c) n := by
  have e : (snoc c.plan.lines L).val = c.plan.lines.val ++ [L] := snoc_val _ (by have := h.lines_le; have := h.small; omega)
  refine h.withLines _ (by simp [e]) (by simpa [e] using hm) (fun x hy => ?_) (by simpa [e] using hz)
  rw [e] at hy
  exact (List.mem_append.1 hy).elim (h.lines x) fun y => by rw [List.mem_singleton.1 y]; exact hx
theorem Firm.addRow' (h : Firm c n) {L : Line}
    (hm : (c.plan.lines.val.map fun L => (L.count.val + 1) * (L.form.products.val.length + 1) + joinedOf L).sum +
      ((L.count.val + 1) * (L.form.products.val.length + 1) + joinedOf L) ≤ n)
    (hx : WireRing L.ring ∧ L.form.star = none ∧ (L.dot = none → formWires L.form ≠ []) ∧ (∀ w ∈ lineWires L, w < c.plan.nodes.val.length) ∧
      (∀ u ∈ L.public, u.val < c.plan.publics.val.length) ∧ ∀ s ∈ L.slot, s.val < 32) : Firm (addRow L c) n :=
  h.addStarred hm (by simpa [starOf, stars_none hx.2.1] using h.stars) ⟨hx.1, by simp [stars_none hx.2.1], hx.2.2⟩
theorem Firm.addRow (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) {L : Line}
    (hm : n + (L.count.val + 1) * (L.form.products.val.length + 1) + joinedOf L ≤ m)
    (hx : WireRing L.ring ∧ L.form.star = none ∧ (L.dot = none → formWires L.form ≠ []) ∧ (∀ w ∈ lineWires L, w < c.plan.nodes.val.length) ∧
      (∀ u ∈ L.public, u.val < c.plan.publics.val.length) ∧ ∀ s ∈ L.slot, s.val < 32) : Firm (addRow L c) m :=
  (h.mono (by omega) hs).addRow' (by have := h.sums.2.2.1; omega) hx
theorem Firm.publics_told (h : Firm c n) (s : Step) : (told s c).2.plan.publics.val.length = c.plan.publics.val.length + 1 ∧
    (told s c).1.2.val = c.plan.publics.val.length ∧ (told s c).2.plan.steps.val.length = c.plan.steps.val.length + 1 ∧
    (told s c).1.1.val = c.plan.steps.val.length := by
  have := h.lengths; have := h.small; have := h.steps_le
  refine ⟨?_, word_val (n := c.plan.publics.val.length) (by omega), ?_, word_val (n := c.plan.steps.val.length) (by omega)⟩
  · rw [Build.told_publics, snoc_val _ (by omega)]; simp
  · rw [Build.told_steps, snoc_val _ (by omega)]; simp
theorem Firm.told (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) {s : Step} (hm : n + s.count.val + 2 ≤ m) (hx : s.round.val ≤ m ∧
    s.slot.val < 32 ∧ (s.form.isSome → s.dot = none → 0 < s.round.val) ∧ s.mask = none) : Firm (told s c).2 m := by
  have y := h.publics_told s
  refine ((h.mono (by omega) hs).addShown' (by have := h.lengths; omega) s.ring (count := s.count) false ⟨by omega, hx.1⟩).addStep'
    (s := { s with «public» := some (word c.plan.publics.val.length) })
    (by have := h.sums.1; show (c.plan.steps.val.map _).sum + s.count.val + 1 ≤ _; omega) ⟨hx.1, hx.2.1, hx.2.2.1, fun a ha => ?_, ?_⟩
  · have : s.mask = some a := ha
    rw [hx.2.2.2] at this; cases this
  · rintro _ ⟨⟩
    exact lt_of_eq_of_lt y.2.1 (lt_of_lt_of_eq (Nat.lt_succ_self _) y.1.symm)
theorem slotsOf_length (c : Program) (ring : Ring) (also : U32) : (slotsOf c ring also).length = (listed also.val).length + 1 := by
  simp [slotsOf]
theorem Firm.slotsOf_lt (h : Firm c n) (ring : Ring) (also : U32) : ∀ s ∈ slotsOf c ring also, s.val < 32 := by
  intro s hs
  rcases List.mem_cons.1 hs with rfl | hs
  · exact h.slotOf_lt ring
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
    exact (word_le j).trans_lt (Proof.mem_listed.1 hj).1
/-- The regions that a drawn wire finds or opens. -/
def opens (c : Program) (u : Use) (family : Family) (ring : Ring) (also : U32) : Region :=
  ⟨u, family, unitOf ring, slotOf c ring, also, c.«name», none, false, 0#usize, 0#usize⟩
def spot (c : Program) (u : Use) (family : Family) (ring : Ring) (also : U32) : ℕ :=
  (((List.range c.plan.regions.val.length).filter fun i =>
    { c.plan.regions.val[i]! with len := 0#usize, start := 0#usize } = opens c u family ring also).getLast?).getD c.plan.regions.val.length
def found (c : Program) (u : Use) (family : Family) (ring : Ring) (also : U32) : List Region :=
  if spot c u family ring also < c.plan.regions.val.length then c.plan.regions.val else c.plan.regions.val ++ opens c u family ring also ::
    (slotsOf c ring also).tail.map fun s => { opens c u family ring also with slot := s, copy := some (word (spot c u family ring also)) }
theorem spot_le (c : Program) (u : Use) (family : Family) (ring : Ring) (also : U32) :
    spot c u family ring also ≤ c.plan.regions.val.length := by
  unfold spot
  cases e : ((List.range c.plan.regions.val.length).filter fun i =>
    { c.plan.regions.val[i]! with len := 0#usize, start := 0#usize } = opens c u family ring also).getLast? with
  | none => simp
  | some i => have := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getLast? e)).1; simp; omega
theorem Firm.found (h : Firm c n) (u : Use) (family : Family) (ring : Ring) (also : U32) : let l := found c u family ring also
    (WireRing ring → Laid l n) ∧ c.plan.regions.val.length ≤ l.length ∧ l.length ≤ c.plan.regions.val.length + (listed also.val).length + 1 ∧
      (l.map fun G => G.len.val + 1).sum ≤ n + (listed also.val).length + 1 ∧ ∀ G ∈ l, G.len.val ≤ n := by
  have s := h.sums.2.1
  unfold Full.found
  split
  · exact ⟨fun _ => h.laid, le_rfl, by omega, by omega, fun G hG => by have := h.region_len hG; omega⟩
  · rename_i e
    have e' := spot_le c u family ring also
    simp only [slotsOf, List.tail_cons, List.map_map]
    refine ⟨fun hr => h.laid.append _ fun i hi => ?_, by simp, by simp; omega, ?_, fun G hG => ?_⟩
    · cases i with
      | zero =>
        refine ⟨unitOf_wire hr, h.position, nofun, rfl, fun _ _ k hk => ?_⟩
        have hk : k < (listed also.val).length := hk
        refine ⟨by simp; omega, ?_⟩
        rw [Nat.zero_add, Nat.add_comm, List.getElem!_cons_succ, getElem!_pos _ _ (by simpa using hk), List.getElem_map]
        show word _ = word (listed also.val)[k]!
        rw [getElem!_pos (listed also.val) k hk]
      | succ i =>
        have hi : i < (listed also.val).length := by simpa using hi
        rw [List.getElem!_cons_succ, getElem!_pos _ _ (by simpa using hi), List.getElem_map]
        refine ⟨unitOf_wire hr, h.position, ?_, rfl, nofun⟩
        rintro _ ⟨⟩
        have := word_le (spot c u family ring also)
        omega
    · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, opens]
      simp only [show (0#usize).val = 0 from rfl, Nat.zero_add, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one]
      omega
    · rcases List.mem_append.1 hG with hG | hG
      · have := h.region_len hG; omega
      · rcases List.mem_cons.1 hG with rfl | hG
        · exact Nat.zero_le _
        · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hG; exact Nat.zero_le _
omit M in
theorem spot_old (u family ring also) (e : spot c u family ring also < c.plan.regions.val.length) :
    { region c.plan (spot c u family ring also) with len := 0#usize, start := 0#usize } = opens c u family ring also := by
  unfold spot at *
  cases x : ((List.range c.plan.regions.val.length).filter fun i =>
    { c.plan.regions.val[i]! with len := 0#usize, start := 0#usize } = opens c u family ring also).getLast? with
  | none => rw [x] at e; exact absurd e (lt_irrefl _)
  | some i => simpa [region] using (List.mem_filter.1 (List.mem_of_getLast? x)).2
theorem Firm.found_lt (h : Firm c n) (u family ring also) : ∀ i < (listed also.val).length + 1,
    spot c u family ring also + i < (Full.found c u family ring also).length := fun i hi => by
  have := spot_le c u family ring also
  unfold Full.found
  split <;> rename_i e
  · have o := spot_old u family ring also e
    have k := (h.regions _ e).2.2.2.2 (congrArg Region.copy o) (congrArg Region.apart o)
    rw [show (region c.plan (spot c u family ring also)).also = also from congrArg Region.also o] at k
    cases i with
    | zero => exact e
    | succ i => have := (k i (by omega)).1; omega
  · simp [slotsOf]; omega
theorem drawnIn_regions (c : Program) (u : Use) (family : Family) (ring : Ring) (count : Usize) (also : U32) (sealed : Bool) :
    (drawnIn u family ring count also sealed c).2.plan.regions = vec ((found c u family ring also).mapIdx fun i H =>
      if spot c u family ring also ≤ i ∧ i < spot c u family ring also + (slotsOf c ring also).length then
        { H with len := word (H.len.val + room ring count.val) } else H) := rfl
theorem Firm.drawnIn_grows (h : Firm c n) (u : Use) (family : Family) (ring : Ring) (count : Usize) (also : U32) (sealed : Bool) :
    let d := (drawnIn u family ring count also sealed c).2
    d.plan.nodes.val.length = c.plan.nodes.val.length + (listed also.val).length + 1 ∧
      c.plan.regions.val.length ≤ d.plan.regions.val.length := by
  have := h.small; have := h.lengths; have := Proof.listed_le also.val; have := h.regions_le
  obtain ⟨-, a, b, -⟩ := h.found u family ring also
  refine ⟨?_, ?_⟩
  · show (vec (c.plan.nodes.val ++ _)).val.length = _
    rw [vec_val (by simp [slotsOf_length]; omega)]; simp [slotsOf_length]; omega
  · rw [drawnIn_regions, vec_val (by simp; omega)]; simpa using a
theorem Firm.drawnIn (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) (u : Use) (family : Family) {ring : Ring} (hr : WireRing ring) {count : Usize}
    (also : U32) (sealed : Bool) (hm : n + ((listed also.val).length + 1) * (room ring count.val + 1) ≤ m) (hc : count.val ≤ m) :
    Firm (drawnIn u family ring count also sealed c).2 m := by
  have := Proof.listed_le also.val; have := h.regions_le
  obtain ⟨a, b, d, e, f⟩ := h.found u family ring also
  replace a := a hr
  have k := h.found_lt u family ring also
  have hk : room ring count.val + 1 ≤ ((listed also.val).length + 1) * (room ring count.val + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hk' : (listed also.val).length + 1 ≤ ((listed also.val).length + 1) * (room ring count.val + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h' := h.mono (m := m) (by omega) hs
  set l := Full.found c u family ring also
  set g : ℕ → Region → Region := fun i H => if spot c u family ring also ≤ i ∧ i < spot c u family ring also + (slotsOf c ring also).length then
    { H with len := word (H.len.val + room ring count.val) } else H with hg
  have v : (vec (l.mapIdx g)).val = l.mapIdx g := vec_val (by simp; omega)
  have len (i) (hi : i < l.length) : (g i l[i]!).len.val = l[i]!.len.val + if spot c u family ring also ≤ i ∧
      i < spot c u family ring also + (slotsOf c ring also).length then room ring count.val else 0 := by
    have := f _ (mem_get hi)
    simp only [hg]; split
    · exact word_val (by omega)
    · rfl
  refine ((h'.withRegions (vec (l.mapIdx g)) (by simpa [v] using b) ?_ ?_).need _).addNodes hs _ le_rfl ?_ fun x hx => ?_
  · rw [v, sum_all, List.length_mapIdx, Finset.sum_congr rfl fun i hi => by
      rw [get_mapIdx g (Finset.mem_range.1 hi), len i (Finset.mem_range.1 hi), Nat.add_right_comm], Finset.sum_add_distrib, ← sum_all
      (fun G : Region => G.len.val + 1), ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have : ((Finset.range l.length).filter fun i => spot c u family ring also ≤ i ∧
        i < spot c u family ring also + (slotsOf c ring also).length).card ≤ (listed also.val).length + 1 := by
      refine (Finset.card_le_card (t := Finset.Ico (spot c u family ring also) (spot c u family ring also + (slotsOf c ring also).length))
        fun i hi => Finset.mem_Ico.2 (Finset.mem_filter.1 hi).2).trans ?_
      simp [slotsOf_length]
    have := Nat.mul_le_mul_right (room ring count.val) this
    rw [Nat.mul_add] at hm
    omega
  · rw [v]
    refine (a.mono (by omega)).change (by simp) fun i hi => ?_
    rw [get_mapIdx g hi, len i hi]
    have := ((a.mono (m := m) (by omega)) i hi).2.2.2.1
    simp only [hg]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, id, by omega, this⟩
  · have := h.lengths.1
    simp [slotsOf_length]; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hx
    refine ⟨hr, hc, Nat.zero_le _, h.slotsOf_lt ring also _ (List.getElem_mem hi), ?_, nofun⟩
    rintro _ _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    refine ⟨rfl, (word_le _).trans_lt ?_⟩
    show _ < (vec (l.mapIdx g)).val.length
    rw [v, List.length_mapIdx]
    exact k i (by simpa [slotsOf_length] using hi)
theorem Firm.apart_grows (h : Firm c n) (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) :
    let d := (apart u ring count slot copy c).2
    d.plan.nodes.val.length = c.plan.nodes.val.length + 1 ∧ d.plan.regions.val.length = c.plan.regions.val.length + 1 := by
  have := h.small; have := h.lengths; have := h.regions_le
  refine ⟨?_, ?_⟩
  · show (snoc c.plan.nodes _).val.length = _
    rw [snoc_val _ (by omega)]; simp
  · show (snoc c.plan.regions _).val.length = _
    rw [snoc_val _ (by omega)]; simp
theorem Firm.apart (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) (u : Use) {ring : Ring} (hr : WireRing ring) {count slot : Usize}
    {copy : Option Usize} (hm : n + room ring count.val + 1 ≤ m) (hc : count.val ≤ m) (h1 : slot.val < 32)
    (h2 : ∀ i ∈ copy, i.val < c.plan.regions.val.length) : Firm (apart u ring count slot copy c).2 m := by
  have := h.regions_le
  have h' := h.mono (m := m) (by omega) hs
  have e (G) : (snoc c.plan.regions G).val = c.plan.regions.val ++ [G] := snoc_val _ (by omega)
  refine ((h'.withRegions (snoc c.plan.regions ⟨u, .All, unitOf ring, slot, 0#u32, c.«name», copy, true, word (room ring count.val), 0#usize⟩)
    (by simp [e]) ?_ ?_).addNodes hs [_] le_rfl (by have := h.lengths; simp; omega) fun x hx => ?_).need _
  · have := h.sums.2.1; have := word_le (room ring count.val)
    simp only [e, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · rw [e]
    refine h'.laid.append _ fun i hi => ?_
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨unitOf_wire hr, h'.position, h2, rfl, nofun⟩
  · rw [List.mem_singleton.1 hx]
    refine ⟨hr, hc, Nat.zero_le _, h1, ?_, nofun⟩
    rintro _ _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    exact ⟨rfl, (word_le _).trans_lt (by show _ < (snoc _ _).val.length; simp [e])⟩
theorem Firm.maskedIn_grows (h : Firm c n) (s : Step) (family : Family) (known also : U32) : let d := maskedIn s family known also c
    d.2.plan.nodes.val.length = c.plan.nodes.val.length + 2 * ((listed also.val).length + 1) ∧
      c.plan.regions.val.length ≤ d.2.plan.regions.val.length ∧ d.2.plan.publics.val.length = c.plan.publics.val.length + 1 ∧
      d.2.plan.steps.val.length = c.plan.steps.val.length + 1 ∧
      d.1.head? = some (word (c.plan.nodes.val.length + (listed also.val).length + 1)) := by
  have := h.small; have := h.lengths; have := Proof.listed_le also.val; have := h.steps_le
  obtain ⟨a, b⟩ := h.drawnIn_grows .Mask family s.ring s.count also false
  refine ⟨?_, b, ?_, ?_, ?_⟩
  · show (vec ((Full.drawnIn .Mask family s.ring s.count also false c).2.plan.nodes.val ++ _)).val.length = _
    rw [vec_val (by simp [slotsOf_length]; omega)]; simp [slotsOf_length]; omega
  · show (snoc c.plan.publics _).val.length = _
    rw [snoc_val _ (by omega)]; simp
  · show (snoc c.plan.steps _).val.length = _
    rw [snoc_val _ (by omega)]; simp
  · show ((List.range' (Full.drawnIn .Mask family s.ring s.count also false c).2.plan.nodes.val.length _).map word).head? = _
    rw [a]; simp [slotsOf_length, List.range'_succ]
theorem Firm.maskedIn (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) {s : Step} (family : Family) (known also : U32) (hr : WireRing s.ring)
    (hm : n + ((listed also.val).length + 1) * (room s.ring s.count.val + 2) + s.count.val + 2 ≤ m) (hx : s.round.val ≤ m ∧ s.slot.val < 32 ∧
      (s.form.isSome → s.dot = none → 0 < s.round.val)) : Firm (maskedIn s family known also c).2 m := by
  have hk : 2 * ((listed also.val).length + 1) ≤ ((listed also.val).length + 1) * (room s.ring s.count.val + 2) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hk' : ((listed also.val).length + 1) * (room s.ring s.count.val + 1) ≤ ((listed also.val).length + 1) * (room s.ring s.count.val + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  obtain ⟨a, -⟩ := h.drawnIn_grows .Mask family s.ring s.count also false
  obtain ⟨b, -, d, -⟩ := h.maskedIn_grows s family known also
  have := h.lengths; have := h.sums.1
  have h1 := (h.drawnIn hs .Mask family hr (count := s.count) also false (by omega) (by omega)).addShown' (by show c.plan.publics.val.length + 1 ≤ _; omega)
    s.ring (count := s.count) (ready := s.round) false ⟨by omega, hx.1⟩
  refine (h1.addNodes hs ((slotsOf c s.ring also).map fun k => ⟨s.ring, s.count, s.round, known, false, k, false, .Shown⟩) le_rfl ?_
    fun x hy => ?_).addStep' (by show (c.plan.steps.val.map _).sum + s.count.val + 1 ≤ _; omega) ⟨hx.1, hx.2.1, hx.2.2, fun w hw => ?_, ?_⟩
  · simp only [Build.addShown_nodes, a, List.length_map, slotsOf_length]; omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    exact ⟨hr, by show s.count.val ≤ _; omega, hx.1, h.slotsOf_lt _ _ _ hk, nofun, nofun⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_of_mem_head? hw)
    have := word_le i
    have := (List.mem_range'_1.1 hi).2
    simp only [List.length_mapIdx, slotsOf_length, Build.need_plan] at this
    exact lt_of_lt_of_eq (by omega) b.symm
  · rintro _ ⟨⟩
    exact lt_of_lt_of_eq ((word_le _).trans_lt (Nat.lt_succ_self _)) d.symm

end Refine.SeedEngine.Batch.Full

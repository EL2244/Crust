import Refine.SeedEngine.Proof.Full.Sorted
import Refine.SeedEngine.Proof.Full.Forms
import Refine.SeedEngine.Proof.Program.Finish.Link
/-! # What the stages of finish keep -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}
open Build (word_val vec_val snoc_val vec_nil)
open Build.Code (Late Short Counts late_snoc)
variable {c' c'' : Program} {m : ℕ}

section
variable [M : Mode]
/-- c' is firm, and has the terms, ties, numbers, modes and wires of c. -/
structure Keep (c c' : Program) (m : ℕ) : Prop where
  firm : Firm c' m
  terms : c'.plan.terms = c.plan.terms
  parties : c'.plan.parties = c.plan.parties
  ties : c'.plan.ties = c.plan.ties
  numbers : c'.plan.numbers = c.plan.numbers
  weighed : c'.plan.weighed = c.plan.weighed
  folds : c'.plan.folds = c.plan.folds
  slot : c'.slot = c.slot
  nodes : c.plan.nodes.val <+: c'.plan.nodes.val
  late : Late c → Late c'
  short : Short c → Short c'
  steps : c.plan.steps.val <+: c'.plan.steps.val
  fresh : ∀ s ∈ c'.plan.steps.val, s ∈ c.plan.steps.val ∨ WireRing s.ring ∧ s.packed = none
  rest : c'.plan.firm = c.plan.firm ∧ c'.plan.run = c.plan.run ∧ c'.«name» = c.«name» ∧ c'.plan.own_wires = c.plan.own_wires ∧
    c'.wide = c.wide ∧ (c'.refused = false → c.refused = false)
theorem Keep.refl (h : Firm c n) : Keep c c n :=
  ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.prefix_rfl, id, id, List.prefix_rfl, fun _ => .inl, rfl, rfl, rfl, rfl, rfl, id⟩
theorem Keep.trans (h : Keep c c' n) (h' : Keep c' c'' m) : Keep c c'' m :=
  ⟨h'.firm, h'.terms.trans h.terms, h'.parties.trans h.parties, h'.ties.trans h.ties, h'.numbers.trans h.numbers, h'.weighed.trans h.weighed,
    h'.folds.trans h.folds, h'.slot.trans h.slot, h.nodes.trans h'.nodes, h'.late ∘ h.late, h'.short ∘ h.short, h.steps.trans h'.steps,
    fun s hs => (h'.fresh s hs).elim (h.fresh s) .inr, h'.rest.1.trans h.rest.1, h'.rest.2.1.trans h.rest.2.1, h'.rest.2.2.1.trans h.rest.2.2.1,
    h'.rest.2.2.2.1.trans h.rest.2.2.2.1, h'.rest.2.2.2.2.1.trans h.rest.2.2.2.2.1, h.rest.2.2.2.2.2 ∘ h'.rest.2.2.2.2.2⟩
theorem Keep.mono (h : Keep c c' n) (hm : n ≤ m) (hs : m < 2 ^ 32 - 2 ^ 22) : Keep c c' m := { h with firm := h.firm.mono hm hs }
theorem Keep.node (h : Keep c c' m) {w : ℕ} (hw : w < c.plan.nodes.val.length) :
    w < c'.plan.nodes.val.length ∧ node c'.plan w = node c.plan w := ⟨hw.trans_le h.nodes.length_le, Build.getElem!_prefix h.nodes hw⟩
theorem Keep.counts (h : Keep c c' m) {w k} (x : Counts c w k) : Counts c' w k := ⟨(h.node x.1).1, by rw [(h.node x.1).2, x.2]⟩
end
theorem same_lines (e : c'.plan.lines = c.plan.lines) (h : Short c) : Short c' := by unfold Short; rwa [e]
theorem late_same (e : c'.plan.steps = c.plan.steps) (h : Late c) : Late c' := by unfold Late; rwa [e]
theorem slotsOf_zero (c : Program) (ring : Ring) : slotsOf c ring 0#u32 = [slotOf c ring] := by simp [slotsOf, listed]
theorem listed_none : (listed (0#u32 : U32).val).length = 0 := by simp [listed]
/-- The wires after drawn and after masked. -/
theorem drawn_nodes (h : c.plan.nodes.val.length + 1 < 2 ^ 32) (u : Use) (family : Family) (ring : Ring) (count : Usize) (b : Bool) :
    ∃ r a, (drawn u family ring count b c).2.plan.nodes.val =
      c.plan.nodes.val ++ [⟨ring, count, 0#usize, knows c family, false, slotOf c ring, b, .Drawn r a⟩] := by
  simp only [drawn, drawnIn, addNodes, slotsOf_zero, List.mapIdx_cons, List.mapIdx_nil, Build.need_plan]
  exact ⟨_, _, vec_val (by simpa using h)⟩
theorem masked_nodes (h : c.plan.nodes.val.length + 2 < 2 ^ 32) (s : Step) (family : Family) (known : U32) :
    ∃ x, (masked s family known c).2.plan.nodes.val =
      c.plan.nodes.val ++ [x, ⟨s.ring, s.count, s.round, known, false, slotOf c s.ring, false, .Shown⟩] := by
  obtain ⟨r, a, e⟩ := drawn_nodes (c := c) (by omega) .Mask family s.ring s.count false
  have e' : (masked s family known c).2.plan.nodes = vec ((drawn .Mask family s.ring s.count false c).2.plan.nodes.val ++
    (slotsOf c s.ring 0#u32).map fun k => ⟨s.ring, s.count, s.round, known, false, k, false, .Shown⟩) := rfl
  rw [e', e, slotsOf_zero, vec_val (by simp; omega)]
  exact ⟨_, by simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
theorem masked_same (s : Step) (family : Family) (known : U32) : let d := (masked s family known c).2
    d.plan.terms = c.plan.terms ∧ d.plan.parties = c.plan.parties ∧ d.plan.ties = c.plan.ties ∧ d.plan.numbers = c.plan.numbers ∧
    d.plan.weighed = c.plan.weighed ∧ d.plan.folds = c.plan.folds ∧ d.slot = c.slot ∧ d.plan.lines = c.plan.lines := by
  dsimp only [masked, maskedIn, Build.addStep, Build.need, addNodes, Build.addShown, drawnIn]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem masked_rest (s : Step) (family : Family) (known : U32) : let d := (masked s family known c).2
    d.plan.firm = c.plan.firm ∧ d.plan.run = c.plan.run ∧ d.«name» = c.«name» ∧ d.plan.own_wires = c.plan.own_wires ∧ d.wide = c.wide ∧
      (d.refused = false → c.refused = false) := by
  dsimp only [masked, maskedIn, Build.addStep, Build.need, addNodes, Build.addShown, drawnIn]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun x => by simp only [Bool.or_eq_false_iff] at x; exact x.1.1⟩
theorem mem_snoc {α : Type} {v : alloc.vec.Vec α} {x y : α} (h : v.val.length + 1 < 2 ^ 32) (hy : y ∈ (snoc v x).val) : y ∈ v.val ∨ y = x := by
  simpa [snoc_val x h] using hy
theorem masked_steps (s : Step) (family : Family) (known : U32) :
    ∃ a u o v, (masked s family known c).2.plan.steps = snoc c.plan.steps { s with mask := a, «public» := u, out := o, also := v } :=
  ⟨_, _, _, _, rfl⟩

variable [M : Mode]
section
variable (h : Firm c n) (hm : m < 2 ^ 32 - 2 ^ 22)
include h
theorem keep_need (p : Prop) : Keep c (need c p) n := ⟨h.need p, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.prefix_rfl, id, id, List.prefix_rfl,
  fun _ => .inl, rfl, rfl, rfl, rfl, rfl, fun x => ((Build.need_refused ..).1 x).1⟩
include hm
theorem keep_drawn (u : Use) (family : Family) {ring : Ring} {count : Usize} (hr : WireRing ring)
    (h1 : n + room ring count.val + count.val + 1 ≤ m) : Keep c (drawn u family ring count false c).2 m := by
  obtain ⟨r, a, e⟩ := drawn_nodes (c := c) (by have := h.lens.1; omega) u family ring count false
  exact ⟨h.drawnIn hm u family hr 0#u32 false (by rw [listed_none]; omega) (by omega), rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by rw [e]; exact List.prefix_append .., late_same rfl, same_lines rfl, List.prefix_rfl, fun _ => .inl, rfl, rfl, rfl, rfl, rfl,
    fun x => by simp only [drawn, drawnIn, addNodes, Build.need_refused] at x; exact x.1⟩
theorem keep_apart (u : Use) {ring : Ring} {count slot : Usize} {copy : Option Usize} (hr : WireRing ring)
    (h1 : n + room ring count.val + count.val + 1 ≤ m) (h2 : slot.val < 32) (h3 : ∀ i ∈ copy, i.val < c.plan.regions.val.length) :
    Keep c (apart u ring count slot copy c).2 m := by
  refine ⟨h.apart hm u hr (by omega) (by omega) h2 h3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, id, id, List.prefix_rfl, fun _ => .inl,
    rfl, rfl, rfl, rfl, rfl, fun x => by simp only [apart, Build.addNode_refused] at x; exact x.1⟩
  show _ <+: (snoc c.plan.nodes _).val
  rw [snoc_val _ (by have := h.lens.1; omega)]; exact List.prefix_append ..
theorem keep_masked (round : Usize) (kind : Kind) {ring : Ring} (count : Usize) (U : U32) (family : Family) (known : U32) (hr : WireRing ring)
    (h1 : n + count.val + room ring count.val + 4 ≤ m) (h2 : 0 < round.val ∧ round.val ≤ m) :
    Keep c (masked (bare round kind ring count U) family known c).2 m ∧
      Counts (masked (bare round kind ring count U) family known c).2 (masked (bare round kind ring count U) family known c).1 count.val := by
  obtain ⟨l1, l2, -⟩ := h.lens
  obtain ⟨x, e⟩ := masked_nodes (c := c) (by omega) (bare round kind ring count U) family known
  obtain ⟨_, _, _, _, e2⟩ := masked_steps (c := c) (bare round kind ring count U) family known
  have f := h.maskedIn hm (s := bare round kind ring count U) family known 0#u32 hr (by rw [listed_none]; simp only [bare]; omega)
    ⟨h2.2, by simp [bare], by simp [bare]⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := masked_same (c := c) (bare round kind ring count U) family known
  refine ⟨⟨f, a1, a2, a3, a4, a5, a6, a7, by rw [e]; exact List.prefix_append .., fun hl => ?_, same_lines a8, by
    rw [e2, snoc_val _ (by omega)]; exact List.prefix_append .., fun s hs => (mem_snoc (by omega) (e2 ▸ hs)).imp_right (by rintro rfl; exact ⟨hr, rfl⟩),
    masked_rest ..⟩, ?_⟩
  · unfold Late; rw [e2]; exact late_snoc (by omega) hl h2.1
  have v : (masked (bare round kind ring count U) family known c).1.val = c.plan.nodes.val.length + 1 :=
    word_val (n := c.plan.nodes.val.length + 1) (by omega)
  unfold Counts node
  rw [v, e]
  simp [bare]
theorem keep_told (s : Step) (h1 : n + s.count.val + 2 ≤ m) (hs : s.round.val ≤ m ∧ s.slot.val < 32 ∧ s.mask = none) (h0 : 0 < s.round.val)
    (hr : WireRing s.ring ∧ s.packed = none) : Keep c (told s c).2 m :=
  ⟨h.told hm h1 ⟨hs.1, hs.2.1, fun _ _ => h0, hs.2.2⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.prefix_rfl,
    fun hl => late_snoc (v := c.plan.steps) (by have := h.lens.2.1; omega) hl h0, id, by
      show _ <+: (snoc c.plan.steps _).val
      rw [snoc_val _ (by have := h.lens.2.1; omega)]; exact List.prefix_append ..,
    fun t ht => (mem_snoc (v := c.plan.steps) (by have := h.lens.2.1; omega) ht).imp_right (by rintro rfl; exact hr), rfl, rfl, rfl, rfl, rfl,
    fun x => ((Build.told_refused ..).1 x).1⟩
theorem keep_given {count ready : Usize} (h1 : n + 1 ≤ m) (h2 : count.val ≤ m) (h3 : ready.val ≤ m) :
    Keep c (given .K count ready 0#u32 c).2 m ∧ (given .K count ready 0#u32 c).1.val < (given .K count ready 0#u32 c).2.plan.nodes.val.length := by
  have l1 := h.lens.1
  have e : (given .K count ready 0#u32 c).2.plan.nodes.val = c.plan.nodes.val ++ [_] := snoc_val (v := c.plan.nodes) _ (by omega)
  refine ⟨⟨(h.need _).addNode hm h1 ⟨Served.wire (.inl (.inr (.inr (.inl rfl)))), h2, h3, h.slotOf_lt _, nofun, nofun⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    e ▸ List.prefix_append .., id, id, List.prefix_rfl, fun _ => .inl, rfl, rfl, rfl, rfl, rfl,
    fun x => by simp only [given, Build.addNode_refused, Build.need_refused] at x; exact x.1.1⟩, ?_⟩
  rw [e]
  show (word c.plan.nodes.val.length).val < _
  rw [word_val (by omega)]; simp
theorem keep_line {ring : Ring} {count : Usize} {f : Form} {w : Option Wire} {u : Option Public} {slot : Option Usize} (rule : ℕ)
    (h1 : n + (count.val + 1) * (f.products.val.length + 1) ≤ m) (hl : WireRing ring ∧ f.star = none ∧ formWires f ≠ [] ∧
    (∀ w ∈ formWires f, w < c.plan.nodes.val.length) ∧ (∀ a ∈ w, a.val < c.plan.nodes.val.length) ∧
    (∀ a ∈ u, a.val < c.plan.publics.val.length) ∧ ∀ s ∈ slot, s.val < 32) (hf : f.products.val.length ≤ 1) :
    Keep c (addLine ring count f w u slot rule c) m := by
  have l := h.lens.2.2.2.1
  refine ⟨h.addRow (L := ⟨ring, count, f, w, u, slot, ruled rule, none, vec [], 0#usize⟩) hm (by simpa [joinedOf] using h1)
    ⟨hl.1, hl.2.1, fun _ => hl.2.2.1, fun a ha => ?_, hl.2.2.2.2.2.1, hl.2.2.2.2.2.2⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.prefix_rfl, id,
    fun hs L hL => ?_, List.prefix_rfl, fun _ => .inl, rfl, rfl, rfl, rfl, rfl, id⟩
  · simp only [lineWires, vec_nil, nats, List.map_nil, List.append_nil, Option.toList_none, List.flatMap_nil, List.mem_append, List.mem_map] at ha
    rcases ha with ha | ⟨b, hb, rfl⟩
    · exact hl.2.2.2.1 a ha
    · exact hl.2.2.2.2.1 b (by simpa using hb)
  · rw [Build.addLine_lines, snoc_val _ (by omega), List.mem_append, List.mem_singleton] at hL
    rcases hL with hL | rfl
    · exact hs L hL
    · exact lt_of_le_of_lt hf (by norm_num)
end
theorem slots_le (h : Firm c n) : c.plan.terms.slots.val ≤ 16 := by obtain ⟨_, _, _, _, _, _, _⟩ := h.terms; omega

end Refine.SeedEngine.Batch.Full.Code

import Refine.SeedEngine.Proof.Full.Rules.Grow
/-! # What the parts of calls append -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc most Within card addNode addShown addStep addLine told knows word_val vec_val snoc_val need_refused)
variable {c : Program} {n : ℕ}

theorem appends_of {d : Program} {N U T L} (e1 : d.plan.nodes.val = c.plan.nodes.val ++ N) (e2 : d.plan.publics.val = c.plan.publics.val ++ U)
    (e3 : d.plan.steps.val = c.plan.steps.val ++ T) (e4 : d.plan.lines.val = c.plan.lines.val ++ L)
    (e : d = { c with plan := { c.plan with nodes := d.plan.nodes, publics := d.plan.publics, steps := d.plan.steps, lines := d.plan.lines
                                            seals := d.plan.seals }
                      refused := d.refused }) (ok : d.refused = false → c.refused = false) : Appends c d N U T L := by
  have r : d.plan.regions = c.plan.regions := by rw [e]
  refine ⟨⟨by rw [e], by rw [e], by rw [e], by simp [e1], fun w hw => by unfold node; rw [e1, get_left _ hw], e3 ▸ List.prefix_append ..,
    e2 ▸ List.prefix_append .., r ▸ le_rfl, fun _ _ => by unfold region; rw [r]; exact ⟨rfl, le_rfl, rfl⟩, by rw [e]; rfl⟩, e1, e2, e3, e4, ?_, ?_,
    fun _ _ => by unfold region; rw [r], ok, by rw [e], by rw [e]⟩ <;> rw [e] <;> simp
theorem need_appends (p : Prop) : Appends c (Build.need c p) [] [] [] [] :=
  appends_of (by simp) (by simp) (by simp) (by simp) rfl fun h => ((need_refused ..).1 h).1
variable [M : Mode]
theorem Core.need (g : Core c) (p : Prop) : Core (Build.need c p) := { g with }
theorem Rest.need (g : Rest c) (p : Prop) : Rest (Build.need c p) := { g with }
omit M in
theorem Unclosed.need (g : Unclosed c) (p : Prop) : Unclosed (Build.need c p) := { g with }

section
variable (h : Firm c n)
include h
theorem Firm.room : c.plan.nodes.val.length + 99 < 2 ^ 32 ∧ c.plan.publics.val.length + 99 < 2 ^ 32 ∧ c.plan.steps.val.length + 99 < 2 ^ 32 ∧
    c.plan.lines.val.length + 99 < 2 ^ 32 ∧ c.plan.regions.val.length + 99 < 2 ^ 32 := by
  have := h.small; have := h.lengths; have := h.steps_le; have := h.lines_le; have := h.regions_le; omega
theorem addNode_appends (x : Node) : Appends c (addNode x c).2 [x] [] [] [] ∧ (addNode x c).1.val = c.plan.nodes.val.length :=
  have := h.room
  ⟨appends_of (snoc_val x (by omega)) (by simp) (by simp) (by simp) rfl fun k => ((need_refused ..).1 k).1, word_val (by omega)⟩
theorem addShown_appends (ring count ready b) : Appends c (addShown ring count ready b c).2 [] [⟨ring, count, ready, b⟩] [] [] ∧
    (addShown ring count ready b c).1.val = c.plan.publics.val.length :=
  have := h.room
  ⟨appends_of (by simp) (snoc_val _ (by omega)) (by simp) (by simp) rfl id, word_val (by omega)⟩
theorem addStep_appends (s : Step) : Appends c (addStep s c).2 [] [] [s] [] ∧ (addStep s c).1.val = c.plan.steps.val.length :=
  have := h.room
  ⟨appends_of (by simp) (by simp) (snoc_val _ (by omega)) (by simp) rfl fun k => ((need_refused ..).1 k).1, word_val (by omega)⟩
theorem addRow_appends (L : Line) : Appends c (addRow L c) [] [] [] [L] :=
  have := h.room
  appends_of (List.append_nil _).symm (List.append_nil _).symm (List.append_nil _).symm (snoc_val _ (by omega)) rfl id
/-- The place with its reply. -/
def toldStep (c : Program) (s : Step) : Step := { s with «public» := some (word c.plan.publics.val.length) }
theorem told_appends (s : Step) : Appends c (told s c).2 [] [⟨s.ring, s.count, s.round, false⟩] [toldStep c s] [] ∧
    (told s c).1 = (word c.plan.steps.val.length, word c.plan.publics.val.length) ∧
    ((told s c).2.refused = false ↔ c.refused = false ∧ 0 < s.round.val ∧ 0 < s.count.val ∧ s.senders.val ≠ 0 ∧
      Within s.senders c.plan.parties.preparers) :=
  have := h.room
  ⟨appends_of (List.append_nil _).symm (snoc_val _ (by omega)) (snoc_val (v := c.plan.steps) _ (by omega)) (List.append_nil _).symm rfl
    fun k => ((need_refused ..).1 k).1, rfl, need_refused ..⟩

/-! ## Drawn wires -/
def apartNode (c : Program) (ring : Ring) (count slot : Usize) : Node :=
  ⟨ring, count, 0#usize, 0#u32, false, slot, false, .Drawn (word c.plan.regions.val.length) 0#usize⟩
def apartRegion (c : Program) (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : Region :=
  ⟨u, .All, unitOf ring, slot, 0#u32, c.«name», copy, true, word (room ring count.val), 0#usize⟩
theorem apart_appends (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : let d := apart u ring count slot copy c
    Appends c d.2 [apartNode c ring count slot] [] [] [] ∧ d.1.val = c.plan.nodes.val.length ∧
    d.2.plan.regions.val = c.plan.regions.val ++ [apartRegion c u ring count slot copy] ∧
    (d.2.refused = false ↔ c.refused = false ∧ 0 < count.val) := by
  have := h.room
  intro d
  have e1 : d.2.plan.nodes.val = c.plan.nodes.val ++ [apartNode c ring count slot] := snoc_val (v := c.plan.nodes) _ (by omega)
  have e2 : d.2.plan.regions.val = c.plan.regions.val ++ [apartRegion c u ring count slot copy] := snoc_val _ (by omega)
  have e3 (r) (hr : r < c.plan.regions.val.length) : region d.2.plan r = region c.plan r := by unfold region; rw [e2, get_left _ hr]
  exact ⟨⟨⟨rfl, rfl, rfl, by simp [e1], fun w hw => by unfold node; rw [e1, get_left _ hw], List.prefix_rfl, List.prefix_rfl, by simp [e2],
    fun r hr => by rw [e3 r hr]; exact ⟨rfl, le_rfl, rfl⟩, rfl⟩, e1, (List.append_nil _).symm, (List.append_nil _).symm, (List.append_nil _).symm,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun r hr => by rw [e3 r hr],
    fun k => ((need_refused ..).1 k).1, rfl, rfl⟩, word_val (n := c.plan.nodes.val.length) (by omega), e2, need_refused ..⟩
/-- The place of the first new wire in its region. -/
def offset (c : Program) (u : Use) (family : Family) (ring : Ring) (also : U32) : Usize := (found c u family ring also)[spot c u family ring also]!.len
def drawnNodes (c : Program) (u : Use) (family : Family) (ring : Ring) (count : Usize) (also : U32) (sealed : Bool) : List Node :=
  (slotsOf c ring also).mapIdx fun i s => ⟨ring, count, 0#usize, knows c family, false, s, sealed,
    .Drawn (word (spot c u family ring also + i)) (offset c u family ring also)⟩
omit M h in
theorem drawnNodes_length (u family ring count also sealed) : (drawnNodes c u family ring count also sealed).length = (listed also.val).length + 1 := by
  simp [drawnNodes, slotsOf_length]
omit M h in
theorem drawnNodes_get (u family ring count also sealed) {i : ℕ} (hi : i < (listed also.val).length + 1) :
    (drawnNodes c u family ring count also sealed)[i]! = ⟨ring, count, 0#usize, knows c family, false, (slotsOf c ring also)[i]!, sealed,
      .Drawn (word (spot c u family ring also + i)) (offset c u family ring also)⟩ := by
  rw [getElem!_pos _ i (by rw [drawnNodes_length]; exact hi), getElem!_pos (slotsOf c ring also) i (by rw [slotsOf_length]; exact hi)]
  simp [drawnNodes]
/-- The regions that a drawn wire finds: the old ones, and the new ones if it opens a region. -/
theorem found_facts (u family ring also) : let l := found c u family ring also; let r := spot c u family ring also
    c.plan.regions.val <+: l ∧ (l.length = c.plan.regions.val.length ∨ r = c.plan.regions.val.length ∧ l.length = r + (listed also.val).length + 1) ∧
    r + (listed also.val).length < l.length ∧ ∀ i < (listed also.val).length + 1, l[r + i]!.slot = (slotsOf c ring also)[i]! ∧
      (c.plan.regions.val.length ≤ r + i → l[r + i]! = { opens c u family ring also with
        slot := (slotsOf c ring also)[i]!, copy := if i = 0 then none else some (word r) }) := by
  intro l r
  have le : r ≤ _ := spot_le c u family ring also
  have sl (i) (hi : i < (listed also.val).length) : (slotsOf c ring also)[i + 1]! = word (listed also.val)[i]! := by
    simp [slotsOf, hi]
  by_cases e : r < c.plan.regions.val.length
  · have el : l = c.plan.regions.val := if_pos e
    have o := spot_old u family ring also e
    have k := (h.regions r e).2.2.2.2 (congrArg Region.copy o) (congrArg Region.apart o)
    rw [show (region c.plan r).also = also from congrArg Region.also o] at k
    have lt : r + (listed also.val).length < c.plan.regions.val.length := by
      rcases Nat.eq_zero_or_pos (listed also.val).length with z | z
      · omega
      · have := (k ((listed also.val).length - 1) (by omega)).1; omega
    refine ⟨el ▸ List.prefix_rfl, .inl (by rw [el]), el ▸ lt, fun i hi => ⟨?_, fun x => by omega⟩⟩
    rw [el]
    cases i with
    | zero => exact congrArg Region.slot o
    | succ i => rw [sl i (by omega), ← (k i (by omega)).2, show r + (i + 1) = r + 1 + i by omega]; rfl
  · have el : l = _ := if_neg e
    have er : r = c.plan.regions.val.length := by omega
    have get (i) (hi : i < (listed also.val).length + 1) : l[r + i]! = { opens c u family ring also with
        slot := (slotsOf c ring also)[i]!, copy := if i = 0 then none else some (word r) } := by
      rw [el, er, get_right]
      cases i with
      | zero => rfl
      | succ i =>
        rw [List.getElem!_cons_succ, getElem!_pos _ _ (by simp [slotsOf]; omega), List.getElem_map, sl i (by omega), ← er]
        simp [slotsOf, show i < (listed also.val).length by omega, r]
    have len : l.length = r + (listed also.val).length + 1 := by rw [el, er]; simp [slotsOf]; omega
    exact ⟨el ▸ List.prefix_append .., .inr ⟨er, len⟩, by omega, fun i hi => ⟨by rw [get i hi], fun _ => get i hi⟩⟩
theorem drawnIn_appends (u : Use) (family : Family) (ring : Ring) (count : Usize) (also : U32) (sealed : Bool)
    (hm : n + room ring count.val < 2 ^ 32) : let d := drawnIn u family ring count also sealed c
    let l := found c u family ring also; let r := spot c u family ring also
    Appends c d.2 (drawnNodes c u family ring count also sealed) [] [] [] ∧
    d.1 = (List.range' c.plan.nodes.val.length ((listed also.val).length + 1)).map word ∧
    (d.2.refused = false ↔ c.refused = false ∧ Build.Admits c family ∧ 0 < count.val) ∧ d.2.plan.regions.val.length = l.length ∧
    ∀ i < l.length, region d.2.plan i = { l[i]! with len := (region d.2.plan i).len } ∧
      (region d.2.plan i).len.val = l[i]!.len.val + if r ≤ i ∧ i ≤ r + (listed also.val).length then room ring count.val else 0 := by
  intro d l r
  have := h.room
  have := Proof.listed_le also.val
  obtain ⟨-, -, b, -, f⟩ := h.found u family ring also
  obtain ⟨p, -⟩ := found_facts h u family ring also
  have e1 : d.2.plan.nodes.val = c.plan.nodes.val ++ drawnNodes c u family ring count also sealed :=
    vec_val (by simp [slotsOf_length]; omega)
  have e2 : d.2.plan.regions.val = l.mapIdx fun i H => if r ≤ i ∧ i < r + (slotsOf c ring also).length then
      { H with len := word (H.len.val + room ring count.val) } else H := by rw [drawnIn_regions]; exact vec_val (by simp; omega)
  have e3 : ∀ i < l.length, region d.2.plan i = { l[i]! with len := (region d.2.plan i).len } ∧
      (region d.2.plan i).len.val = l[i]!.len.val + if r ≤ i ∧ i ≤ r + (listed also.val).length then room ring count.val else 0 := fun i hi => by
    have : l[i]!.len.val ≤ n := f _ (mem_get hi)
    unfold region
    rw [e2, get_mapIdx _ hi, slotsOf_length]
    split
    · exact ⟨rfl, by rw [if_pos (by omega)]; exact word_val (by omega)⟩
    · exact ⟨rfl, by rw [if_neg (by omega)]; rfl⟩
  have e4 (i) (hi : i < c.plan.regions.val.length) : l[i]! = region c.plan i := prefix_get p hi
  refine ⟨⟨⟨rfl, rfl, rfl, by simp [e1], fun w hw => by unfold node; rw [e1, get_left _ hw], List.prefix_rfl, List.prefix_rfl,
    by simpa [e2] using p.length_le, fun i hi => ?_, rfl⟩, e1, (List.append_nil _).symm, (List.append_nil _).symm, (List.append_nil _).symm,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun i hi => ?_, fun k => ((need_refused ..).1 k).1, rfl, rfl⟩,
    by simp [d, drawnIn, addNodes, slotsOf_length], need_refused .., by simp [e2], e3⟩
  all_goals obtain ⟨x, y⟩ := e3 i (hi.trans_le p.length_le); rw [e4 i hi] at x y
  · exact ⟨by rw [x], by omega, by rw [x]⟩
  · rw [x]

/-! ## Places with masks -/
def shownNodes (c : Program) (s : Step) (known also : U32) : List Node :=
  (slotsOf c s.ring also).map fun k => ⟨s.ring, s.count, s.round, known, false, k, false, .Shown⟩
/-- The place with its masks, its reply and its wires. -/
def maskedStep (c : Program) (s : Step) (also : U32) : Step :=
  let k := (listed also.val).length + 1
  let b := c.plan.nodes.val.length
  { s with mask := some (word b), «public» := some (word c.plan.publics.val.length), out := some (word (b + k))
           also := vec ((List.range' 1 (k - 1)).map fun i => (word (b + i), word (b + k + i))) }
theorem maskedIn_appends (s : Step) (family : Family) (known also : U32) (hm : n + room s.ring s.count.val < 2 ^ 32) :
    let d := maskedIn s family known also c; let k := (listed also.val).length + 1
    Appends c d.2 (drawnNodes c .Mask family s.ring s.count also false ++ shownNodes c s known also) [⟨s.ring, s.count, s.round, false⟩]
      [maskedStep c s also] [] ∧ d.1 = (List.range' (c.plan.nodes.val.length + k) k).map word ∧
    d.2.plan.regions = (drawnIn .Mask family s.ring s.count also false c).2.plan.regions ∧
    (d.2.refused = false ↔ (c.refused = false ∧ Build.Admits c family ∧ 0 < s.count.val) ∧ 0 < s.round.val ∧ 0 < s.count.val ∧ s.senders.val ≠ 0 ∧
      Within s.senders c.plan.parties.preparers) := by
  intro d k
  have := h.room
  have := Proof.listed_le also.val
  obtain ⟨a, a1, a2, -⟩ := drawnIn_appends h .Mask family s.ring s.count also false hm
  have la := a.lengths.1
  rw [drawnNodes_length] at la
  have e1 : (drawnIn .Mask family s.ring s.count also false c).2.plan.steps = c.plan.steps := rfl
  have e2 : (drawnIn .Mask family s.ring s.count also false c).2.plan.publics = c.plan.publics := rfl
  have e3 : (drawnIn .Mask family s.ring s.count also false c).2.plan.parties = c.plan.parties := rfl
  simp only [d, maskedIn]
  generalize drawnIn .Mask family s.ring s.count also false c = x at *
  have o : (addNodes (shownNodes c s known also) (addShown s.ring s.count s.round false x.2).2).1 =
      (List.range' (c.plan.nodes.val.length + k) k).map word := by
    show (List.range' x.2.plan.nodes.val.length _).map word = _
    rw [la, shownNodes, List.length_map, slotsOf_length]
  have st : ({ s with
      mask := x.1.head?, «public» := some (word x.2.plan.publics.val.length)
      out := (addNodes (shownNodes c s known also) (addShown s.ring s.count s.round false x.2).2).1.head?
      also := vec (x.1.zip (addNodes (shownNodes c s known also) (addShown s.ring s.count s.round false x.2).2).1).tail } : Step) =
      maskedStep c s also := by
    simp only [o, a1, e2, maskedStep, k, List.range'_succ, List.map_cons, List.head?_cons, List.zip_cons_cons, List.tail_cons, Nat.add_sub_cancel]
    congr 2
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range', Nat.one_mul, Nat.add_assoc]
  refine ⟨?_, o, rfl, by rw [← a2, ← e3]; exact need_refused ..⟩
  have b : Appends x.2 (addStep (maskedStep c s also) (addNodes (shownNodes c s known also) (addShown s.ring s.count s.round false x.2).2).2).2
      (shownNodes c s known also) [⟨s.ring, s.count, s.round, false⟩] [maskedStep c s also] [] :=
    appends_of (vec_val (by simp [shownNodes, slotsOf_length]; omega)) (snoc_val (v := x.2.plan.publics) _ (by rw [e2]; omega))
      (snoc_val (v := x.2.plan.steps) _ (by rw [e1]; omega)) (List.append_nil _).symm rfl fun x => ((need_refused ..).1 x).1
  have y := a.trans b
  rw [List.nil_append, List.nil_append, List.nil_append] at y
  conv at y => arg 2; rw [← st]
  exact y
theorem maskedStep_lists (s : Step) (also : U32) : let k := (listed also.val).length + 1; let b := c.plan.nodes.val.length
    nats (spent (maskedStep c s also)) = List.range' b k ∧ nats (gives (maskedStep c s also)) = List.range' (b + k) k ∧
    (maskedStep c s also).also.val = (List.range' 1 (k - 1)).map fun i => (word (b + i), word (b + k + i)) := by
  intro k b
  have := h.room
  have := Proof.listed_le also.val
  have e : (maskedStep c s also).also.val = _ := vec_val (by simp; omega)
  refine ⟨?_, ?_, e⟩ <;> simp only [spent, gives, e, nats] <;> refine List.ext_getElem (by simp [maskedStep, k]) fun i hi _ => ?_
  all_goals
    have hi : i < k := by simpa [maskedStep, k] using hi
    cases i with
    | zero => simpa [maskedStep] using word_val (by omega)
    | succ i =>
      simp only [maskedStep, Option.toList_some, List.singleton_append, List.map_cons, List.getElem_cons_succ, List.getElem_map,
        List.getElem_range', Nat.one_mul]
      exact (word_val (by omega)).trans (by omega)
theorem newer_masked (s : Step) (also : U32) (hv : s.voids = none) : Newer c [maskedStep c s also] := by
  obtain ⟨a, b, -⟩ := maskedStep_lists h s also
  have := h.room
  intro t ht
  obtain rfl := List.mem_singleton.1 ht
  refine ⟨fun w hw => ?_, fun u hu => ?_⟩
  · rcases List.mem_append.1 hw with hw | hw
    · have : w.val ∈ nats (spent (maskedStep c s also)) := List.mem_map_of_mem hw
      exact (List.mem_range'_1.1 (a ▸ this)).1
    · have : w.val ∈ nats (gives (maskedStep c s also)) := List.mem_map_of_mem hw
      exact (Nat.le_add_right ..).trans (List.mem_range'_1.1 (b ▸ this)).1
  · obtain rfl : u = word c.plan.publics.val.length := by simpa [maskedStep, hv] using hu
    exact (word_val (by omega)).ge
theorem newer_told (s : Step) (hs : s.mask = none ∧ s.out = none ∧ s.also.val = [] ∧ s.voids = none) : Newer c [toldStep c s] := by
  have := h.room
  intro t ht
  obtain rfl := List.mem_singleton.1 ht
  refine ⟨fun w hw => by simp [spent, gives, toldStep, hs] at hw, fun u hu => ?_⟩
  obtain rfl : u = word c.plan.publics.val.length := by simpa [toldStep, hs] using hu
  exact (word_val (by omega)).ge
end

end Refine.SeedEngine.Batch.Full

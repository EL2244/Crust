import Refine.SeedEngine.Proof.Full.Rules.Atoms
/-! # New wires keep Core -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc most Within card addNode addShown addStep addLine told knows one word_val vec_val snoc_val set_val need_refused)
variable {c : Program} {n : ℕ}

theorem pieces_room [Mode] {x : Node} (hr : WireRing x.ring) : pieces x = room x.ring x.count.val := by
  unfold pieces; rcases hr with (((e | e | e | e) | e | e) | ⟨-, k, e, -⟩) | ⟨-, k, e, -⟩ <;> rw [e] <;> simp [room, Build.room]
theorem numbered_unit (k : Usize) : Numbered k.val (unitOf (.Z k)) ∧ Numbered k.val (unitOf (.L k)) := by
  constructor <;> refine ⟨_, by simp [unitOf, Build.unitOf]; rfl, ?_⟩ <;> split_ifs <;> exact word_val (by norm_num)
theorem fits_unitOf [Mode] {ring : Ring} (hr : WireRing ring) : FitsUnit ring (unitOf ring) := by
  rcases hr with (((rfl | rfl | rfl | rfl) | rfl | rfl) | ⟨-, k, rfl, -⟩) | ⟨-, k, rfl, -⟩
  iterate 6 simp [FitsUnit, unitOf]
  exacts [.inl (numbered_unit k).1, (numbered_unit k).2]
theorem Served.unnumbered {ring : Ring} (hr : Served ring) : ¬ ∃ k, Numbered k (unitOf ring) := by
  rintro ⟨k, b, e, -⟩
  rcases unitOf_served hr with x | x | x <;> rw [x] at e <;> cases e
/-- Numbers are drawn on all sets, in one slot. -/
def Drawsafe (ring : Ring) (family : Family) (also : U32) : Prop := (∃ k, Numbered k (unitOf ring)) → family = .All ∧ also = 0#u32
theorem Served.safe {ring : Ring} (hr : Served ring) (family also) : Drawsafe ring family also := fun x => absurd x hr.unnumbered
theorem safe_all (ring : Ring) : Drawsafe ring .All 0#u32 := fun _ => ⟨rfl, rfl⟩
/-- A copy of numbers repeats its original, and no mask is a copy. -/
def Apartsafe (c : Program) (u : Use) (ring : Ring) (count : Usize) (copy : Option Usize) : Prop := ∀ i ∈ copy, plainUse u ≠ .Mask ∧
  ((∃ k, Numbered k (unitOf ring)) → region c.plan i.val = apartRegion c u ring count (region c.plan i.val).slot none)
theorem Served.apartsafe {ring : Ring} (hr : Served ring) {u} (hu : plainUse u ≠ .Mask) (c count copy) : Apartsafe c u ring count copy :=
  fun _ _ => ⟨hu, fun x => absurd x hr.unnumbered⟩
theorem one_pow {j : Usize} (hj : j.val < 32) : (one j).val = 2 ^ j.val := by rw [Build.one_val, Nat.mod_eq_of_lt hj]
theorem one_bit {j : Usize} {i : ℕ} (hj : j.val < 32) (e : (one j).val.testBit i) : i = j.val := by
  rw [one_pow hj, Nat.testBit_two_pow] at e
  exact (of_decide_eq_true e).symm
theorem knows_owns (t : Valid c.plan.terms) {family : Family} (a : Build.Admits c family) {j : ℕ} (hj : j < c.plan.terms.n.val) :
    (knows c family).val.testBit j ↔ Owns family j := by
  cases family with
  | All => simp [knows, Owns]
  | Known p V => exact ⟨one_bit a.1, fun e => by rw [show j = p.val from e, knows, one_pow a.1]; simp⟩
  | One U =>
    have hn := t.2.2.1
    have : 2 ^ c.plan.terms.n.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hn
    have e : (~~~U).val = (~~~U.bv).toNat := rfl
    simp only [knows, UScalar.val_and, Nat.testBit_and, Bool.and_eq_true, Build.holders, Owns]
    rw [set_val (by omega), Nat.testBit_two_pow_sub_one, e, ← BitVec.getLsbD, BitVec.getLsbD_not]
    have : j < 32 := by omega
    show _ ∧ (decide (j < 32) && _) = true ↔ _
    simp only [hj, this, decide_true, Bool.true_and, true_and, Bool.not_eq_true']
    rfl
variable [M : Mode]
theorem Core.slotOf_lt (g : Core c) (ring : Ring) : (slotOf c ring).val < c.plan.terms.slots.val := by
  have := g.slot
  unfold slotOf; split
  · exact Nat.lt_of_le_of_lt (Nat.zero_le _) this
  · exact this
theorem Core.slotsOf_lt (g : Core c) (ring : Ring) {also : U32} (ha : ∀ s ∈ listed also.val, s < c.plan.terms.slots.val) {i : ℕ}
    (hi : i < (listed also.val).length + 1) : ((slotsOf c ring also)[i]!).val < c.plan.terms.slots.val := by
  rcases List.mem_cons.1 (mem_get (l := slotsOf c ring also) (by rw [slotsOf_length]; exact hi)) with e | e
  · rw [e]; exact g.slotOf_lt ring
  · obtain ⟨j, hj, e⟩ := List.mem_map.1 e
    exact e ▸ (word_le j).trans_lt (ha j hj)

variable (h : Firm c n) (g : Core c)
include h g
theorem Core.addShown {ring : Ring} (hr : WireRing ring) (count ready b) : Core (addShown ring count ready b c).2 := by
  have a := (addShown_appends h ring count ready b).1
  have := a.lengths
  exact g.append a (fun _ _ _ => by simp at *; omega) (by simpa using hr) (fun _ _ _ => by simp at *; omega) (by simp)
    (g.regions.same a.wider rfl) (by simp)
theorem Core.addRow (L : Line) : Core (addRow L c) := by
  have a := addRow_appends h L
  have := a.lengths
  exact g.append a (fun _ _ _ => by simp at *; omega) (by simp) (fun _ _ _ => by simp at *; omega) (by simp)
    (g.regions.same a.wider rfl) (by simp)
/-- A wire that is neither drawn nor shown. -/
theorem Core.addNode (x : Node) (h1 : ∀ r a, x.op ≠ .Drawn r a) (h2 : x.op ≠ .Shown)
    (hx : NodeOk (addNode x c).2.plan c.plan.nodes.val.length) : Core (addNode x c).2 := by
  have a := (addNode_appends h x).1
  have l := a.lengths
  have e : node (Build.addNode x c).2.plan c.plan.nodes.val.length = x := a.node_new 0
  refine g.append a (fun w h3 h4 => ?_) (by simp) (fun _ _ _ => by simp only [List.length_nil] at l; omega) (by simp)
    (g.regions.same a.wider rfl) (by simp)
  obtain rfl : w = c.plan.nodes.val.length := by simp only [List.length_singleton] at l; omega
  exact ⟨hx, fun G a o => absurd (e ▸ o) (h1 G a), fun o => absurd (e ▸ o) h2⟩
/-- A place whose masks serve no other place. -/
theorem Core.addStep (s : Step) (hs : Fits (addStep s c).2.plan c.plan.steps.val.length) (hm : (spent s).Nodup ∧ ∀ a ∈ spent s,
    a.val < c.plan.nodes.val.length ∧ Spends c.plan a.val ∧ ∀ t ∈ c.plan.steps.val, a ∉ spent t) (hi : c.plan.run = false → s.inner = none) :
    Core (addStep s c).2 := by
  have a := (addStep_appends h s).1
  have l := a.lengths
  refine g.append a (fun _ _ _ => by simp only [List.length_nil] at l; omega) (by simp) (fun p h3 h4 => ?_) ⟨by simpa using hm.1, fun t ht => List.mem_singleton.1 ht ▸ hm.2⟩
    (g.regions.same a.wider rfl) (by simpa using hi)
  obtain rfl : p = c.plan.steps.val.length := by simp only [List.length_singleton] at l; omega
  exact hs

theorem drawn_spot (u family ring also) {i : ℕ} (hi : i < (listed also.val).length + 1) :
    let G := (found c u family ring also)[spot c u family ring also + i]!
    G.stream = u ∧ G.family = family ∧ G.unit = unitOf ring ∧ G.len = offset c u family ring also ∧
      (i = 0 → G.copy = none ∧ G.apart = false ∧ G.also = also) ∧ (0 < i → G.copy.isSome) := by
  intro G
  obtain ⟨p, -, -, get⟩ := found_facts h u family ring also
  by_cases e : spot c u family ring also < c.plan.regions.val.length
  · have o := spot_old u family ring also e
    have e0 : offset c u family ring also = (region c.plan (spot c u family ring also)).len := congrArg Region.len (prefix_get p e)
    have o1 := congrArg Region.copy o
    have o2 := congrArg Region.apart o
    have o3 : (region c.plan (spot c u family ring also)).also = also := congrArg Region.also o
    cases i with
    | zero =>
      have : G = _ := prefix_get p e
      rw [this]
      exact ⟨congrArg Region.stream o, congrArg Region.family o, congrArg Region.unit o, e0.symm, fun _ => ⟨o1, o2, o3⟩, nofun⟩
    | succ i =>
      have lt := ((h.regions _ e).2.2.2.2 o1 o2 i (by rw [o3]; omega)).1
      obtain ⟨y1, y2, y3, y4, y5⟩ := g.regions.copied _ e o1 o2 i (by rw [o3]; omega)
      have : G = region c.plan (spot c u family ring also + 1 + i) := by
        rw [show G = (found c u family ring also)[spot c u family ring also + 1 + i]! by simp only [G, Nat.add_assoc, Nat.add_comm 1 i]]
        exact prefix_get p lt
      rw [this]
      exact ⟨y5.trans (congrArg Region.stream o), y4.trans (congrArg Region.family o), y3.trans (congrArg Region.unit o), y1.trans e0.symm,
        nofun, fun _ => y2⟩
  · have a : G = _ := (get i hi).2 (by omega)
    have b := (get 0 (by omega)).2 (by omega)
    rw [a, offset, show spot c u family ring also = spot c u family ring also + 0 from rfl, b]
    exact ⟨rfl, rfl, rfl, rfl, fun z => ⟨if_pos z, rfl, rfl⟩, fun z => by simp [Nat.ne_of_gt z]⟩
/-- The region of new wire number i. -/
theorem drawn_region (u family ring count also sealed) (hm : n + room ring count.val < 2 ^ 32) {i : ℕ} (hi : i < (listed also.val).length + 1) :
    let P := (drawnIn u family ring count also sealed c).2.plan; let r := spot c u family ring also + i; let G := region P r
    r < P.regions.val.length ∧ (word r).val = r ∧ G.stream = u ∧ G.family = family ∧ G.unit = unitOf ring ∧ G.slot = (slotsOf c ring also)[i]! ∧
      G.len.val = (offset c u family ring also).val + room ring count.val := by
  intro P r G
  obtain ⟨-, -, -, l, e⟩ := drawnIn_appends h u family ring count also sealed hm
  obtain ⟨-, -, lt, get⟩ := found_facts h u family ring also
  obtain ⟨-, -, b, -⟩ := h.found u family ring also
  obtain ⟨y1, y2, y3, y4, -⟩ := drawn_spot h g u family ring also hi
  obtain ⟨x1, x2⟩ := e r (by omega)
  have := h.room; have := Proof.listed_le also.val
  have l : P.regions.val.length = _ := l
  refine ⟨by omega, word_val (by omega), ?_, ?_, ?_, ?_, by rw [x2, y4, if_pos (by omega)]⟩ <;> rw [show G = _ from x1]
  exacts [y1, y2, y3, (get i hi).1]
theorem Core.drawnIn (u : Use) (family : Family) {ring : Ring} (hr : WireRing ring) (count : Usize) (also : U32) (sealed : Bool)
    (hm : n + room ring count.val < 2 ^ 32) (hc : count.val < cap) (ha : ∀ s ∈ listed also.val, s < c.plan.terms.slots.val)
    (ok : (drawnIn u family ring count also sealed c).2.refused = false) (hz : Drawsafe ring family also) :
    Core (drawnIn u family ring count also sealed c).2 := by
  obtain ⟨a, -, k, len, e⟩ := drawnIn_appends h u family ring count also sealed hm
  obtain ⟨p, two, lt, get⟩ := found_facts h u family ring also
  have reg := fun i hi => drawn_region h g u family ring count also sealed hm (i := i) hi
  have spt := fun i hi => drawn_spot h g u family ring also (i := i) hi
  obtain ⟨-, ad, c0⟩ := k.1 ok
  have la := a.lengths
  rw [drawnNodes_length] at la
  set d := (Full.drawnIn u family ring count also sealed c).2
  set l := found c u family ring also
  set r := spot c u family ring also
  set k := (listed also.val).length
  have nd (i) (hi : i < k + 1) : node d.plan (c.plan.nodes.val.length + i) = _ := (a.node_new i).trans (drawnNodes_get u family ring count also sealed hi)
  have old (i) (hi : i < c.plan.regions.val.length) : l[i]! = region c.plan i := prefix_get p hi
  have pc (i) (hi : i < k + 1) : pieces (node d.plan (c.plan.nodes.val.length + i)) = room ring count.val := by
    rw [nd i hi]; exact pieces_room hr
  refine g.append a (fun w h1 h2 => ?_) (by simp) (fun _ _ _ => by simp only [List.length_nil] at la; omega) (by simp)
    ⟨fun i hi => ?_, fun i hi x y j hj => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ (by simp)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    have hi : i < k + 1 := by omega
    obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := reg i hi
    refine ⟨?_, fun G x o => ?_, fun o => by rw [nd i hi] at o; cases o⟩
    · unfold NodeOk
      have := pc i hi
      simp only [nd i hi] at this ⊢
      exact ⟨hr.ok, c0, hc, g.slotsOf_lt ring ha hi, by rw [r2]; exact r1, by rw [r2, r7, this], rfl, .inl (by rw [r2, r6]),
        by rw [r2, r5]; exact fits_unitOf hr⟩
    · rw [nd i hi] at o
      obtain ⟨rfl, rfl⟩ := Op.Drawn.inj o
      refine ⟨fun j hj => by rw [r2, r4, Knows, nd i hi]; exact knows_owns h.terms ad hj, fun v hv b o' => ?_⟩
      by_cases z : v < c.plan.nodes.val.length
      · rw [a.node z] at o' ⊢
        have := drawn_lt (g.nodes v z) o'
        rw [r2] at this
        rw [← (spt i hi).2.2.2.1, old _ this.1]; exact this.2
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 z)
        rw [nd j (by omega)] at o'
        have := congrArg (·.val) (Op.Drawn.inj o').1
        rw [r2, (reg j (by omega)).2.1] at this
        omega
  · by_cases o : i < c.plan.regions.val.length
    · obtain ⟨y1, y2, y3, y4⟩ := g.regions.regions i o
      obtain ⟨-, z1, z2, z3, -, z4, z5, -⟩ := a.wider.parts o
      simp only [z1, z2, z3, z4, z5]
      exact ⟨y1, y2, fun j hj => (a.wider.parts (((h.regions i o).2.2.1 j hj).trans o)).2.2.1.trans (y3 j hj), y4⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = r + j := ⟨i - r, by omega⟩
      have hj : j < k + 1 := by omega
      rw [(e _ (by omega)).1, (get j hj).2 (by omega)]
      refine ⟨g.slotsOf_lt ring ha hj, fun q V x => ?_, fun q x => ?_, fun x => (g.batch x).1⟩
      · obtain rfl : family = .Known q V := x
        exact ad.1
      · obtain rfl : word r = q := by
          by_cases z : j = 0 <;> simp [z] at x
          exact x
        exact (reg 0 (by omega)).2.1 ▸ (reg 0 (by omega)).2.2.2.2.1
  · obtain ⟨x1, x2⟩ := e i (by omega)
    rw [x1] at x y hj
    have mid : ∀ j, 0 < j → j ≤ k → i ≠ r + j := by
      rintro j z z' rfl
      have := (spt j (by omega)).2.2.2.2.2 z
      rw [show l[r + j]!.copy = none from x] at this; cases this
    by_cases o : i < c.plan.regions.val.length
    · rw [old i o] at x y hj x1 x2
      have hj : j < (listed (region c.plan i).also.val).length := hj
      have cp := g.regions.copied i o x y
      have lt' := ((h.regions i o).2.2.2.2 x y j hj).1
      obtain ⟨y1, y2, y3, y4, y5⟩ := cp j hj
      obtain ⟨z1, z2⟩ := e (i + 1 + j) (by omega)
      rw [old _ lt'] at z1 z2
      have same : (r ≤ i + 1 + j ∧ i + 1 + j ≤ r + k) ↔ (r ≤ i ∧ i ≤ r + k) := by
        rcases lt_trichotomy i r with z | z | z
        · refine ⟨fun w => ?_, fun w => by omega⟩
          have := (cp (r - i - 1) (by omega)).2.1
          rw [show i + 1 + (r - i - 1) = r by omega, ← old r (by omega), show l[r]!.copy = none from ((spt 0 (by omega)).2.2.2.2.1 rfl).1] at this
          cases this
        · have : (region c.plan i).also = also := by rw [← old i o, z]; exact ((spt 0 (by omega)).2.2.2.2.1 rfl).2.2
          rw [this] at hj
          omega
        · have := mid (i - r) (by omega)
          omega
      refine ⟨UScalar.eq_of_val_eq (by rw [z2, x2, y1, if_congr same rfl rfl]), ?_, ?_, ?_, ?_⟩ <;> rw [z1]
      · exact y2
      all_goals rw [x1]; assumption
    · obtain rfl : i = r := by have := mid (i - r); omega
      have hj : j < k := by
        have := ((spt 0 (by omega)).2.2.2.2.1 rfl).2.2
        rwa [show l[r]!.also = also from this] at hj
      obtain ⟨-, -, a1, a2, a3, -, a4⟩ := reg 0 (by omega)
      obtain ⟨-, -, b1, b2, b3, -, b4⟩ := reg (j + 1) (by omega)
      have b5 := (spt (j + 1) (by omega)).2.2.2.2.2 (by omega)
      rw [show r + 1 + j = r + (j + 1) by omega]
      exact ⟨UScalar.eq_of_val_eq (b4.trans a4.symm), by rw [(e _ (by omega)).1]; exact b5, b3.trans a3.symm, b2.trans a2.symm, b1.trans a1.symm⟩
  · by_cases z : r ≤ i ∧ i ≤ r + k
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le z.1
      have hj : j < k + 1 := by omega
      exact ⟨c.plan.nodes.val.length + j, by omega, _, _, by rw [nd j hj], (reg j hj).2.1, by rw [pc j hj, (reg j hj).2.2.2.2.2.2]⟩
    · have o : i < c.plan.regions.val.length := by omega
      obtain ⟨w, hw, G, x, y1, y2, y3⟩ := g.regions.filled i o
      exact ⟨w, by omega, G, x, by rw [a.node hw, y1], y2, by rw [a.node hw, y3, (e i (by omega)).2, if_neg z, old i o]; rfl⟩
  · have k0 (x : ∃ q, Numbered q (unitOf ring)) : k = 0 := by simp only [k, (hz x).2]; simp [listed]
    by_cases o : i < c.plan.regions.val.length
    · have still (j) (hj : j < c.plan.regions.val.length) (x : ∃ q, Numbered q (region c.plan j).unit) (y : (region c.plan j).apart = true) :
          region d.plan j = region c.plan j := by
        obtain ⟨x1, x2⟩ := e j (by omega)
        rw [if_neg, old j hj] at x2
        · rw [x1, old j hj, UScalar.eq_of_val_eq x2]
        · intro z
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le z.1
          have s := spt q (by omega)
          rw [old _ hj] at s
          obtain rfl : q = 0 := by have := k0 (s.2.2.1 ▸ x); omega
          rw [(s.2.2.2.2.1 rfl).2.1] at y; cases y
      obtain ⟨-, z1, z2, -, -, z4, -⟩ := a.wider.parts o
      intro G x
      have x' := z2 ▸ x
      obtain ⟨y1, y2⟩ := g.regions.wide i o x'
      refine ⟨z1.trans y1, fun j hj => ?_⟩
      have hj' := z4 ▸ hj
      obtain ⟨w1, w2, w3, w4⟩ := y2 j hj'
      have lt := ((h.regions i o).2.2.1 j hj').trans o
      simp only [G, still i o x' w3, still j lt ((g.regions.regions i o).2.2.1 j hj' ▸ x') w2]
      exact ⟨w1, w2, w3, w4⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = r + j := ⟨i - r, by omega⟩
      have hj : j < k + 1 := by omega
      rw [(e _ (by omega)).1, (get j hj).2 (by omega)]
      intro G x
      obtain rfl : j = 0 := by have := k0 x; omega
      exact ⟨(hz x).1, nofun⟩
  · by_cases o : i < c.plan.regions.val.length
    · obtain ⟨z0, -, -, -, -, z4, -, z5⟩ := a.wider.parts o
      simp only [z0, z4, z5]
      exact g.regions.lone i o
    · obtain ⟨j, rfl⟩ : ∃ j, i = r + j := ⟨i - r, by omega⟩
      have hj : j < k + 1 := by omega
      rw [(e _ (by omega)).1, (get j hj).2 (by omega)]
      intro G x
      refine .inl fun z => ?_
      have : k = 0 := by simp only [k, show also.val = 0 from z]; simp [listed]
      obtain rfl : j = 0 := by omega
      cases x
/-- The new wires come from the stream u, and so do the new regions. -/
theorem drawn_from (u family ring count also sealed) (hm : n + room ring count.val < 2 ^ 32) :
    let P := (Full.drawnIn u family ring count also sealed c).2.plan
    (∀ i < (listed also.val).length + 1, From P (c.plan.nodes.val.length + i) (plainUse u)) ∧
    ∀ r, c.plan.regions.val.length ≤ r → r < P.regions.val.length → (region P r).stream = u := by
  obtain ⟨a, -, -, len, -⟩ := drawnIn_appends h u family ring count also sealed hm
  obtain ⟨-, two, -⟩ := found_facts h u family ring also
  refine ⟨fun i hi => ?_, fun r h1 h2 => ?_⟩
  · obtain ⟨-, r2, r3, -⟩ := drawn_region h g u family ring count also sealed hm hi
    exact ⟨_, _, by rw [a.node_new, drawnNodes_get _ _ _ _ _ _ hi], by rw [r2, r3]⟩
  · obtain ⟨j, rfl⟩ : ∃ j, r = spot c u family ring also + j := ⟨r - spot c u family ring also, by omega⟩
    exact (drawn_region h g u family ring count also sealed hm (by omega)).2.2.1
theorem Core.apart (u : Use) {ring : Ring} (hr : WireRing ring) (count slot : Usize) (copy : Option Usize)
    (hm : room ring count.val < 2 ^ 32) (hc : count.val < cap) (hs : slot.val < c.plan.terms.slots.val)
    (hk : ∀ i ∈ copy, i.val < c.plan.regions.val.length ∧ (region c.plan i.val).unit = unitOf ring)
    (ok : (apart u ring count slot copy c).2.refused = false) (hz : Apartsafe c u ring count copy) : let d := (apart u ring count slot copy c).2
    Core d ∧ From d.plan c.plan.nodes.val.length (plainUse u) := by
  intro d
  obtain ⟨a, -, e, k⟩ := apart_appends h u ring count slot copy
  replace a : Appends c d _ _ _ _ := a
  replace e : d.plan.regions.val = _ := e
  have := h.room
  have la := a.lengths
  have nd : node d.plan c.plan.nodes.val.length = apartNode c ring count slot := a.node_new 0
  have old (i) (hi : i < c.plan.regions.val.length) : region d.plan i = region c.plan i := by unfold region; rw [e, get_left _ hi]
  have new : region d.plan c.plan.regions.val.length = apartRegion c u ring count slot copy := by
    unfold region; rw [e]; exact get_right _ _ 0
  have wr : (word c.plan.regions.val.length).val = _ := word_val (by omega)
  have lr : d.plan.regions.val.length = c.plan.regions.val.length + 1 := by rw [e]; simp
  have pc : pieces (apartNode c ring count slot) = room ring count.val := pieces_room hr
  have ln : (apartRegion c u ring count slot copy).len.val = room ring count.val := word_val hm
  refine ⟨g.append a (fun w h1 h2 => ?_) (by simp) (fun _ _ _ => by simp only [List.length_nil] at la; omega) (by simp)
    ⟨fun i hi => ?_, fun i hi x y j hj => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ (by simp), _, _, by rw [nd]; rfl, by rw [wr, new]; rfl⟩
  · obtain rfl : w = c.plan.nodes.val.length := by simp only [List.length_singleton] at la; omega
    refine ⟨?_, fun G x o => ?_, fun o => by rw [nd] at o; cases o⟩
    · unfold NodeOk
      simp only [nd]
      exact ⟨hr.ok, (k.1 ok).2, hc, hs, by rw [wr]; omega, by rw [wr, new, pc, ln]; simp, rfl, .inl (by rw [wr, new]; rfl),
        by rw [wr, new]; exact fits_unitOf hr⟩
    · rw [nd] at o
      obtain ⟨rfl, rfl⟩ := Op.Drawn.inj o
      refine ⟨fun j _ => by rw [wr, new, Knows, nd]; simp [apartNode, apartRegion, Owns], fun v hv b o' => ?_⟩
      rw [a.node hv] at o'
      have := (drawn_lt (g.nodes v hv) o').1
      omega
  · by_cases o : i < c.plan.regions.val.length
    · obtain ⟨y1, y2, y3, y4⟩ := g.regions.regions i o
      rw [old i o]
      exact ⟨y1, y2, fun j hj => by rw [old _ (((h.regions i o).2.2.1 j hj).trans o)]; exact y3 j hj, y4⟩
    · obtain rfl : i = c.plan.regions.val.length := by omega
      rw [new]
      exact ⟨hs, nofun, fun j hj => by rw [old _ (hk j hj).1]; exact (hk j hj).2, fun x => (g.batch x).1⟩
  · by_cases o : i < c.plan.regions.val.length
    · rw [old i o] at x y hj ⊢
      rw [old _ ((h.regions i o).2.2.2.2 x y j hj).1]
      exact g.regions.copied i o x y j hj
    · obtain rfl : i = c.plan.regions.val.length := by omega
      rw [new] at y; cases y
  · by_cases o : i < c.plan.regions.val.length
    · obtain ⟨w, hw, G, x, y1, y2, y3⟩ := g.regions.filled i o
      exact ⟨w, by omega, G, x, by rw [a.node hw, y1], y2, by rw [a.node hw, y3, old i o]⟩
    · obtain rfl : i = c.plan.regions.val.length := by omega
      exact ⟨c.plan.nodes.val.length, by simp only [List.length_singleton] at la; omega, _, _, by rw [nd]; rfl, wr, by rw [nd, new, pc, ln]; simp⟩
  · by_cases o : i < c.plan.regions.val.length
    · rw [old i o]
      exact fun x => ⟨(g.regions.wide i o x).1, fun j hj => by
        rw [old _ (((h.regions i o).2.2.1 j hj).trans o)]; exact (g.regions.wide i o x).2 j hj⟩
    · obtain rfl : i = c.plan.regions.val.length := by omega
      rw [new]
      exact fun x => ⟨rfl, fun j hj => by rw [old _ (hk j hj).1, (hz j hj).2 x]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
  · by_cases o : i < c.plan.regions.val.length
    · rw [old i o]; exact g.regions.lone i o
    · obtain rfl : i = c.plan.regions.val.length := by omega
      rw [new]
      exact fun x => let ⟨j, hj⟩ := Option.isSome_iff_exists.1 x; .inr (hz j hj).1

end Refine.SeedEngine.Batch.Full

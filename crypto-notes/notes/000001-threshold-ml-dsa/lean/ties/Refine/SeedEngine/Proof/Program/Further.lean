import Refine.SeedEngine.Proof.Program.Effects
/-! # What the calls note, zeros, sum_of and source_in_all_slots return and add -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c : Program} {n : ℕ}

theorem note_effect {j count r} (h : May c (.note j count r)) : let a := note j count r c
    Told c a.2 a.1.2 ⟨.Residue, count, r, false⟩ ∧
      Placed c a.2 a.1.1.val { bare r (.Note j) .Residue count (one j) with «public» := some a.1.2 } ∧
      (a.2.refused = false ↔ c.refused = false ∧ j.val < 32 ∧ c.plan.parties.preparers.val.testBit j.val ∧ 0 < count.val ∧ 0 < r.val) := by
  obtain ⟨n, hs, -⟩ := h.sound
  refine ⟨told_last hs rfl, placed_word hs rfl, ?_⟩
  have : (one j).val ≠ 0 := by rw [one_val]; positivity
  simp only [note, told_refused, need_refused, bare, need_plan]
  exact ⟨fun ⟨⟨a, b⟩, d, e, _, f⟩ => ⟨a, b, (within_one b).1 f, e, d⟩, fun ⟨a, b, f, e, d⟩ => ⟨⟨a, b⟩, d, e, this, (within_one b).2 f⟩⟩
theorem zeros_effect {count} (h : May c (.zeros count)) : let r := zeros count c
    Made c r.2 r.1 ⟨.Bit, count, 0#usize, set (2 ^ 32 - 1), false, c.slot, false, .Zero⟩ ∧
      (r.2.refused = false ↔ c.refused = false ∧ 0 < count.val) := by
  obtain ⟨n, hs, -⟩ := h.sound
  exact ⟨by simpa [zeros, newNode_eq] using made_last hs (c' := (zeros count c).2) rfl fun _ a => .inl a, by simp [zeros, newNode_eq]⟩
theorem sumOf_effect {l b} (h : May c (.sumOf l b)) : let r := sumOf l b c; let count := (wire c l[0]!).count
    ∃ (t : Usize) (known : U32) (v : alloc.vec.Vec _), t.val = most (l.map fun x => (wire c x).ready.val) ∧
      (∀ j, known.val.testBit j ↔ j < 32 ∧ ∀ x ∈ l, (wire c x).known.val.testBit j) ∧ v.val = l ∧
      Made c r.2 r.1 ⟨.Bit, count, t, known, false, c.slot, false, .Sum v b⟩ ∧
      (r.2.refused = false ↔ c.refused = false ∧ (∀ x ∈ l, IsBits c x count) ∧ 0 < count.val) := by
  obtain ⟨n, hs, hc⟩ := h.sound
  obtain ⟨_, -, ho, -⟩ := h
  simp only [Call.cost] at hc
  have a : most (l.map fun x => (wire c x).ready.val) ≤ n := most_le fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (hs.wire (ho.2 y hy).1).2.2.1
  refine ⟨word _, _, vec l, word_val (by omega), fun j => ?_, vec_val (by omega),
    by simpa [sumOf, newNode_eq] using made_last hs (c' := (sumOf l b c).2) rfl fun _ a => .inl a, ?_⟩
  · exact (testBit_foldl (fun x : Wire => (wire c x).known) ..).trans (and_congr_left' (testBit_full j))
  · simp only [sumOf, newNode_eq, addNode_refused, need_refused]; tauto

/-- The node in slot s, which reads region number s after those of c. -/
def slotNodeAs (c : Program) (ring : Ring) (count : Usize) (sealed : Bool) (s : ℕ) : Node :=
  ⟨ring, count, 0#usize, 0#u32, false, word s, sealed, .Drawn (word (c.plan.regions.val.length + s)) 0#usize⟩
def slotRegionAs (c : Program) (ring : Ring) (count : Usize) (unit : program.Unit) (s : ℕ) : Region :=
  apartRegionAs .Source ring count (word s) (if 0 < s then some (word c.plan.regions.val.length) else none) unit
abbrev slotNode (c : Program) (count : Usize) (s : ℕ) : Node := slotNodeAs c .K count false s
abbrev slotRegion (c : Program) (count : Usize) (s : ℕ) : Region := slotRegionAs c .K count (unitOf .K) s
theorem inSlotsAs_lists (h : Sound c n) {ring : Ring} (hr : RingOk ring) (count : Usize) {unit : program.Unit} (hu : UnitOk unit)
    (sealed : Bool) (hc : count.val ≤ room ring count.val) (k : ℕ) (hk : k ≤ c.plan.terms.slots.val)
    (h1 : n + k * (room ring count.val + 1) < 2 ^ 32 - 2 ^ 20) : let a := inSlotsAs c ring count unit sealed k
    a.1 = (List.range k).map (fun s => word (c.plan.nodes.val.length + s)) ∧
      a.2.plan.nodes.val = c.plan.nodes.val ++ (List.range k).map (slotNodeAs c ring count sealed) ∧
      a.2.plan.regions.val = c.plan.regions.val ++ (List.range k).map (slotRegionAs c ring count unit) ∧
      (a.2.refused = false ↔ c.refused = false ∧ (0 < k → 0 < count.val)) := by
  induction k with
  | zero => exact ⟨rfl, (List.append_nil _).symm, (List.append_nil _).symm, by simp [inSlotsAs]; rfl⟩
  | succ k ih =>
    have e : (k + 1) * (room ring count.val + 1) = k * (room ring count.val + 1) + (room ring count.val + 1) := by ring
    obtain ⟨a1, a2, a3, a4⟩ := ih (by omega) (by omega)
    obtain ⟨s, l, -⟩ := h.inSlotsAs hr count hu sealed k hc (by omega) (by omega)
    rw [inSlotsAs_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [apartAs_fst, a1, a2, List.range_succ]; simp
    · simp only [apartAs_nodes, s.snoc_nodes, a2, List.range_succ, apartNodeAs, l]; simp [slotNodeAs]
    · simp only [apartAs_regions, s.snoc_regions, a3, List.range_succ]; simp [slotRegionAs]
    · simp only [apartAs_refused, a4]
      exact ⟨fun x => ⟨x.1.1, fun _ => x.2⟩, fun x => ⟨⟨x.1, fun _ => x.2 k.succ_pos⟩, x.2 k.succ_pos⟩⟩
theorem inSlots_lists (h : Sound c n) (count : Usize) (k : ℕ) (hk : k ≤ c.plan.terms.slots.val)
    (h1 : n + k * (4 * count.val + 1) < 2 ^ 32 - 2 ^ 20) : let a := inSlots c count k
    a.1 = (List.range k).map (fun s => word (c.plan.nodes.val.length + s)) ∧
      a.2.plan.nodes.val = c.plan.nodes.val ++ (List.range k).map (slotNode c count) ∧
      a.2.plan.regions.val = c.plan.regions.val ++ (List.range k).map (slotRegion c count) ∧
      (a.2.refused = false ↔ c.refused = false ∧ (0 < k → 0 < count.val)) :=
  inSlotsAs_lists h ok_k count (unitOf_ok .K) false (by show _ ≤ 4 * _; omega) k hk h1
theorem sourceInAll_effect {count} (h : May c (.sourceInAll count)) : let r := sourceInAll count c
    r.1.val.length = c.plan.terms.slots.val ∧ (∀ s (hs : s < r.1.val.length), Made c r.2 r.1.val[s] (slotNode c count s) ∧
      Reads r.2.plan r.1.val[s].val .Source .All) ∧ (r.2.refused = false ↔ c.refused = false ∧ 0 < count.val) := by
  obtain ⟨n, hs, hc⟩ := h.sound
  simp only [Call.cost] at hc
  have m := Nat.mul_le_mul_right (4 * count.val + 1) hs.slots_le
  have := hs.slots_le
  have := hs.slot
  have := hs.lengths.1
  have := hs.regions_le
  obtain ⟨a1, a2, a3, a4⟩ := inSlots_lists hs count _ le_rfl (by omega)
  obtain ⟨N, R, b, f⟩ := inSlots_frame c count c.plan.terms.slots.val
  have st : (inSlots c count c.plan.terms.slots.val).2.plan.steps = c.plan.steps := by rw [f]
  have v : (vec (inSlots c count c.plan.terms.slots.val).1).val = _ := (vec_val (by simp [a1]; omega)).trans a1
  rw [sourceInAll_eq]
  refine ⟨by simp [v], fun s l => ?_, a4.trans (by simp; omega)⟩
  have l' : s < c.plan.terms.slots.val := by simpa [v] using l
  have w : ((vec (inSlots c count c.plan.terms.slots.val).1).val[s]).val = c.plan.nodes.val.length + s := by
    simp only [v, List.getElem_map, List.getElem_range]; exact word_val (by omega)
  have d : node (inSlots c count c.plan.terms.slots.val).2.plan (c.plan.nodes.val.length + s) = slotNode c count s := by
    simp [node, a2, l']
  have g : region (inSlots c count c.plan.terms.slots.val).2.plan (c.plan.regions.val.length + s) = slotRegion c count s := by
    simp [region, a3, l']
  refine ⟨made_at hs (by rw [w]; omega) (by rw [w, a2]; simp; omega) (by rw [w, d]) fun t ht => .inl (st ▸ ht), ?_⟩
  rw [w]
  refine ⟨_, _, by rw [d]; rfl, ?_, ?_, ?_⟩ <;> rw [word_val (by omega)]
  · rw [a3]; simp; omega
  · rw [g]; rfl
  · rw [g]; rfl

/-! ## The sources with second forms, low and keepUnder -/
/-- A drawn wire and its second form: the two lists after both. -/
theorem twofold_lists (h : Sound c n) {ring ring' : Ring} (hr : RingOk ring) (count : Usize) {unit : program.Unit} (hu : UnitOk unit)
    (s s' : Bool) (h1 : n + room ring count.val + count.val + 1 < 2 ^ 32 - 2 ^ 20) :
    let a := drawnAs .Source .All ring count unit c.slot s c; let b := second a.1 ring' s' a.2
    let r := word (spotAs c .Source .All unit c.slot); let i := (beforeAs c .Source .All unit c.slot).len
    a.1.val = c.plan.nodes.val.length ∧ b.1.val = c.plan.nodes.val.length + 1 ∧
      b.2.plan.nodes.val = c.plan.nodes.val ++ [⟨ring, count, 0#usize, 0#u32, false, slotOf c ring, s, .Drawn r i⟩,
        ⟨ring', count, 0#usize, 0#u32, false, slotOf c ring', s', .Second r i⟩] ∧
      b.2.plan.regions = vec (grownAs c .Source .All unit c.slot (room ring count.val)) ∧ b.2.plan.steps = c.plan.steps ∧
      (b.2.refused = false ↔ c.refused = false ∧ 0 < count.val) := by
  have sa := h.drawnAs h1 .Source .All (count := count) c.slot s hr hu (by omega) (by omega)
  have e : wire (drawnAs .Source .All ring count unit c.slot s c).2 (drawnAs .Source .All ring count unit c.slot s c).1 =
      drawnNodeAs c .Source .All ring count unit c.slot s := by
    simp only [wire, node, drawnAs_fst, h.word_nodes, drawnAs_nodes, h.snoc_nodes, getElem!_snoc]
  intro a b
  have eb : b = _ := second_eq _ (congrArg Node.op e) ring' s'
  rw [eb, e]
  refine ⟨h.word_nodes, by rw [addNode_fst, sa.word_nodes, drawnAs_nodes, h.snoc_nodes]; simp, ?_, rfl, rfl, ?_⟩
  · rw [addNode_nodes, drawnAs_nodes, h.snoc_two]; rfl
  · simp [drawnNodeAs, Admits, a]
theorem twofold_effect (h : Sound c n) {ring ring' : Ring} (hr : RingOk ring) (count : Usize) {unit : program.Unit} (hu : UnitOk unit)
    (s s' : Bool) (h1 : n + room ring count.val + count.val + 1 < 2 ^ 32 - 2 ^ 20) :
    let a := drawnAs .Source .All ring count unit c.slot s c; let b := second a.1 ring' s' a.2
    ∃ G i, Made c b.2 a.1 ⟨ring, count, 0#usize, 0#u32, false, slotOf c ring, s, .Drawn G i⟩ ∧
      Made c b.2 b.1 ⟨ring', count, 0#usize, 0#u32, false, slotOf c ring', s', .Second G i⟩ ∧ Reads b.2.plan a.1.val .Source .All ∧
      (region b.2.plan G.val).unit = unit ∧ (region b.2.plan G.val).slot = c.slot ∧ (b.2.refused = false ↔ c.refused = false ∧ 0 < count.val) := by
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := twofold_lists h (ring' := ring') hr count hu s s' h1
  intro a b
  have m : Made c b.2 a.1 (drawnNodeAs c .Source .All ring count unit c.slot s) :=
    made_at h x1.ge (by rw [x1, x3]; simp) (by rw [x1, node, x3]; simp; rfl) fun t ht => .inl (x5 ▸ ht)
  refine ⟨word (spotAs c .Source .All unit c.slot), (beforeAs c .Source .All unit c.slot).len, m, made_at h (by rw [x2]; omega) (by rw [x2, x3]; simp) (by rw [x2, node, x3]; simp) fun t ht => .inl (x5 ▸ ht),
    reads_drawnAs h (ring := ring) (count := count) (sealed := s) m.node x4, ?_, ?_, x6⟩
  all_goals rw [h.spot_val, region, x4, h.grownAs_val, grownAs_spot]
  exacts [(beforeAs_fields c ..).2.2.1, (beforeAs_fields c ..).2.2.2.1]
theorem sourceUp_effect {count} (h : May c (.sourceUp count)) : let r := sourceUp count c
    ∃ G i, Made c r.2 r.1.1 ⟨zRing 17, count, 0#usize, 0#u32, false, c.slot, false, .Drawn G i⟩ ∧
      Made c r.2 r.1.2 ⟨.P, count, 0#usize, 0#u32, false, 0#usize, true, .Second G i⟩ ∧ Reads r.2.plan r.1.1.val .Source .All ∧
      (region r.2.plan G.val).unit = .Up ∧ (region r.2.plan G.val).slot = c.slot ∧ (r.2.refused = false ↔ c.refused = false ∧ 0 < count.val) := by
  obtain ⟨n, hs, hc⟩ := h.sound
  simp only [Call.cost] at hc
  simpa only [sourceUp, zRing_eq, slotOf_z, slotOf_p] using twofold_effect hs (ring' := .P) ok_17 count unit_up false true (by show n + count.val + _ + 1 < _; omega)
theorem sourceDown_effect {count} (h : May c (.sourceDown count)) : let r := sourceDown count c
    ∃ G i, Made c r.2 r.1.1 ⟨.P, count, 0#usize, 0#u32, false, 0#usize, true, .Drawn G i⟩ ∧
      Made c r.2 r.1.2 ⟨zRing 41, count, 0#usize, 0#u32, false, c.slot, false, .Second G i⟩ ∧ Reads r.2.plan r.1.1.val .Source .All ∧
      (region r.2.plan G.val).unit = .Down ∧ (region r.2.plan G.val).slot = c.slot ∧ (r.2.refused = false ↔ c.refused = false ∧ 0 < count.val) := by
  obtain ⟨n, hs, hc⟩ := h.sound
  simp only [Call.cost] at hc
  simpa only [sourceDown, zRing_eq, slotOf_z, slotOf_p] using
    twofold_effect hs (ring' := zRing 41) ok_p count unit_down true false (by show n + count.val + _ + 1 < _; omega)
/-- The lists after a small source. -/
theorem small_lists (h : Sound c n) (count : Usize) (h1 : n + 18 * (count.val + 2) < 2 ^ 32 - 2 ^ 20) :
    let r := sourceSmall count c; let k := c.plan.terms.slots.val; let G := word c.plan.regions.val.length
    r.1.1.val = c.plan.nodes.val.length + k ∧ r.1.2.1.val = c.plan.nodes.val.length + k + 1 ∧
      r.1.2.2.val = (List.range k).map (fun s => word (c.plan.nodes.val.length + s)) ∧
      r.2.plan.nodes.val = c.plan.nodes.val ++ (List.range k).map (slotNodeAs c (zRing 17) count true) ++
        [⟨.P, count, 0#usize, 0#u32, false, 0#usize, false, .Second G 0#usize⟩,
          ⟨.Residue, count, 0#usize, 0#u32, false, 0#usize, false, .Second G 0#usize⟩] ∧
      r.2.plan.regions.val = c.plan.regions.val ++ (List.range k).map (slotRegionAs c (zRing 17) count .Small) ∧
      r.2.plan.steps = c.plan.steps ∧ (r.2.refused = false ↔ c.refused = false ∧ 0 < count.val) := by
  have m := Nat.mul_le_mul_right (count.val + 1) h.slots_le
  have p := h.slot
  have := h.slots_le
  obtain ⟨a1, a2, a3, a4⟩ := inSlotsAs_lists h ok_17 count unit_small true le_rfl _ le_rfl (by show n + _ * (count.val + 1) < _; omega)
  obtain ⟨sa, e, l⟩ := h.small_first count (by omega)
  obtain ⟨N, R, b, f⟩ := inSlotsAs_frame c (zRing 17) count .Small true c.plan.terms.slots.val
  have st : (inSlotsAs c (zRing 17) count .Small true c.plan.terms.slots.val).2.plan.steps = c.plan.steps := by rw [f]
  clear f
  simp only [sourceSmall_eq, e]
  generalize inSlotsAs c (zRing 17) count .Small true c.plan.terms.slots.val = a at *
  have w : wire a.2 (word c.plan.nodes.val.length) = slotNodeAs c (zRing 17) count true 0 := by
    simp [wire, node, h.word_nodes, a2, show 0 < c.plan.terms.slots.val by omega]
  have e1 := second_eq a.2 (congrArg Node.op w) .P false
  have s1 := sa.second (m := n + 16 * (count.val + 1) + 1) (by omega) (w := word c.plan.nodes.val.length) (by rw [h.word_nodes]; exact l) ok_p
    false le_rfl
  rw [e1] at s1 ⊢
  have w' : wire (addNode ⟨.P, (wire a.2 (word c.plan.nodes.val.length)).count, 0#usize, 0#u32, false, slotOf a.2 .P, false,
      .Second (word (c.plan.regions.val.length + 0)) 0#usize⟩ a.2).2 (word c.plan.nodes.val.length) = slotNodeAs c (zRing 17) count true 0 := by
    rw [← w]; simp only [wire, node, addNode_nodes, sa.snoc_nodes, h.word_nodes]; exact getElem!_snoc_lt _ l
  rw [second_eq _ (congrArg Node.op w'), w', w]
  refine ⟨by rw [addNode_fst, sa.word_nodes, a2]; simp, ?_, (vec_val (by simp [a1]; omega)).trans a1, ?_, a3, st, ?_⟩
  · rw [w] at s1; rw [addNode_fst, s1.word_nodes, addNode_nodes, sa.snoc_nodes, a2]; simp; omega
  · rw [addNode_nodes, addNode_nodes, sa.snoc_two, a2]; simp [slotNodeAs]
  · simp only [addNode_refused, a4, slotNodeAs]
    exact ⟨fun x => ⟨x.1.1.1, x.2⟩, fun x => ⟨⟨⟨x.1, fun _ => x.2⟩, x.2⟩, x.2⟩⟩
theorem sourceSmall_effect {count} (h : May c (.sourceSmall count)) : let r := sourceSmall count c; let G := word c.plan.regions.val.length
    Made c r.2 r.1.1 ⟨.P, count, 0#usize, 0#u32, false, 0#usize, false, .Second G 0#usize⟩ ∧
      Made c r.2 r.1.2.1 ⟨.Residue, count, 0#usize, 0#u32, false, 0#usize, false, .Second G 0#usize⟩ ∧
      r.1.2.2.val.length = c.plan.terms.slots.val ∧ (∀ s (hs : s < r.1.2.2.val.length), Made c r.2 r.1.2.2.val[s]
        (slotNodeAs c (zRing 17) count true s) ∧ region r.2.plan (c.plan.regions.val.length + s) = slotRegionAs c (zRing 17) count .Small s) ∧
      G.val = c.plan.regions.val.length ∧ (r.2.refused = false ↔ c.refused = false ∧ 0 < count.val) := by
  obtain ⟨n, hs, hc⟩ := h.sound
  simp only [Call.cost] at hc
  have := hs.slots_le
  have := hs.lengths.1
  obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := small_lists hs count (by omega)
  generalize sourceSmall count c = r at *
  refine ⟨made_at hs (by omega) (by rw [x1, x4]; simp) (by rw [x1, node, x4]; simp) fun t ht => .inl (x6 ▸ ht),
    made_at hs (by omega) (by rw [x2, x4]; simp; omega) (by rw [x2, node, x4]; simp [Nat.add_assoc]) fun t ht => .inl (x6 ▸ ht), by simp [x3],
    fun s l => ?_, hs.word_regions, x7⟩
  have l' : s < c.plan.terms.slots.val := by simpa [x3] using l
  have w : (r.1.2.2.val[s]).val = c.plan.nodes.val.length + s := by
    simp only [x3, List.getElem_map, List.getElem_range]; exact word_val (by omega)
  exact ⟨made_at hs (by omega) (by rw [w, x4]; simp; omega) (by rw [w, node, x4, getElem!_prefix (List.prefix_append ..) (by simp; omega)]; simp [l']) fun t ht => .inl (x6 ▸ ht),
    by simp [region, x5, l']⟩
theorem low_effect {a} (h : May c (.low a)) : let r := low a c
    Made c r.2 r.1 (lowNode c a) ∧ (r.2.refused = false ↔ c.refused = false ∧
      (Binary (wire c a).ring ∧ (wire c a).sealed = false ∧ Here c a) ∧ 0 < (wire c a).count.val) := by
  obtain ⟨n, hs, -⟩ := h.sound
  exact ⟨by simpa [low, newNode_eq, lowNode] using made_last hs (c' := (low a c).2) rfl fun _ a => .inl a,
    by simp only [low, newNode_eq, addNode_refused, need_refused, and_assoc]⟩
theorem under_round {f U after w} (h : May c (.keepUnder f U after w)) :
    (sends c .Kept f U after).round.val = max (readyOf c f) after.val + 1 := by
  obtain ⟨n, b, o, k⟩ := h
  simp only [Call.cost] at k
  exact b.sound.sends_round o.1 _ _ (by omega)
theorem keepUnder_effect {f U after w} (h : May c (.keepUnder f U after w)) : let a := keepUnder f U after w c; let s := sends c .Kept f U after
    Made c a.2 a.1.1 ⟨s.ring, s.count, s.round, 0#u32, false, slotOf c s.ring, false, .Shown⟩ ∧
      Told c a.2 a.1.2 ⟨s.ring, s.count, s.round, false⟩ ∧ node a.2.plan c.plan.nodes.val.length = lowNode c w ∧
      Placed c a.2 c.plan.steps.val.length
        { s with mask := some (word c.plan.nodes.val.length), «public» := some a.1.2, out := some a.1.1, read := true } ∧
      (a.2.refused = false ↔ c.refused = false ∧ UnderOk c f U after w ∧ (Binary (wire c w).ring ∧ (wire c w).sealed = false ∧ Here c w) ∧
        0 < s.count.val ∧ U.val ≠ 0 ∧ Within U c.plan.parties.preparers) := by
  have r := under_round h
  obtain ⟨n, hs, -⟩ := h.sound
  have := hs.nodes_lt
  obtain ⟨x1, x2, x3, x4, -, x6⟩ := keepUnder_facts hs f U after w
  have v : (word (c.plan.nodes.val.length + 1)).val = _ := word_val (by omega)
  generalize keepUnder f U after w c = a at *
  dsimp only
  rw [x1]
  refine ⟨made_at hs (by rw [v]; omega) (by rw [v, x2]; simp) (by rw [v, node, x2]; simp) fun t ht => ?_,
    ⟨hs.word_publics.ge, by rw [hs.word_publics, x4]; simp, by rw [hs.word_publics, shown, x4, getElem!_snoc]⟩, by rw [node, x2]; simp,
    ⟨rfl, x3⟩, x6.trans ⟨fun y => ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.2.2⟩, fun y => ⟨y.1, y.2.1, y.2.2.1, ?_, by omega, y.2.2.2⟩⟩⟩
  · rw [x3] at ht
    refine (List.mem_append.1 ht).imp id fun o => .inr ?_
    rw [List.mem_singleton.1 o, v]; simp [underStep, hs.word_nodes]
  · rw [y.2.1.2.2.1]; exact y.2.2.2.1

end Refine.SeedEngine.Batch.Build

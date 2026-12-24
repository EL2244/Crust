import Refine.SeedEngine.Proof.Program.Good
import Refine.SeedEngine.Statement.Draw
/-! # The rules on regions that whole calls keep, and the places of regions -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

def Counted (u : program.Unit) : Prop := ∃ n, Numbered n u
/-- Units and families, copies, and small sources. The original of a copy never grows. -/
structure Zoned (P : Plan) : Prop where
  units : ∀ r < P.regions.val.length, let G := region P r
    G.unit = .Word ∨ G.unit = .String ∨ (Counted G.unit ∨ G.unit = .Up ∨ G.unit = .Small ∨ G.unit = .Prime ∨ G.unit = .Down) ∧
      (G.unit ≠ .Prime → G.family = .All) ∧ (G.copy ≠ none → Counted G.unit ∨ G.unit = .Small) ∨
      G.unit = .Large ∧ G.family = .All ∧ G.copy = none
  copies : ∀ r < P.regions.val.length, ∀ i ∈ (region P r).copy, let G := region P r; let H := region P i.val
    i.val < r ∧ H.copy = none ∧ { H with slot := G.slot, copy := G.copy, apart := G.apart } = G ∧ (H.apart = true ∨ H.stream = .Blind)
  small : ∀ r < P.regions.val.length, let G := region P r; G.unit = .Small → G.copy = none → G.apart = true ∧ G.slot.val = 0 ∧
    (seconds P r).map (fun w => (node P w).ring) = [.P, .Residue] ∧
    ∀ w r' a, (node P w).op = .Second r' a → r'.val = r → w < P.nodes.val.length → a.val + pieces (node P w) = G.len.val

variable {P Q : Plan} {c : Program} {n : ℕ}
theorem seconds_eq (W : Wider P Q) {r : ℕ} (hn : ∀ w, P.nodes.val.length ≤ w → w < Q.nodes.val.length → ∀ r' a,
    (node Q w).op = .Second r' a → r'.val ≠ r) : seconds Q r = seconds P r := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le W.nodes
  unfold seconds
  rw [hk, List.range_add, List.filter_append, (List.filter_eq_nil_iff (l := List.map _ _)).2, List.append_nil]
  · exact List.filter_congr fun w hw => by rw [(W.fields (List.mem_range.1 hw)).2.2.2.2.2.1]
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    simp only [decide_eq_true_eq, not_exists, not_and]
    exact fun r' a e => hn _ (by omega) (by have := List.mem_range.1 hi; omega) r' a e
/-- Zoned holds on a wider plan if only free regions have grown, and the new wires and regions keep the rules. -/
theorem Zoned.grow (z : Zoned P) (W : Wider P Q) (h1 : ∀ r < P.regions.val.length, region Q r = region P r ∨
      (region P r).apart = false ∧ (region P r).stream ≠ .Blind ∧ (region P r).copy = none)
    (h2 : ∀ w, P.nodes.val.length ≤ w → w < Q.nodes.val.length → ∀ r a, (node Q w).op = .Second r a → r.val < P.regions.val.length →
      (region P r.val).unit ≠ .Small)
    (h3 : ∀ r, P.regions.val.length ≤ r → r < Q.regions.val.length → let G := region Q r
      (G.unit = .Word ∨ G.unit = .String ∨ (Counted G.unit ∨ G.unit = .Up ∨ G.unit = .Small ∨ G.unit = .Prime ∨ G.unit = .Down) ∧
        (G.unit ≠ .Prime → G.family = .All) ∧ (G.copy ≠ none → Counted G.unit ∨ G.unit = .Small) ∨
        G.unit = .Large ∧ G.family = .All ∧ G.copy = none) ∧
      (∀ i ∈ G.copy, let H := region Q i.val
        i.val < r ∧ H.copy = none ∧ { H with slot := G.slot, copy := G.copy, apart := G.apart } = G ∧ (H.apart = true ∨ H.stream = .Blind)) ∧
      (G.unit = .Small → G.copy = none → G.apart = true ∧ G.slot.val = 0 ∧ (seconds Q r).map (fun w => (node Q w).ring) = [.P, .Residue] ∧
        ∀ w r' a, (node Q w).op = .Second r' a → r'.val = r → w < Q.nodes.val.length → a.val + pieces (node Q w) = G.len.val)) : Zoned Q := by
  refine ⟨fun r hr => ?_, fun r hr i hi => ?_, fun r hr => ?_⟩ <;> by_cases o : r < P.regions.val.length
  · rw [(W.region r o).1]; exact z.units r o
  · exact (h3 r (by omega) hr).1
  · have hi' : i ∈ (region P r).copy := by rw [(W.region r o).1] at hi; exact hi
    have y := z.copies r o i hi'
    have e1 := (h1 r o).resolve_right fun q => by rw [q.2.2] at hi'; cases hi'
    have e2 := (h1 i.val (y.1.trans o)).resolve_right fun q => y.2.2.2.elim (by simp [q.1]) q.2.1
    rw [e1, e2]; exact y
  · exact (h3 r (by omega) hr).2.1 i hi
  · intro G u k
    have u' : (region P r).unit = .Small := (W.parts o).2.2.1.symm.trans u
    have y := z.small r o u' (by have := k; simp only [G] at this; rw [(W.region r o).1] at this; exact this)
    have e1 := (h1 r o).resolve_right fun q => by simp [q.1] at y
    have no : ∀ w, P.nodes.val.length ≤ w → w < Q.nodes.val.length → ∀ r' a, (node Q w).op = .Second r' a → r'.val ≠ r :=
      fun w a b r' i e q => h2 w a b r' i e (q ▸ o) (q ▸ u')
    simp only [G, e1, seconds_eq W no]
    refine ⟨y.1, y.2.1, (List.map_congr_left fun w hw => (W.fields (List.mem_range.1 (List.mem_of_mem_filter hw))).1).trans y.2.2.1,
      fun w r' a e q hw => ?_⟩
    have lt : w < P.nodes.val.length := by by_contra x; exact no w (by omega) hw r' a e q
    rw [W.pieces lt]
    exact y.2.2.2 w r' a ((W.fields lt).2.2.2.2.2.1.symm.trans e) q lt
  · exact (h3 r (by omega) hr).2.2
/-- The case with the same regions and no new second form. -/
theorem Zoned.same (z : Zoned P) (W : Wider P Q) (e : Q.regions = P.regions)
    (h2 : ∀ w, P.nodes.val.length ≤ w → w < Q.nodes.val.length → ∀ r a, (node Q w).op = .Second r a → (region P r.val).unit ≠ .Small) : Zoned Q :=
  z.grow W (fun r _ => .inl (by unfold region; rw [e])) (fun w a b r i o _ => h2 w a b r i o) fun r a b => absurd b (by rw [e]; omega)
theorem Zoned.addNode (h : Sound c n) (z : Zoned c.plan) (x : Node) (hx : ∀ r a, x.op = .Second r a → (region c.plan r.val).unit ≠ .Small := by nofun) :
    Zoned (addNode x c).2.plan :=
  z.same (wider_addNode h x) rfl fun w a b r i o => by
    have e := node_addNode h x
    obtain rfl : w = c.plan.nodes.val.length := by omega
    exact hx r i (e.2.1 ▸ o)
/-- A plan with the same wires and regions. -/
theorem Zoned.of_eq (z : Zoned P) (e1 : Q.nodes = P.nodes) (e2 : Q.regions = P.regions) : Zoned Q := by
  obtain ⟨a, b, d⟩ := z
  refine ⟨?_, ?_, ?_⟩ <;> simp only [region, node, seconds, e1, e2]
  exacts [a, b, d]
theorem unitOf_kind (ring : Ring) : unitOf ring = .Word ∨ unitOf ring = .String ∨ Counted (unitOf ring) ∧ (Binary ring ∨ ∃ k, ring = .L k) ∨
    unitOf ring = .Prime ∨ unitOf ring = .Large := by
  cases ring <;> first | (simp [unitOf]; done) | exact .inr (.inr (.inl ⟨⟨_, _, rfl, bytes_val _⟩, by simp [Binary]⟩))
/-- A draw from the stream of blinds opens a region. -/
theorem Zoned.drawnAs (h : Sound c n) (z : Zoned c.plan) (u : Use) (family : Family) (ring : Ring) (count : Usize) {unit : program.Unit}
    (slot : Usize) (sealed : Bool) (h1 : n + room ring count.val < 2 ^ 32 - 2 ^ 20)
    (hu : unit = .Word ∨ unit = .String ∨ unit = .Prime ∨ (Counted unit ∨ unit = .Up ∨ unit = .Down) ∧ family = .All ∨
      unit = .Large ∧ family = .All)
    (hb : u = .Blind → ∀ G ∈ c.plan.regions.val, G.stream = .Blind → G.unit ≠ unit) :
    Zoned (drawnAs u family ring count unit slot sealed c).2.plan := by
  obtain ⟨W, x1, x2, -, -, -, -, ⟨r, i, y, -⟩, -⟩ := drawnAs_facts h u family ring count unit slot sealed h1
  obtain ⟨b1, b2, b3, -, -, -, b7, b8⟩ := beforeAs_fields c u family unit slot
  have e : ∀ r, region (Build.drawnAs u family ring count unit slot sealed c).2.plan r = (grownAs c u family unit slot (room ring count.val))[r]! :=
    fun r => by rw [region, drawnAs_regions, h.grownAs_val]
  refine z.grow W (fun r hr => ?_) (fun w a b r' j o => ?_) fun r a b => ?_
  · by_cases o : r = spotAs c u family unit slot
    · rw [beforeAs_old c _ _ _ _ (o ▸ hr), ← o] at b1 b3 b7 b8
      exact .inr ⟨b8, fun q => hb (b1.symm.trans q) _ (get_mem hr) q b3, b7⟩
    · exact .inl (by rw [e, grownAs_other c _ _ _ _ _ hr o])
  · obtain rfl : w = c.plan.nodes.val.length := by omega
    rw [← x1, y] at o; cases o
  · obtain rfl : r = spotAs c u family unit slot := by
      rw [drawnAs_regions, h.grownAs_val, grownAs_length] at b; have := spotAs_le c u family unit slot; omega
    simp only [e, grownAs_spot, b2, b3, b7]
    refine ⟨?_, nofun, fun q => ?_⟩
    · rcases hu with q | q | q | ⟨q, q'⟩ | q
      exacts [.inl q, .inr (.inl q), .inr (.inr (.inl ⟨by simp [q], fun a => absurd q a, fun a => absurd rfl a⟩)),
        .inr (.inr (.inl ⟨by tauto, fun _ => q', fun a => absurd rfl a⟩)), .inr (.inr (.inr ⟨q.1, q.2, trivial⟩))]
    · rcases hu with q' | q' | q' | ⟨⟨_, _, q', -⟩ | q' | q', -⟩ | ⟨q', -⟩ <;> rw [q] at q' <;> cases q'
theorem Zoned.drawn (h : Sound c n) (z : Zoned c.plan) (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool)
    (h1 : n + room ring count.val < 2 ^ 32 - 2 ^ 20) (hf : family = .All ∨ (¬ Binary ring ∧ unitOf ring ≠ .Large) ∧ ¬ Inner ring)
    (hb : u = .Blind → ∀ G ∈ c.plan.regions.val, G.stream = .Blind → G.unit ≠ unitOf ring) : Zoned (drawn u family ring count sealed c).2.plan :=
  z.drawnAs h u family ring count _ sealed h1 (by
    rcases unitOf_kind ring with q | q | ⟨q, k⟩ | q | q
    exacts [.inl q, .inr (.inl q), .inr (.inr (.inr (.inl ⟨.inl q, hf.resolve_right fun a => k.elim a.1.1 fun b => a.2 (.inl b)⟩))),
      .inr (.inr (.inl q)), .inr (.inr (.inr (.inr ⟨q, hf.resolve_right fun a => a.1.2 q⟩)))]) hb
/-- A region of its own, or a copy of region i that has the same pieces. -/
theorem Zoned.apart (h : Sound c n) (z : Zoned c.plan) (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize)
    (h1 : n + room ring count.val < 2 ^ 32 - 2 ^ 20) (hc : ∀ i ∈ copy, (unitOf ring ≠ .Prime ∧ unitOf ring ≠ .Large) ∧ i.val < c.plan.regions.val.length ∧
      ∃ s a, (a = true ∨ u = .Blind) ∧ region c.plan i.val = { apartRegion u ring count s none with apart := a }) :
    Zoned (apart u ring count slot copy c).2.plan := by
  obtain ⟨W, x1, x2, x3, -, x5, x6, -⟩ := apart_facts h u ring count slot copy h1
  have e : ∀ r < c.plan.regions.val.length, region (Build.apart u ring count slot copy c).2.plan r = region c.plan r :=
    fun r hr => by rw [region, apart_regions, h.snoc_regions, getElem!_snoc_lt _ hr, region]
  refine z.grow W (fun r hr => .inl (e r hr)) (fun w a b r' j o => ?_) fun r a b => ?_
  · obtain rfl : w = c.plan.nodes.val.length := by omega
    rw [← x1, x5] at o; cases o
  · obtain rfl : r = c.plan.regions.val.length := by omega
    simp only [x6]
    refine ⟨?_, fun i hi => ?_, fun q => absurd q (unitOf_ne_small _)⟩
    · rcases unitOf_kind ring with q | q | ⟨q, -⟩ | q | q
      exacts [.inl q, .inr (.inl q), .inr (.inr (.inl ⟨.inl q, fun _ => trivial, fun _ => .inl q⟩)), .inr (.inr (.inl ⟨by simp [q],
        fun _ => trivial, fun a => by obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 a; exact absurd q (hc i rfl).1.1⟩)),
        .inr (.inr (.inr ⟨q, trivial, Option.eq_none_iff_forall_ne_some.2 fun i e => (hc i e).1.2 q⟩))]
    · obtain ⟨-, a, s, b, d, q⟩ := hc i hi
      rw [e _ a, q]
      exact ⟨a, rfl, rfl, d⟩
theorem Zoned.masked (h : Sound c n) (z : Zoned c.plan) (s : Step) (family : Family) (known : U32) (hr : RingOk s.ring)
    (h1 : n + room s.ring s.count.val + s.count.val + 4 < 2 ^ 32 - 2 ^ 20) (h2 : s.round.val + 4 < 2 ^ 32 - 2 ^ 20)
    (hf : family = .All ∨ (¬ Binary s.ring ∧ unitOf s.ring ≠ .Large) ∧ ¬ Inner s.ring) : Zoned (masked s family known c).2.plan := by
  obtain ⟨m, u, V, -, -, -, x3, x4, -, -, -, -, -, -, x11, -⟩ := masked_facts h s family known hr h1 h2
  obtain ⟨-, -, y2, -⟩ := drawn_facts h .Mask family s.ring s.count false (by omega)
  refine (z.drawn h .Mask family s.ring s.count false (by omega) hf nofun).same V x4 fun w a b r i o => ?_
  obtain rfl : w = c.plan.nodes.val.length + 1 := by omega
  rw [x11] at o; cases o

/-! ## Whole calls -/
theorem inSlots_zoned (h : Sound c n) (z : Zoned c.plan) (count : Usize) (k : ℕ) (hk : k ≤ c.plan.terms.slots.val)
    (h1 : n + k * (4 * count.val + 1) < 2 ^ 32 - 2 ^ 20) : Zoned (inSlots c count k).2.plan := by
  induction k with
  | zero => exact z
  | succ k ih =>
    have e : (k + 1) * (4 * count.val + 1) = k * (4 * count.val + 1) + (4 * count.val + 1) := by ring
    obtain ⟨-, -, a3, -⟩ := inSlots_lists h count k (by omega) (by omega)
    rw [inSlots_succ]
    refine (ih (by omega) (by omega)).apart (h.inSlots count k (by omega) (by omega)).1 _ _ _ _ _ (by show _ + 4 * count.val < _; omega)
      fun i hi => ?_
    split at hi
    · obtain rfl := Option.some.inj hi
      rw [h.word_regions, region, a3]
      exact ⟨by simp [unitOf], by simp; omega, word 0, true, .inl rfl, by simp [*, slotRegionAs]; rfl⟩
    · cases hi
theorem twofold_zoned (h : Sound c n) (z : Zoned c.plan) {ring : Ring} (ring' : Ring) (hr : RingOk ring) (count : Usize) {unit : program.Unit}
    (hu : unit = .Up ∨ unit = .Down) (s s' : Bool) (h1 : n + room ring count.val + count.val + 1 < 2 ^ 32 - 2 ^ 20) :
    let a := drawnAs .Source .All ring count unit c.slot s c; Zoned (second a.1 ring' s' a.2).2.plan := by
  intro a
  obtain ⟨-, -, -, -, -, -, -, ⟨r, i, y1, -, y3, -⟩, -⟩ := drawnAs_facts h .Source .All ring count unit c.slot s (by omega)
  have sa := h.drawnAs h1 .Source .All (count := count) c.slot s hr (hu.elim (· ▸ unit_up) (· ▸ unit_down)) (by omega) (by omega)
  rw [second_eq _ (congrArg Node.op y1)]
  refine (z.drawnAs h .Source .All ring count c.slot s (by omega) (.inr (.inr (.inr (.inl ⟨.inr hu, rfl⟩)))) nofun).addNode sa _ fun r' j o => ?_
  obtain ⟨rfl, -⟩ := Op.Second.inj o
  rw [y3]; rcases hu with rfl | rfl <;> nofun
theorem small_zoned (h : Sound c n) (z : Zoned c.plan) (count : Usize) (h1 : n + 18 * (count.val + 2) < 2 ^ 31) :
    Zoned (sourceSmall count c).2.plan := by
  obtain ⟨-, -, -, x4, x5, x6, -⟩ := small_lists h count (by omega)
  obtain ⟨N, R, b, f⟩ := twofold_frame c count (.inr (.inr rfl))
  have p := h.slot
  have t : (sourceSmall count c).2.plan.terms = c.plan.terms ∧ (sourceSmall count c).2.plan.parties = c.plan.parties ∧
    (sourceSmall count c).2.plan.publics = c.plan.publics := by rw [f]; exact ⟨rfl, rfl, rfl⟩
  clear f
  generalize (sourceSmall count c).2.plan = Q at *
  set k := c.plan.terms.slots.val
  have old : ∀ w < c.plan.nodes.val.length, node Q w = node c.plan w := fun w hw => by
    rw [node, x4, List.append_assoc, getElem!_prefix (List.prefix_append ..) hw, node]
  have reg : ∀ r < c.plan.regions.val.length, region Q r = region c.plan r := fun r hr => by
    rw [region, x5, getElem!_prefix (List.prefix_append ..) hr, region]
  have new : ∀ s < k, region Q (c.plan.regions.val.length + s) = slotRegionAs c (zRing 17) count .Small s := fun s hs => by simp [region, x5, hs]
  have mid : ∀ s < k, node Q (c.plan.nodes.val.length + s) = slotNodeAs c (zRing 17) count true s := fun s hs => by
    rw [node, x4, getElem!_prefix (List.prefix_append ..) (by simp; omega)]; simp [hs]
  have n1 : node Q (c.plan.nodes.val.length + k) =
    ⟨.P, count, 0#usize, 0#u32, false, 0#usize, false, .Second (word c.plan.regions.val.length) 0#usize⟩ := by rw [node, x4]; simp
  have n2 : node Q (c.plan.nodes.val.length + k + 1) =
    ⟨.Residue, count, 0#usize, 0#u32, false, 0#usize, false, .Second (word c.plan.regions.val.length) 0#usize⟩ := by
    rw [node, x4]; simp [Nat.add_assoc]
  have ln : Q.nodes.val.length = c.plan.nodes.val.length + k + 2 := by rw [x4]; simp; omega
  have sec : ∀ w < Q.nodes.val.length, ∀ r a, (node Q w).op = .Second r a → c.plan.nodes.val.length ≤ w ∨ c.plan.regions.val.length ≤ r.val →
      (w = c.plan.nodes.val.length + k ∨ w = c.plan.nodes.val.length + k + 1) := fun w hw r a o q => by
    by_cases l : w < c.plan.nodes.val.length
    · have := (h.wire l).2.2.2.2
      rw [← old w l, o] at this
      have : r.val < c.plan.regions.val.length := this
      omega
    · by_contra x
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 l)
      rw [mid s (by omega)] at o; cases o
  have W : Wider c.plan Q := ⟨t.1, t.2.1, by omega, fun w hw => by rw [old w hw], by rw [x6], by rw [t.2.2], by rw [x5]; simp,
    fun r hr => by rw [reg r hr]; exact ⟨rfl, le_rfl⟩⟩
  refine z.grow W (fun r hr => .inl (reg r hr)) (fun w a b r i o q => ?_) fun r a b => ?_
  · rcases sec w b r i o (.inl a) with rfl | rfl
    · rw [n1] at o; rw [← (Op.Second.inj o).1, h.word_regions] at q; omega
    · rw [n2] at o; rw [← (Op.Second.inj o).1, h.word_regions] at q; omega
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le a
    have hs : s < k := by rw [x5] at b; simpa using b
    simp only [new s hs]
    refine ⟨.inr (.inr (.inl ⟨.inr (.inr (.inl rfl)), fun _ => rfl, fun _ => .inr rfl⟩)), fun i hi => ?_, fun _ q => ?_⟩
    · simp only [slotRegionAs, apartRegionAs] at hi ⊢
      split at hi
      · obtain rfl := Option.some.inj hi
        rw [h.word_regions, show region Q c.plan.regions.val.length = _ from new 0 (by omega)]
        exact ⟨by omega, rfl, rfl, .inl rfl⟩
      · cases hi
    · obtain rfl : s = 0 := by by_contra x; simp [slotRegionAs, apartRegionAs, Nat.pos_of_ne_zero x] at q
      refine ⟨rfl, word_val (by norm_num), ?_, fun w r' a o e hw => ?_⟩
      · have : seconds Q (c.plan.regions.val.length + 0) = [c.plan.nodes.val.length + k, c.plan.nodes.val.length + k + 1] := by
          unfold seconds
          rw [ln, List.range_succ, List.range_succ, List.filter_append, List.filter_append, (List.filter_eq_nil_iff (l := List.range _)).2]
          · simp [n1, n2, h.word_regions]
          · intro w hw
            have := List.mem_range.1 hw
            simp only [decide_eq_true_eq, not_exists, not_and]
            exact fun r a o e => by have := sec w (by omega) r a o (.inr (by omega)); omega
        rw [this]; simp [n1, n2]
      · have l : (slotRegionAs c (zRing 17) count .Small 0).len.val = count.val := congrArg (·.val) (word_of_val count)
        rw [l]
        rcases sec w hw r' a o (.inr (by omega)) with rfl | rfl
        · rw [n1] at o ⊢; rw [← (Op.Second.inj o).2]; simp [pieces]
        · rw [n2] at o ⊢; rw [← (Op.Second.inj o).2]; simp [pieces]
theorem call_zoned (h : Sound c n) (z : Zoned c.plan) (x : Call) (hx : x.Ok c) (h1 : n + x.cost c < 2 ^ 31) (ok : (x.next c).refused = false) :
    Zoned (x.next c).plan := by
  have hs := h.small
  cases x <;> simp only [Call.cost, Call.next, Call.Ok] at *
  case output w =>
    have e := extends_output h w
    exact z.same ⟨rfl, rfl, e.nodes.1, fun v hv => (e.nodes.2 v hv).1, List.prefix_rfl, List.prefix_rfl, le_rfl, fun _ _ => ⟨rfl, le_rfl⟩⟩ rfl
      fun v a b => absurd b (by
        rw [show (output w c).plan.nodes.val = _ from vec_val (by have := h.lengths.1; simp; omega)]; simpa using a)
  case source y ring count =>
    have k := (drawn_refused ..).1 ok
    exact Zoned.drawn (h.need _) z _ _ _ _ _ (by omega) (k.2.1.2.imp id fun a => ⟨a, (refused_need.1 k.1).2⟩) nofun
  case paired count =>
    have s1 := h.apart (m := n + count.val + 1) (count := count) (slot := 0#usize) (copy := none) (by omega) .Source ok_res le_rfl (by omega)
      (lt_of_le_of_lt (Nat.zero_le _) h.slot) nofun
    have z1 := z.apart h .Source .Residue count 0#usize none (by show n + count.val < _; omega) nofun
    unfold paired; dsimp only
    split
    · exact z1
    · refine z1.apart s1 _ _ _ _ _ (by show _ + count.val < _; omega) fun i hi => ?_
      obtain rfl := Option.some.inj hi
      rw [h.word_regions, region, apart_regions, h.snoc_regions, getElem!_snoc]
      exact ⟨by simp [unitOf], by simp, _, true, .inl rfl, rfl⟩
  case input j ring count t =>
    have k : PlainRing ring := (refused_need.1 ((masked_refused ..).1 ok).1).2.imp id .inl
    exact Zoned.masked (h.need _) z _ _ _ hx (by show n + room ring count.val + count.val + 4 < _; omega) (by show t.val + 4 < _; omega)
      (.inr ⟨not_wide k, not_inner k⟩)
  case keep f U t =>
    have := costs f.products.val.length (head c f).count.val
    have y := head_facts h hx
    exact (Zoned.masked (h.need _) z (sends c .Kept f U t) .All _ y.1 (by show n + room (head c f).ring (head c f).count.val + (head c f).count.val + 4 < _; omega)
      (by rw [round_val h hx _ _ (by omega)]; omega) (.inl rfl)).of_eq (addLine_nodes ..) (addLine_regions ..)
  case loose ring count v U t => exact (Zoned.drawn (h.need _) z .Mask .All ring count true (by omega) (.inl rfl) nofun).of_eq rfl rfl
  case sourceInAll count =>
    have := Nat.mul_le_mul_right (4 * count.val + 1) h.slots_le
    exact inSlots_zoned h z count _ le_rfl (by omega)
  case sourceUp k => exact twofold_zoned h z .P ok_17 k (.inl rfl) false true (by show n + k.val + _ + 1 < _; omega)
  case sourceDown k => exact twofold_zoned h z (zRing 41) ok_p k (.inr rfl) true false (by show n + k.val + _ + 1 < _; omega)
  case sourceSmall k => exact small_zoned h z k h1
  case keepUnder f U t w =>
    obtain ⟨-, x2, -⟩ := keepUnder_facts h f U t w
    obtain ⟨-, -, f3, f4, f5, -⟩ := keepUnder_frame c f U t w
    have e := extends_keepUnder h f U t w
    clear ok
    generalize (keepUnder f U t w c).2 = d at *
    refine z.same ⟨f4, f5, e.nodes.1, fun v hv => (e.nodes.2 v hv).1, e.lists.1, e.lists.2.1, by rw [f3],
      fun r _ => by unfold region; rw [f3]; exact ⟨rfl, le_rfl⟩⟩ f3 fun v a b r i o => ?_
    rw [x2] at b
    obtain rfl | rfl : v = c.plan.nodes.val.length ∨ v = c.plan.nodes.val.length + 1 := by simp at b; omega
    all_goals rw [node, x2] at o; simp [lowNode] at o
  case zeros count => exact z.addNode h _
  case «open» f U t => exact z.of_eq rfl rfl
  all_goals first | exact Zoned.addNode (h.need _) z _ | exact z.of_eq rfl rfl
theorem Built.zoned (h : Built c n) (ok : c.refused = false) : Zoned c.plan := by
  induction h with
  | new t p m _ _ _ => refine ⟨?_, ?_, ?_⟩ <;> simp [Build.new]
  | pack _ _ ih => exact ih ok
  | call x b hx h1 h2 ih => exact call_zoned b.sound (ih ((May.extends ⟨_, b, hx, h1.trans_lt h2⟩).refused ok)) x hx (h1.trans_lt h2) ok

end Refine.SeedEngine.Batch.Build

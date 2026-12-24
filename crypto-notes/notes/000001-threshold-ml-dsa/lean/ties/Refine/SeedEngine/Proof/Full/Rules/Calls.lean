import Refine.SeedEngine.Proof.Full.Rules.First
/-! # Each call of section 2 keeps all rules -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc most Within card wire addNode newNode addShown addStep addLine told bare knows one head Rowed word_val vec_val snoc_val
  set_val vec_nil need_refused le_most most_le reads_none)
variable {c d : Program} {n : ℕ}

theorem wires_of {P Q : Plan} (e : (tallies Q).map (·.wires) = (tallies P).map (·.wires)) {k} (hk : k ∈ tallies Q) :
    ∃ j ∈ tallies P, j.wires = k.wires := List.mem_map.1 (e ▸ List.mem_map_of_mem hk)
theorem has_same {w : ℕ} (e1 : d.plan.nodes.val.length = c.plan.nodes.val.length) (e2 : d.plan.steps = c.plan.steps)
    (e3 : d.plan.checks = c.plan.checks) (e4 : (tallies d.plan).map (·.wires) = (tallies c.plan).map (·.wires)) (x : Own c w) : Own d w := by
  refine ⟨?_, fun k hk => let ⟨j, hj, e⟩ := wires_of e4 hk; e ▸ x.2 j hj⟩
  have := x.1
  rw [has_iff] at *; rwa [e1, e2, e3]
variable [M : Mode]
theorem reach_le (h : Firm c n) (W : Wider c.plan d.plan) (e : ∀ l ∈ c.plan.lines.val, ∃ l' ∈ d.plan.lines.val, Alike l l') :
    reach c ≤ reach d := by
  refine max_le_max (max_le_max le_rfl (most_le fun x hx => le_most ?_)) (most_le fun x hx => le_most ?_)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨W.steps.subset (List.mem_filter.1 hs).1, (List.mem_filter.1 hs).2⟩)
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    have m := List.mem_filter.1 hl
    obtain ⟨_, m', _, _, rfl⟩ := e l m.1
    refine List.mem_map.2 ⟨_, List.mem_filter.2 ⟨m', m.2⟩, ?_⟩
    exact congrArg most (List.map_congr_left fun w hw => by rw [W.ready ((h.lines l m.1).2.2.2.1 w (by simp [lineWires, hw]))])
theorem Unclosed.same (g : Core c) (u : Unclosed c) (W : Wider c.plan d.plan) (e1 : d.plan.nodes.val.length = c.plan.nodes.val.length)
    (e2 : d.plan.regions = c.plan.regions) (e3 : d.plan.folds = c.plan.folds) (e4 : d.plan.link = c.plan.link)
    (e5 : ∀ k ∈ c.plan.checks.val, ∃ k' ∈ d.plan.checks.val, k'.wires = k.wires)
    (e6 : ∀ k ∈ tallies c.plan, ∃ k' ∈ tallies d.plan, k'.wires = k.wires) : Unclosed d := by
  refine ⟨by rw [e3, e4]; exact u.none, by rw [W.run, e2]; exact u.streams, fun w hw G a e => ?_, by rw [W.run, W.parties]; exact u.panel,
    fun w hw k e => ?_⟩
  swap
  · obtain ⟨j, hj, y⟩ := u.inner w (e1 ▸ hw) k ((W.fields (e1 ▸ hw)).1.symm.trans e)
    obtain ⟨j', hj', e⟩ := e6 j hj
    exact ⟨j', hj', e ▸ y⟩
  rw [e1] at hw
  rcases u.uses w hw G a ((W.op hw).symm.trans e) with y | ⟨s, hs, y⟩ | ⟨k, hk, y⟩ | ⟨k, hk, y⟩
  · exact .inl (W.from hw (g.nodes w hw) y)
  · exact .inr (.inl ⟨s, W.steps.subset hs, y⟩)
  · obtain ⟨k', hk', e⟩ := e5 k hk
    exact .inr (.inr (.inl ⟨k', hk', e ▸ y⟩))
  · obtain ⟨k', hk', e⟩ := e6 k hk
    exact .inr (.inr (.inr ⟨k', hk', e ▸ y⟩))

theorem Core.bitSlot (g : Core c) (p : Prop) : (Build.slotOf (Build.need c p) .Bit).val < c.plan.terms.slots.val := by
  rw [Build.slotOf_bit]; exact g.slot

variable (h : Firm c n) (g : Core c) (r : Rest c)
include h g r
/-- A change of ties, numbers, factors and switches. -/
theorem keeps_lists (e : d = { c with plan := { c.plan with ties := d.plan.ties, numbers := d.plan.numbers, factors := d.plan.factors
                                                            factors_ready := d.plan.factors_ready, seals := d.plan.seals }
                                      slot := d.slot, follows := d.follows, packs := d.packs, wide := d.wide, refused := d.refused })
    (h0 : d.slot.val < c.plan.terms.slots.val) (h1 : c.plan.ties.val <+: d.plan.ties.val) (h2 : c.plan.factors.val <+: d.plan.factors.val)
    (h3 : Holds' c d → ∀ t < d.plan.ties.val.length, t < c.plan.ties.val.length ∨
      sides d.plan t ≠ [] ∧ ∀ w ∈ sides d.plan t, Own d w ∧ (node d.plan w).ring = tieRing (modOf d.plan t))
    (h4 : Holds' c d → ∀ x ∈ d.plan.numbers.val, x ∈ c.plan.numbers.val ∨ NumbersFit d x) : Keeps' c d := by
  obtain ⟨W, k⟩ := g.same (d := d) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) h0 (by rw [e]; exact g.checks)
    (fun x => by rw [e]; exact ⟨(g.batch x).1, (g.batch x).2.1, (g.batch x).2.2.1⟩) (by rw [e]; rfl) (by rw [e]; exact id)
  have l : ∀ l ∈ c.plan.lines.val, ∃ l' ∈ d.plan.lines.val, Alike l l' := fun l hl => ⟨l, by rw [e]; exact hl, .refl l⟩
  have H : Holds' c d := ⟨W, fun _ => has_same (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]; rfl), reach_le h W l, h1, h2⟩
  refine ⟨k, r.grow h H l (fun l hl => .inl ⟨l, by rwa [e] at hl, .refl l⟩) (fun s hs => .inl (by rwa [e] at hs)) (h3 H) (h4 H)
    fun a ha => .inl ⟨a, by rwa [e] at ha, _, _, rfl⟩, fun u => u.same g W (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) (fun k hk => ⟨k, by rwa [e], rfl⟩)
      fun k hk => ⟨k, by rw [e]; exact hk, rfl⟩⟩
theorem keeps_tie (l : List Wire) (p : Prop) (hl : l.length < 2 ^ 32) (h1 : l ≠ [])
    (h2 : ∀ w ∈ l, Own c w.val ∧ (wire c w).ring = (wire c l[0]!).ring ∧ ((wire c w).ring = .Residue ∨ (wire c w).ring = .Short)) :
    Keeps' c (Build.need { c with plan.ties := snoc c.plan.ties (vec l) } p) := by
  have e : (snoc c.plan.ties (vec l)).val = c.plan.ties.val ++ [vec l] := snoc_val _ (by have := h.small; have := h.lengths; omega)
  refine keeps_lists h g r rfl g.slot (e ▸ List.prefix_append ..) List.prefix_rfl (fun H t ht => ?_) fun _ _ => .inl
  refine (Nat.lt_or_ge t c.plan.ties.val.length).imp id fun o => ?_
  obtain rfl : t = c.plan.ties.val.length := by have : t < (c.plan.ties.val ++ [vec l]).length := e ▸ ht
                                                simp at this; omega
  have s : sides (Build.need { c with plan.ties := snoc c.plan.ties (vec l) } p).plan c.plan.ties.val.length = nats l := by
    show nats ((snoc c.plan.ties (vec l)).val[c.plan.ties.val.length]!).val = _
    rw [e, Build.getElem!_snoc, vec_val hl]
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h1
  rw [modOf, s]
  refine ⟨by simp [nats], fun w hw => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
  refine ⟨H.has _ (h2 x hx).1, (h2 x hx).2.1.trans ?_⟩
  show (node c.plan a.val).ring = tieRing (if ∃ w ∈ (nats (a :: l)).head?, (node c.plan w).ring = .Short then 1 else 0)
  rcases (h2 a List.mem_cons_self).2.2 with y | y <;> simp [nats, tieRing, show (node c.plan a.val).ring = _ from y]
theorem keeps_numbers (j : Usize) (bits : List (Wire × U32)) (y : Factors) (hl : bits.length < 2 ^ 32) (h1 : ∀ b ∈ bits, Own c b.1.val)
    (h2 : (Build.Call.numbers j [] y).Ok c) (ok : (numbers j bits y c).refused = false) : Keeps' c (numbers j bits y c) := by
  have e (x) : (snoc c.plan.numbers x).val = c.plan.numbers.val ++ [x] := snoc_val _ (by have := h.small; have := h.numbers_le; omega)
  obtain ⟨-, z1, z2, z3, z4, z5⟩ := (need_refused ..).1 ok
  have m : (word (modulusOf c.plan y)).val = modulusOf c.plan y := word_val (by cases y <;> simp only [modulusOf] <;> (try split) <;> omega)
  refine keeps_lists h g r rfl g.slot List.prefix_rfl List.prefix_rfl (fun _ _ => .inl) fun H x hx => ?_
  refine (List.mem_append.1 (e _ ▸ hx)).imp id fun o => NumbersFit.mono h H ?_
  obtain rfl := List.mem_singleton.1 o
  unfold NumbersFit
  simp only [m, vec_val hl]
  refine ⟨z2, z3, fun b hb => ⟨h1 b hb, ⟨(h1 b hb).lt, (z5 b hb).1, congrArg (·.val) (z5 b hb).2.1⟩, (z5 b hb).2.2⟩, z4, ?_⟩
  cases y with
  | Direct i a =>
    have := (h.ties _ h2.2).1
    have := h.small
    exact ⟨h2.2, z1 i a rfl, word_val (by omega), if_congr Iff.rfl rfl rfl⟩
  | Given s => exact ⟨h2.2, rfl, rfl⟩
theorem keeps_output (w : Wire) : Keeps' c (Build.output w c) := by
  have e : (Build.output w c).plan.nodes.val = c.plan.nodes.val.set w.val { wire c w with output := true } :=
    vec_val (by have := h.room; simp; omega)
  have W : Wider c.plan (Build.output w c).plan := by
    refine ⟨rfl, rfl, rfl, by rw [e]; simp, fun v hv => ?_, List.prefix_rfl, List.prefix_rfl, le_rfl, fun _ _ => ⟨rfl, le_rfl, rfl⟩, rfl⟩
    unfold node
    rw [e]
    by_cases o : w.val = v
    · subst o; rw [getElem!_pos _ _ (by simpa using hv), List.getElem_set_self]; rfl
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne o, ← List.getElem!_eq_getElem?_getD]
  have l : (Build.output w c).plan.nodes.val.length = c.plan.nodes.val.length := by rw [e]; simp
  have a : ∀ l ∈ c.plan.lines.val, ∃ l' ∈ (Build.output w c).plan.lines.val, Alike l l' := fun l hl => ⟨l, hl, .refl l⟩
  exact ⟨g.wider (T := []) W (List.append_nil _).symm g.slot (fun _ _ _ => by omega) g.publics (fun _ x y => absurd y (not_lt.2 x)) (by simp)
      (g.regions.same W rfl) (fun k hk => (g.checks k hk).trans l.ge) (fun x => ⟨(g.batch x).1, (g.batch x).2.1, (g.batch x).2.2.1, by simp⟩)
      fun k hk => (g.tallied k hk).trans l.ge,
    r.grow h ⟨W, fun _ => has_same l rfl rfl rfl, reach_le h W a, List.prefix_rfl, List.prefix_rfl⟩ a (fun l hl => .inl ⟨l, hl, .refl l⟩)
      (fun _ => .inl) (fun _ => .inl) (fun _ => .inl) fun a ha => .inl ⟨a, ha, _, _, rfl⟩,
    fun u => u.same g W l rfl rfl rfl (fun k hk => ⟨k, hk, rfl⟩) fun k hk => ⟨k, hk, rfl⟩⟩
theorem keeps_claim {f : Form} (x : Formed c f) (hp : f.products.val.length < cap) (ok : (Build.claim f c).refused = false) :
    Keeps' c (Build.claim f c) := by
  unfold Build.claim at *
  generalize hq : (Build.Shaped c f ∧ _) = p at *
  have y : p := ((need_refused ..).1 ok).2
  rw [← hq] at y
  have a := addRow_appends (h.need p) ⟨(head c f).ring, (head c f).count, f, none, none, some c.slot, Build.ruled 2, none, vec [], 0#usize⟩
  refine Keeps'.of_need (p := p) ⟨(g.need p).addRow' _, (r.need p).append (h.need p) a (newer_nil _) (fun l hl => ?_) (by simp),
    fun u => u.addRow _⟩
  obtain rfl := List.mem_singleton.1 hl
  have st : f.star = none := by
    cases e : f.star with
    | none => rfl
    | some b =>
      obtain ⟨_, -, z⟩ := (y.2.2.2.2 b e).1
      simp [y.2.1] at z
  refine ⟨fun w hw => ?_, nofun, by simp, ⟨g.slot, x.head h, by simp [stars_none st], fun _ _ => .inr ⟨rfl, rfl⟩⟩, fun z => ?_,
    ⟨by simp [st], hp, fun w o => ⟨(x.wires o).lt, (y.1 w o).1, congrArg (·.val) (y.1 w o).2.1⟩⟩, nofun, nofun⟩
  · rw [line_wires _ _ _ _ _ _ _ [] (by simp)] at hw
    have hw : w ∈ formWires f := by simpa [nats] using hw
    exact ⟨(x.wires hw).1, ready_le_reach (a.lines ▸ List.mem_append_right _ hl) rfl hw⟩
  · rw [show _ = Ring.Bit from y.2.1] at z; simp [Whole] at z
theorem keeps_inAll (count : Usize) (hs : n + 16 * (4 * count.val + 1) < 2 ^ 32 - 2 ^ 22) (ok : (sourceInAll count c).2.refused = false) :
    Keeps' c (sourceInAll count c).2 := by
  have k := h.slots_le.1
  have := mapM_keeps (fun s => Full.apart .Source .K count (word s) (if 0 < s then some (word c.plan.regions.val.length) else none))
    (fun i d => Firm d (n + i * (4 * count.val + 1)) ∧ d.plan.regions.val.length = c.plan.regions.val.length + i ∧ d.plan.terms = c.plan.terms ∧
      (0 < i → (region d.plan c.plan.regions.val.length).unit = unitOf .K) ∧ (d.refused = false → Keeps' c d))
    (List.range c.plan.terms.slots.val) c ⟨by simpa using h, rfl, rfl, nofun, fun _ => ⟨g, r, id⟩⟩ fun i hi d e => by
      rw [List.length_range] at hi
      have b : (i + 1) * (4 * count.val + 1) ≤ 16 * (4 * count.val + 1) := Nat.mul_le_mul_right _ (by omega)
      have b' : (i + 1) * (4 * count.val + 1) = i * (4 * count.val + 1) + (4 * count.val + 1) := by ring
      have rm : room .K count.val = 4 * count.val := by simp [room, Build.room]
      have := h.room
      have wr : (word c.plan.regions.val.length).val = _ := word_val (by omega)
      simp only [List.getElem_range]
      obtain ⟨e1, e2, e3, e4, e5⟩ := e
      obtain ⟨a, -, er, k⟩ := apart_appends e1 .Source .K count (word i) (if 0 < i then some (word c.plan.regions.val.length) else none)
      have cp : ∀ x ∈ (if 0 < i then some (word c.plan.regions.val.length) else none), x.val < d.plan.regions.val.length ∧
          (region d.plan x.val).unit = unitOf .K := fun x hx => by
        split at hx <;> cases hx
        exact wr.symm ▸ ⟨by omega, e4 ‹_›⟩
      refine ⟨e1.apart (by omega) .Source served_k.wire (by omega) (by omega) ((word_le _).trans_lt (by omega)) fun x hx => (cp x hx).1,
        by rw [er, List.length_append, e2]; rfl, e3, fun _ => ?_, fun ok => ?_⟩
      · rcases Nat.eq_zero_or_pos i with rfl | z
        · unfold region; rw [er, ← show d.plan.regions.val.length = c.plan.regions.val.length from e2]; exact congrArg Region.unit (get_right _ _ 0)
        · exact (a.wider.parts (by omega)).2.2.1.trans (e4 z)
      · have y := e5 (k.1 ok).1
        exact y.trans (keeps_apart e1 y.1 y.2.1 served_k count _ _ (by omega) (by unfold cap; omega) (e3 ▸ (word_le _).trans_lt hi) cp ok)
  exact this.2.2.2.2 ok
theorem keeps_public {a : Wire} {p : Public} {op : Op} (ho : op = .And a p ∨ op = .Flip a p) (ha : Own c a.val)
    (hp : p.val < c.plan.publics.val.length) (ok : (Build.withPublic a p op c).2.refused = false) : Keeps' c (Build.withPublic a p op c).2 := by
  obtain ⟨⟨-, y⟩, y0⟩ := of_need ok
  have u := h.shown hp
  have v : (wire c a).ready.val ≤ n := (h.wire ha.lt).2.2.1
  have hs := h.small
  have t : (word (max (wire c a).ready.val (shown c.plan p.val).ready.val)).val = _ := word_val (by omega)
  refine keeps_node h g r _ _ (by rcases ho with rfl | rfl <;> nofun) (by rcases ho with rfl | rfl <;> nofun) (fun P W e => ?_)
  have f := feeds W e ha y.1.1 (by rw [t]; omega) fun _ => id
  have s : IsShown P p.val .Bit (shown c.plan p.val).count.val ∧
      (shown P p.val).ready.val ≤ (word (max (wire c a).ready.val (shown c.plan p.val).ready.val)).val :=
    ⟨W.isShown ⟨hp, y.2, rfl, fun z => by cases y.2.symm.trans z.2⟩, by rw [W.shown hp, t]; omega⟩
  unfold NodeOk
  rcases ho with rfl | rfl <;> simp only [e] <;>
    exact ⟨ok_bit, y0, h.capped u.1, W.terms ▸ g.bitSlot _, trivial, ⟨f, (W.fields ha.lt).2.1.trans y.1.2.1⟩, s⟩
omit M h g r in
theorem costs (a b : ℕ) : a + b + 2 ≤ (a + 2) * (b + 1) := by nlinarith

theorem keeps_first (x : Build.Call) (hx : Fine c (.first x)) (h1 : n + (Call.first x).cost c < 2 ^ 31)
    (ok : ((Call.first x).next c).refused = false) : Keeps' c ((Call.first x).next c) := by
  have hs := h.small
  have C := Proof.cap_eq
  cases x <;> simp only [Call.cost, Call.next, Fine, Build.Call.cost, Build.Call.next, Build.Call.Ok] at *
  case turnTo s => exact keeps_lists h g r rfl hx List.prefix_rfl List.prefix_rfl (fun _ _ => .inl) fun _ _ => .inl
  case output w => exact keeps_output h g r w
  case source y ring count =>
    refine keeps_source h g r y hx.1 count (by omega) (by omega) (fun z => ⟨(hx.2 ((need_refused ..).1 ok).1).resolve_right fun b => ?_, rfl⟩) ok
    exact (hx.1.resolve_right fun ⟨_, k, e, _⟩ => b ⟨k, e⟩).unnumbered z
  case low w =>
    refine keeps_node h g r _ _ nofun nofun (fun P W e => ?_)
    have f := W.fields hx.2.lt
    unfold NodeOk; simp only [e]
    exact ⟨ok_bit, (of_need ok).2, h.capped (h.wire hx.2.lt).2.1, W.terms ▸ g.bitSlot _, trivial, hx.2.lt, f.1 ▸ (of_need ok).1.2.1, f.2.1,
      (congrArg (·.val) f.2.2.1).le, rfl⟩
  case checkRing b => exact keeps_lists h g r rfl g.slot List.prefix_rfl List.prefix_rfl (fun _ _ => .inl) fun _ _ => .inl
  case paired count =>
    unfold paired at *
    have rm : room .Residue count.val = count.val := by simp [room, Build.room]
    have z := lt_of_le_of_lt (Nat.zero_le _) g.slot
    have s1 := h.apart (m := n + count.val + 1) (count := count) (slot := 0#usize) (copy := none) (by omega) .Source served_residue.wire
      (by omega) (by omega) (by simp) nofun
    obtain ⟨-, -, er, k⟩ := apart_appends h .Source .Residue count 0#usize none
    dsimp only at *
    split at ok <;> rename_i o <;> simp only [o, if_true, if_false]
    · exact keeps_apart h g r served_residue count _ _ (by omega) (by omega) z nofun ok
    · have k' := (apart_appends s1 .Source .Residue count c.slot (some (word c.plan.regions.val.length))).2.2.2.1 ok
      have a := keeps_apart h g r served_residue count 0#usize none (by omega) (by omega) z nofun k'.1
      refine a.trans (keeps_apart s1 a.1 a.2.1 served_residue count _ _ (by omega) (by omega) g.slot ?_ ok)
      rintro _ ⟨⟩
      have := h.room
      rw [word_val (by omega), region, er]
      exact ⟨by simp, congrArg Region.unit (get_right _ _ 0)⟩
  case given ring count t known =>
    refine keeps_node h g r _ _ nofun nofun (fun P W e => ?_) hx.small
    unfold NodeOk; simp only [e]
    exact ⟨hx.wire.ok, (of_need ok).2, by omega, W.terms ▸ g.slotOf_lt _, trivial⟩
  case ofSet U count t =>
    refine keeps_node h g r _ _ nofun nofun (fun P W e => ?_)
    have := others_val h.terms (of_need ok).1.2.1
    unfold NodeOk; simp only [e, W.terms]
    exact ⟨ok_bit, (of_need ok).2, by omega, g.bitSlot _, trivial, this⟩
  case givenPublic count t => exact keeps_shown h g r served_bit.wire ..
  case xor a b =>
    refine keeps_node h g r _ _ nofun nofun (fun P W e => ?_)
    have y := (of_need ok).1.2
    have v := h.wire hx.1.lt; have v' := h.wire hx.2.lt
    have t : (word (max (wire c a).ready.val (wire c b).ready.val)).val = _ :=
      word_val (by have : (wire c a).ready.val ≤ n := v.2.2.1; have : (wire c b).ready.val ≤ n := v'.2.2.1; omega)
    have f1 := feeds W e hx.1 y.1.1 (by rw [t]; omega) fun j o => by simp only [UScalar.val_and, Nat.testBit_and, Bool.and_eq_true] at o; exact o.1
    have f2 := feeds W e hx.2 y.2.1 (by rw [t]; omega) fun j o => by simp only [UScalar.val_and, Nat.testBit_and, Bool.and_eq_true] at o; exact o.2
    unfold NodeOk; simp only [e]
    exact ⟨ok_bit, (of_need ok).2, h.capped v.2.1, W.terms ▸ g.bitSlot _, trivial, ⟨f1, (W.fields hx.1.lt).2.1⟩, f2, (W.fields hx.2.lt).2.1.trans y.2.2.1⟩
  case not a =>
    refine keeps_node h g r _ _ nofun nofun (fun P W e => ?_)
    have f1 := feeds W e hx (of_need ok).1.2.1 le_rfl fun _ => id
    unfold NodeOk; simp only [e]
    exact ⟨ok_bit, (of_need ok).2, h.capped (h.wire hx.lt).2.1, W.terms ▸ g.bitSlot _, trivial, f1, (W.fields hx.lt).2.1⟩
  case and a p => exact keeps_public h g r (.inl rfl) hx.1 hx.2 ok
  case flip a p => exact keeps_public h g r (.inr rfl) hx.1 hx.2 ok
  case concat l =>
    obtain ⟨⟨-, y⟩, y0⟩ := of_need ok
    have t0 := h.most_ready (l := l.map (·.1)) (by simpa using fun a b k z => (hx _ z).1.lt)
    rw [List.map_map] at t0
    have t : (word (most (l.map fun x => (wire c x.1).ready.val))).val = most (l.map fun x => (wire c x.1).ready.val) :=
      word_val (lt_of_le_of_lt t0 (by omega))
    have k : (word (l.map (·.2.2.val)).sum).val = (l.map (·.2.2.val)).sum := word_val (by omega)
    have lv : (vec l).val = l := vec_val (by omega)
    refine keeps_node h g r _ _ nofun nofun (fun P W e => ?_)
    have f : ∀ z ∈ l, Feeds P c.plan.nodes.val.length z.1.val := fun z hz => feeds W e (hx z hz).1 (y z hz).1.1
      (t.symm ▸ le_most (List.mem_map.2 ⟨z, hz, rfl⟩)) fun j o => (fold_bits (fun x : Wire × Usize × Usize => (wire c x.1).known) l _ o).2 z hz
    unfold NodeOk; simp only [e, lv]
    exact ⟨ok_bit, y0, by omega, W.terms ▸ g.bitSlot _, trivial, k.symm, fun z hz => ⟨f z hz, by rw [(W.fields (hx z hz).1.lt).2.1]; exact (y z hz).2⟩⟩
  case input j ring count t =>
    have y := masked_need h _ (bare t (.Input j) ring count (one j)) _ _ _ (by show n + room ring count.val < _; omega) ok
    exact (keeps_entered (h.need _) (g.need _) (r.need _) j (y.imp id .inl) (by omega) (by omega) ok).of_need
  case keep f U t =>
    have := costs f.products.val.length (head c f).count.val
    exact keeps_keepIn h g r U t (hx.2.sendable h (hx.2.none hx.1) (fun _ => h.unpacked hx.1 _) t) 0#u32 (by omega) (by omega) (by omega) (.inl rfl) ok
  case «open» f U t =>
    have := costs f.products.val.length (head c f).count.val
    exact keeps_opened h g r U t (hx.2.sendable h (hx.2.none hx.1) (fun _ => h.unpacked hx.1 _) t) 1 (by omega) (by omega) ok
  case loose ring count v U t => exact keeps_loose h g r (by omega) ok
  case sum U count t =>
    exact keeps_told h g r (plainly_bare g t U served_residue (by rintro (x | x) <;> cases x) (by omega)) ok rfl (.inr (.inr ⟨rfl, rfl, rfl⟩))
  case cut U count k t => exact keeps_cut h g r (by omega) ok
  case claim f =>
    exact keeps_claim h g r hx (by have := Nat.le_mul_of_pos_right (f.products.val.length + 1) (m := (head c f).count.val + 1) (by omega); omega) ok
  case tie w =>
    have y := ((need_refused ..).1 ok).2
    exact keeps_tie h g r [w] _ (by simp) (by simp) (by simpa using ⟨hx.1, .inl y.1⟩)
  case factors count t =>
    refine keeps_lists h g r rfl g.slot List.prefix_rfl ?_ (fun _ _ => .inl) fun _ _ => .inl
    rw [show (Build.factors count t c).2.plan.factors.val = _ from snoc_val _ (by have := h.lengths; omega)]
    exact List.prefix_append ..
  case guard | «seal» => exact keeps_lists h g r rfl g.slot List.prefix_rfl List.prefix_rfl (fun _ _ => .inl) fun _ _ => .inl
  case numbers j bits y => exact keeps_numbers h g r j bits y (by omega) (fun b m => (hx.1 b m).1) hx.2 ok
  case sourceInAll count => exact keeps_inAll h g r count (by omega) ok
  case sumOf l b =>
    obtain ⟨⟨-, y⟩, y0⟩ := of_need ok
    have t0 := h.most_ready fun w hw => (hx.2 w hw).lt
    have t : (word (most (l.map fun x => (wire c x).ready.val))).val = most (l.map fun x => (wire c x).ready.val) := word_val (by omega)
    have k := (h.wire (hx.2 _ (mem_get (List.length_pos_iff.2 hx.1))).lt).2.1
    have lv : (vec l).val = l := vec_val (by omega)
    refine keeps_node h g r _ _ nofun nofun (fun P W e => ?_)
    have f : ∀ z ∈ l, Feeds P c.plan.nodes.val.length z.val := fun z hz => feeds W e (hx.2 z hz) (y z hz).1
      (t.symm ▸ le_most (List.mem_map.2 ⟨z, hz, rfl⟩)) fun j o => (fold_bits (fun x : Wire => (wire c x).known) l _ o).2 z hz
    unfold NodeOk; simp only [e, lv]
    exact ⟨ok_bit, y0, h.capped k, W.terms ▸ g.bitSlot _, trivial, hx.1, fun z hz => ⟨f z hz, (W.fields (hx.2 z hz).lt).2.1.trans (y z hz).2.1⟩⟩
  case zeros count =>
    have a := (addNode_appends h ⟨.Bit, count, 0#usize, Build.set (2 ^ 32 - 1), false, Build.slotOf c .Bit, false, .Zero⟩).1
    refine ⟨g.addNode h _ nofun nofun ?_, r.plain h a (newer_nil _) (by simp), fun u => u.plain g a (by simp) rfl⟩
    unfold NodeOk; simp only [show node _ c.plan.nodes.val.length = _ from a.node_new 0]
    exact ⟨ok_bit, ((need_refused ..).1 ok).2, by show count.val < _; omega, g.bitSlot True, rfl⟩
  case note j count t =>
    have y := ((need_refused ..).1 ((told_appends (h.need _) _).2.2.1 ok).1).2
    exact (keeps_told (h.need _) (g.need _) (r.need _) (plainly_bare (g.need _) t _ served_residue (by rintro (x | x) <;> cases x) (by omega)) ok rfl
      (.inl ⟨j, rfl, y, rfl, rfl, .inl rfl⟩)).of_need

end Refine.SeedEngine.Batch.Full

import Refine.SeedEngine.Proof.Program.Closed.Base
/-! # The parts of the link and of the check, one by one -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-! ## Tools -/
theorem CheckRing.ok {r : Ring} (h : CheckRing r) : RingOk r := by
  rcases h with rfl | rfl | ⟨n, rfl, a⟩ | rfl | rfl
  exacts [ok_k, ok_f, ok_l a, ok_six, ok_large6]
theorem CheckRing.whole {r : Ring} (h : CheckRing r) : PlainRing r ∨ Inner r := by
  rcases h with rfl | rfl | ⟨n, rfl, a⟩ | rfl | rfl <;> simp [PlainRing, Inner]
theorem CheckRing.ne_bit {r : Ring} (h : CheckRing r) : r ≠ .Bit := by
  rcases h with rfl | rfl | ⟨n, rfl, a⟩ | rfl | rfl <;> nofun
section
variable {c c' : Program} {n : ℕ}
theorem Sound.nodes_room (h : Sound c n) : c.plan.nodes.val.length + 2 < 2 ^ 32 := by have := h.small; have := h.lengths.1; omega
theorem Sound.publics_room (h : Sound c n) : c.plan.publics.val.length + 2 < 2 ^ 32 := by have := h.small; have := h.lengths.2.1; omega
theorem Sound.steps_room (h : Sound c n) : c.plan.steps.val.length + 2 < 2 ^ 32 := by have := h.small; have := h.steps_le; omega
theorem Sound.regions_room (h : Sound c n) : c.plan.regions.val.length + 2 < 2 ^ 32 := by have := h.small; have := h.regions_le; omega
theorem Sound.lines_room (h : Sound c n) : c.plan.lines.val.length + 2 < 2 ^ 32 := by have := h.small; have := h.lines_le; omega
theorem Sound.slots_some (h : Sound c n) : 0 < c.plan.terms.slots.val := h.terms.2.2.2.2.1
/-- A wire past the old ones is no old mask. -/
theorem Sound.not_mask (h : Sound c n) {w : ℕ} (hw : c.plan.nodes.val.length ≤ w) {s : Step} (hs : s ∈ c.plan.steps.val) :
    s.mask.map (·.val) ≠ some w := by
  intro e
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
  have := (h.steps s hs).2.2.2.2 a ha
  omega
theorem source_plain {ring : Ring} (h : PlainRing ring) (y : Family) (k : Usize) (c : Program) :
    source y ring k c = drawn .Source y ring k false c := by
  have : need c (¬ Inner ring) = c := by simp [need, not_inner h]
  rw [source, this]
/-- One new wire, and no new place. -/
theorem Atoms.made_one (h : Sound c n) {x : Node} (h1 : c'.plan.nodes = snoc c.plan.nodes x) (h2 : c'.plan.steps = c.plan.steps) :
    Made c c' (word c.plan.nodes.val.length) x := by
  have l := h.nodes_room
  have e : c'.plan.nodes.val = c.plan.nodes.val ++ [x] := by rw [h1, snoc_val _ (by omega)]
  rw [← word_val (n := c.plan.nodes.val.length) (by omega)] at l
  refine ⟨by rw [word_val (by have := h.nodes_room; omega)], ⟨?_, fun s hs _ => ?_⟩, ?_⟩
  · rw [word_val (by have := h.nodes_room; omega), e]; simp
  · rw [h2] at hs; exact h.not_mask (by rw [word_val (by have := h.nodes_room; omega)]) hs
  · rw [word_val (by have := h.nodes_room; omega), node, e, getElem!_snoc]
theorem Atoms.later_same (h2 : c'.plan.steps = c.plan.steps) : ∀ s ∈ c'.plan.steps.val.drop c.plan.steps.val.length,
    (∀ w ∈ s.mask.toList ++ s.out.toList, c.plan.nodes.val.length ≤ w.val) ∧
      ∀ u ∈ s.public.toList ++ s.voids.toList, c.plan.publics.val.length ≤ u.val := by simp [h2]
theorem Atoms.later_one {t : Step} (h2 : c'.plan.steps.val = c.plan.steps.val ++ [t])
    (ht : (∀ w ∈ t.mask.toList ++ t.out.toList, c.plan.nodes.val.length ≤ w.val) ∧
      ∀ u ∈ t.public.toList ++ t.voids.toList, c.plan.publics.val.length ≤ u.val) :
    ∀ s ∈ c'.plan.steps.val.drop c.plan.steps.val.length, (∀ w ∈ s.mask.toList ++ s.out.toList, c.plan.nodes.val.length ≤ w.val) ∧
      ∀ u ∈ s.public.toList ++ s.voids.toList, c.plan.publics.val.length ≤ u.val := by
  intro s hs
  rw [h2, List.drop_left, List.mem_singleton] at hs
  exact hs ▸ ht
theorem Atoms.prefix_snoc {α : Type} {v : alloc.vec.Vec α} (x : α) (h : v.val.length + 1 < 2 ^ 32) : v.val <+: (snoc v x).val := by
  rw [snoc_val _ h]; exact List.prefix_append ..
theorem Atoms.grown_val (h : Sound c n) (u : Use) (family : Family) (ring : Ring) (count : Usize) :
    (vec (grown c u family ring count)).val = grown c u family ring count := h.grown_val ..
/-- The stream of each region after a draw. -/
theorem Atoms.grown_stream (u : Use) (family : Family) (ring : Ring) (count : Usize) {G : Region} (hG : G ∈ grown c u family ring count) :
    G ∈ c.plan.regions.val ∨ G.stream = u := mem_grown hG
theorem Atoms.noBlind_grown (h : Sound c n) {u : Use} {family : Family} {ring : Ring} {count : Usize} (hu : u = .Source ∨ u = .Mask)
    (e : c'.plan.regions = vec (grown c u family ring count)) (nb : NoBlind c) : NoBlind c' := by
  intro G hG
  rw [e, Atoms.grown_val h] at hG
  rcases Atoms.grown_stream u family ring count hG with m | m
  · exact nb G m
  · rw [m]; exact hu
theorem Atoms.reads_grown (h : Sound c n) {u : Use} {family : Family} {ring : Ring} {count : Usize} {sealed : Bool} {w : ℕ}
    (e : c'.plan.regions = vec (grown c u family ring count)) (hw : node c'.plan w = drawnNode c u family ring count sealed) :
    Reads c'.plan w u family := reads_drawn h hw e
/-- The regions of blinds after a draw from another stream. -/
theorem Atoms.blinds_grown (h : Sound c n) {u : Use} {family : Family} {ring : Ring} {count : Usize} (hu : u ≠ .Blind)
    (e : c'.plan.regions = vec (grown c u family ring count)) {S : program.Unit → Prop}
    (z : ∀ G ∈ c.plan.regions.val, G.stream = .Blind → S G.unit) : ∀ G ∈ c'.plan.regions.val, G.stream = .Blind → S G.unit := fun G hG b => by
  rw [e, h.grown_val] at hG
  exact (mem_grown hG).elim (z G · b) fun q => absurd (q.symm.trans b) hu
theorem Atoms.second {α : Type} [Inhabited α] (l : List α) (x y : α) : (l ++ [x] ++ [y])[l.length + 1]! = y := by simp
theorem Atoms.one_ne (j : Usize) : (one j).val ≠ 0 := by rw [one_val]; positivity
theorem Atoms.within_one {j : Usize} (hj : j.val < 32) (U : U32) : Within (one j) U ↔ U.val.testBit j.val := by
  rw [Within, one_val, Nat.mod_eq_of_lt hj, Nat.and_comm, Nat.and_two_pow]
  have := Nat.two_pow_pos j.val
  cases U.val.testBit j.val
  · simp only [Bool.toNat_false, Nat.zero_mul, Bool.false_eq_true, iff_false]; omega
  · simp
theorem Atoms.admits_known (j : Usize) : Admits c (.Known j 0#u32) ↔ j.val < 32 ∧ c.plan.parties.preparers.val.testBit j.val := by
  simp [Admits, Within, card, members]
/-- A step that adds only places with no form. -/
theorem grew_of {m : ℕ} (h : Inv c n) (s : Sound c' m) (g : Grown c c') (st : Still c c') (h1 : c'.plan.lines = c.plan.lines)
    (h4 : ∀ s ∈ c'.plan.steps.val, s ∈ c.plan.steps.val ∨ s.form = none) (core : c'.refused = false → Core c → Core c') : Grew c c' m :=
  ⟨⟨s, fun ok => let a := h.2 (g.ext.refused ok); ⟨core ok a.1, a.2.mono h.1 g.ext h1 g.same.1 g.same.2.1 h4⟩⟩, g, st⟩

/-- The rules on a place with a mask of its own and no form. -/
theorem Atoms.fits_masked (h : Sound c n) {kind : Kind} {ring : Ring} {count round : Usize} {U known : U32} {family : Family}
    (hr : RingOk ring) (hw : PlainRing ring ∨ kind = .Kept ∧ Inner ring) (hc : count.val < cap)
    (ok : (masked (bare round kind ring count U) family known c).2.refused = false)
    (hk : (∃ j : Usize, j.val < 32 ∧ kind = .Input j ∧ U = one j) ∨ kind = .Kept ∧ ring ≠ .Bit) :
    Fits (masked (bare round kind ring count U) family known c).2.plan c.plan.steps.val.length := by
  have l1 := h.nodes_room
  have l2 := h.publics_room
  have l3 := h.steps_room
  generalize e : (masked (bare round kind ring count U) family known c).2 = d at ok ⊢
  have ok' := (masked_refused c _ family known).1 (e ▸ ok)
  have en : d.plan.nodes.val = c.plan.nodes.val ++ [drawnNode c .Mask family ring count false] ++
      [⟨ring, count, round, known, false, slotOf c ring, false, .Shown⟩] := by
    rw [← e, masked_nodes, snoc_val _ (by rw [snoc_val _ (by omega)]; simp; omega), snoc_val _ (by omega)]; rfl
  have ep : d.plan.publics.val = c.plan.publics.val ++ [⟨ring, count, round, false⟩] := by
    rw [← e, masked_publics, snoc_val _ (by omega)]; rfl
  have es : step d.plan c.plan.steps.val.length = { bare round kind ring count U with
      mask := some (word c.plan.nodes.val.length), «public» := some (word c.plan.publics.val.length),
      out := some (outOf c (bare round kind ring count U) family) } := by
    rw [step, ← e, masked_steps, snoc_val _ (by omega), getElem!_snoc]
  have et : d.plan.terms = c.plan.terms := by rw [← e]; rfl
  have eq : d.plan.parties = c.plan.parties := by rw [← e]; rfl
  have o := outOf_val c (bare round kind ring count U) family (by omega)
  have a := word_val (n := c.plan.nodes.val.length) (by omega)
  have u := word_val (n := c.plan.publics.val.length) (by omega)
  have na : node d.plan c.plan.nodes.val.length = drawnNode c .Mask family ring count false := by
    rw [node, en, getElem!_snoc_lt _ (by simp), getElem!_snoc]
  have no : node d.plan (c.plan.nodes.val.length + 1) = ⟨ring, count, round, known, false, slotOf c ring, false, .Shown⟩ := by
    rw [node, en, Atoms.second]
  have su : shown d.plan c.plan.publics.val.length = ⟨ring, count, round, false⟩ := by rw [shown, ep, getElem!_snoc]
  have pl : Plainly c (bare round kind ring count U) := hw.elim (plainly_bare h _ _ _ _) fun y => plainly_whole h _ (.inl y.1) _ _ hr (.inr y.2)
  have un : (region d.plan (word (spot c .Mask family ring)).val).unit = unitOf ring := by
    rw [h.spot_val, region, ← e, masked_regions, h.grown_val]
    exact (congrArg Region.unit (grown_spot c .Mask family ring count)).trans (before_fields c .Mask family ring).2.2.1
  intro v u' hv hu
  rw [es] at hv hu
  have es' : step { d.plan with rounds := v, folds := u' } c.plan.steps.val.length = _ := es
  have sm : ∀ b ∈ some (word c.plan.nodes.val.length), ¬ FromSmall { d.plan with rounds := v, folds := u' } b.val := by
    rintro _ ⟨⟩ ⟨r', i', o, o'⟩
    rw [a] at o
    obtain ⟨rfl, -⟩ := Op.Drawn.inj ((congrArg Node.op na).symm.trans o)
    exact unitOf_ne_small _ (un.symm.trans o')
  refine Bare.ok ?_
  unfold Bare
  rw [es']
  refine ⟨pl.first ⟨rfl, rfl, rfl, rfl, rfl⟩ sm hu, ok'.2.2.2.1, hc, ok'.2.2.1, hv, ok'.2.2.2.2.1, ?_, ?_, rfl, rfl, vec_nil, vec_nil, ?_, ?_, ?_, by simp [bare], by simp [bare],
    by simp [bare], ?_⟩
  · show _ &&& d.plan.parties.preparers.val = _
    rw [eq]; exact ok'.2.2.2.2.2
  · show 0 < d.plan.terms.slots.val
    rw [et]; exact h.slots_some
  · rintro _ ⟨rfl⟩
    rw [a]
    exact ⟨⟨show _ < d.plan.nodes.val.length by rw [en]; simp, congrArg Node.ring na, congrArg (·.count.val) na⟩, .inl ⟨_, _, congrArg Node.op na⟩⟩
  · rintro _ ⟨rfl⟩
    rw [o]
    exact ⟨show _ < d.plan.nodes.val.length by rw [en]; simp, congrArg Node.ring no, congrArg (·.count.val) no⟩
  · rintro _ ⟨rfl⟩
    rw [u]
    exact ⟨⟨show _ < d.plan.publics.val.length by rw [ep]; simp, congrArg Shown.ring su, congrArg (·.count.val) su, not_given su⟩, congrArg Shown.ready su⟩
  · have mk : ∃ a o u, some (word c.plan.nodes.val.length) = some a ∧ some (outOf c (bare round kind ring count U) family) = some o ∧
        some (word c.plan.publics.val.length) = some u ∧ (node { d.plan with rounds := v, folds := u' } o.val).op = .Shown ∧
        (node { d.plan with rounds := v, folds := u' } o.val).ready = round :=
      ⟨_, _, _, rfl, rfl, rfl, by rw [o]; exact congrArg Node.op no, by rw [o]; exact congrArg Node.ready no⟩
    rcases hk with ⟨j, hj, rfl, rfl⟩ | ⟨rfl, hb⟩
    · exact ⟨hj, by show (one j).val = _; rw [one_val, Nat.mod_eq_of_lt hj], rfl, mk⟩
    · exact ⟨mk, fun _ => hb⟩

theorem Atoms.masked_nodes_val (h : Sound c n) (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.nodes.val =
    c.plan.nodes.val ++ [drawnNode c .Mask family s.ring s.count false] ++ [⟨s.ring, s.count, s.round, known, false, slotOf c s.ring, false, .Shown⟩] := by
  have l1 := h.nodes_room
  rw [masked_nodes, snoc_val _ (by rw [snoc_val _ (by omega)]; simp; omega), snoc_val _ (by omega)]
theorem Atoms.masked_steps_val (h : Sound c n) (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.steps.val =
    c.plan.steps.val ++ [{ s with mask := some (word c.plan.nodes.val.length), «public» := some (word c.plan.publics.val.length),
                                  out := some (outOf c s family) }] := by
  have l3 := h.steps_room
  rw [masked_steps, snoc_val _ (by omega)]
theorem Atoms.grown_masked (h : Sound c n) (s : Step) (family : Family) (known : U32) (hs : s.voids = none) :
    Grown c (masked s family known c).2 := by
  have l1 := h.nodes_room
  have l2 := h.publics_room
  refine ⟨extends_masked h s family known, by rw [Atoms.masked_nodes_val h, List.append_assoc]; exact List.prefix_append ..,
    ⟨masked_ties .., masked_numbers .., masked_factors .., masked_factors_ready .., masked_own_wires .., masked_weighed .., masked_slot ..⟩,
    Atoms.later_one (Atoms.masked_steps_val h s family known) ?_⟩
  simp [hs, outOf_val c s family (by omega), word_val (n := c.plan.nodes.val.length) (by omega),
    word_val (n := c.plan.publics.val.length) (by omega)]
theorem Atoms.made_masked (h : Sound c n) (s : Step) (family : Family) (known : U32) : Made c (masked s family known c).2 (outOf c s family)
    ⟨s.ring, s.count, s.round, known, false, slotOf c s.ring, false, .Shown⟩ := by
  have l1 := h.nodes_room
  have o := outOf_val c s family (by omega)
  refine ⟨by omega, ⟨by rw [o, Atoms.masked_nodes_val h]; simp, fun t ht _ => ?_⟩, by rw [o, node, Atoms.masked_nodes_val h, Atoms.second]⟩
  rw [Atoms.masked_steps_val h, List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · exact h.not_mask (by omega) ht
  · simp [o, word_val (n := c.plan.nodes.val.length) (by omega)]
theorem Atoms.core_masked (h : Sound c n) (g : Core c) (s : Step) (family : Family) (known : U32) (hr : RingOk s.ring)
    (h1 : n + room s.ring s.count.val + s.count.val + 4 < 2 ^ 32 - 2 ^ 20) (ok : (masked s family known c).2.refused = false)
    (hk : ∀ j, known.val.testBit j → ∃ i, s.kind = .Input i ∧ i.val = j)
    (hs : Fits (masked s family known c).2.plan c.plan.steps.val.length) : Core (masked s family known c).2 := by
  have l1 := h.nodes_room
  have l2 := h.publics_room
  have k := (masked_refused c s family known).1 ok
  have g1 := g.drawn h .Mask family false hr (by omega) ((drawn_refused ..).2 ⟨k.1, k.2.1, k.2.2.2.1⟩)
  have s1 := h.drawn (m := n + room s.ring s.count.val + s.count.val + 1) (count := s.count) (by omega) .Mask family false hr (by omega) (by omega)
  have e1 : (drawn .Mask family s.ring s.count false c).2.plan.nodes.val = c.plan.nodes.val ++ [drawnNode c .Mask family s.ring s.count false] := by
    rw [drawn_nodes, snoc_val _ (by omega)]
  have en := Atoms.masked_nodes_val h s family known
  have es := Atoms.masked_steps_val h s family known
  have o := outOf_val c s family (by omega)
  have a := word_val (n := c.plan.nodes.val.length) (by omega)
  have no := (Atoms.made_masked h s family known).node
  rw [o] at no
  have na : node (masked s family known c).2.plan c.plan.nodes.val.length = drawnNode c .Mask family s.ring s.count false := by
    rw [node, en, getElem!_snoc_lt _ (by simp), getElem!_snoc]
  obtain ⟨G, b, r1, -, r3, -⟩ := Atoms.reads_grown h (masked_regions c s family known) na
  have V : Wider (drawn .Mask family s.ring s.count false c).2.plan (masked s family known c).2.plan :=
    ⟨rfl, rfl, by rw [e1, en]; simp, fun w hw => by rw [node, node, en, ← e1, getElem!_snoc_lt _ hw],
      by rw [es]; exact List.prefix_append .., by rw [masked_publics, drawn_publics]; exact Atoms.prefix_snoc _ (by omega), le_rfl, fun _ _ => ⟨rfl, le_rfl⟩⟩
  have st : step (masked s family known c).2.plan c.plan.steps.val.length = { s with
      mask := some (word c.plan.nodes.val.length), «public» := some (word c.plan.publics.val.length), out := some (outOf c s family) } := by
    rw [step, es, getElem!_snoc]
  refine g1.grow s1 V (fun w x y => ?_) (fun p x y => ?_) fun p x y => absurd y (not_lt.2 x)
  · obtain rfl : w = c.plan.nodes.val.length + 1 := by rw [e1] at x; rw [en] at y; simp at x y; omega
    refine ⟨?_, fun G i e => (by rw [no] at e; cases e), fun _ => ⟨_, by rw [es]; exact List.mem_append_right _ (List.mem_singleton_self _),
      ?_, fun j _ e => ?_⟩, fun _ _ e => by rw [no] at e; cases e⟩
    · unfold NodeOk
      simp only [no]
      exact ⟨hr.up, k.2.2.2.1, by rw [Proof.cap_eq]; omega, h.slotOf_lt _, trivial⟩
    · exact congrArg some o
    · unfold Knows at e; rw [no] at e; exact hk j e
  · obtain rfl : p = c.plan.steps.val.length := by rw [drawn_steps] at x; rw [es] at y; simp at y; omega
    refine ⟨hs, fun x hx => ?_⟩
    rw [st] at hx
    obtain rfl := Option.some.inj hx
    refine ⟨.inl (by rw [a]; exact ⟨G, b, r1, r3⟩), fun p' hp' e => ?_⟩
    by_contra ne
    have lt : p' < c.plan.steps.val.length := by rw [es] at hp'; simp at hp'; omega
    rw [step, es, getElem!_snoc_lt _ lt] at e
    have := (h.steps _ (by rw [getElem!_pos c.plan.steps.val p' lt]; exact List.getElem_mem _)).2.2.2.2 _ e
    omega
theorem Atoms.calm_masked (h : Sound c n) (s : Step) (family : Family) (known : U32)
    (h1 : n + room s.ring s.count.val < 2 ^ 32 - 2 ^ 20) (hf : family = .All ∨ (¬ Binary s.ring ∧ unitOf s.ring ≠ .Large) ∧ ¬ Inner s.ring) :
    Calm c (masked s family known c).2 := fun S z => by
  refine ⟨?_, Atoms.blinds_grown (u := .Mask) h nofun (masked_regions c s family known) z.2⟩
  have l1 := h.nodes_room
  have l2 := h.publics_room
  have e1 : (drawn .Mask family s.ring s.count false c).2.plan.nodes.val = c.plan.nodes.val ++ [drawnNode c .Mask family s.ring s.count false] := by
    rw [drawn_nodes, snoc_val _ (by omega)]
  have en := Atoms.masked_nodes_val h s family known
  refine (z.1.drawn h .Mask family s.ring s.count false h1 hf nofun).same ⟨rfl, rfl, by rw [e1, en]; simp,
    fun w hw => by rw [node, node, en, ← e1, getElem!_snoc_lt _ hw], by rw [Atoms.masked_steps_val h]; exact List.prefix_append ..,
    by rw [masked_publics, drawn_publics]; exact Atoms.prefix_snoc _ (by omega), le_rfl, fun _ _ => ⟨rfl, le_rfl⟩⟩ rfl fun w a b r i o => ?_
  obtain rfl : w = c.plan.nodes.val.length + 1 := by rw [e1] at a; rw [en] at b; simp at a b; omega
  rw [node, en, Atoms.second] at o; cases o
/-- What a masked place with no form gives. -/
theorem masked_grew {m : ℕ} (h : Inv c n) (hm : m < 2 ^ 32 - 2 ^ 20) {kind : Kind} {ring : Ring} {count round : Usize} {U known : U32}
    {family : Family} (hr : RingOk ring) (hw : PlainRing ring ∨ kind = .Kept ∧ Inner ring ∧ family = .All)
    (h1 : n + room ring count.val + count.val + 4 ≤ m) (h2 : round.val ≤ m)
    (hk : (masked (bare round kind ring count U) family known c).2.refused = false →
      (∃ j : Usize, j.val < 32 ∧ kind = .Input j ∧ U = one j ∧ known = one j) ∨ kind = .Kept ∧ ring ≠ .Bit ∧ known = 0#u32) :
    Grew c (masked (bare round kind ring count U) family known c).2 m ∧ Calm c (masked (bare round kind ring count U) family known c).2 := by
  refine ⟨grew_of h (h.1.masked hm _ family known hr (show n + count.val + room ring count.val + 4 ≤ m by omega) ⟨h2, rfl, vec_nil, vec_nil⟩)
    (Atoms.grown_masked h.1 _ family known rfl) ⟨masked_link .., masked_folds ..⟩ (masked_lines ..) (fun s hs => ?_) fun ok g => ?_,
    Atoms.calm_masked h.1 _ family known (show n + room ring count.val < _ by omega)
      (hw.elim (fun a => .inr ⟨not_wide a, not_inner a⟩) fun a => .inl a.2.2)⟩
  · rw [Atoms.masked_steps_val h.1, List.mem_append, List.mem_singleton] at hs
    exact hs.imp id fun e => by rw [e]; rfl
  · refine Atoms.core_masked h.1 g _ family known hr (show n + room ring count.val + count.val + 4 < _ by omega) ok (fun j hj => ?_)
      (Atoms.fits_masked h.1 hr (hw.imp id fun a => ⟨a.1, a.2.1⟩) (by rw [Proof.cap_eq]; omega) ok
        ((hk ok).imp (fun ⟨j, a, b, c, _⟩ => ⟨j, a, b, c⟩) fun ⟨a, b, _⟩ => ⟨a, b⟩))
    rcases hk ok with ⟨i, hi, rfl, -, rfl⟩ | ⟨-, -, rfl⟩
    · rw [one_val, Nat.mod_eq_of_lt hi, Nat.testBit_two_pow] at hj
      exact ⟨i, rfl, by simpa using hj⟩
    · simp at hj

/-- The rules on a place whose reply all read. -/
theorem Atoms.fits_told (h : Sound c n) {s : Step} (hr : PlainRing s.ring ∨ Plainly c s) (hc : s.count.val < cap) (ok : (told s c).2.refused = false)
    (hs : s.slot.val < c.plan.terms.slots.val ∧ s.dot = none ∧ s.inner = none ∧ s.parts.val = [] ∧ s.also.val = [] ∧ s.mask = none ∧
      s.out = none ∧ s.packed = none ∧ s.voids = none)
    (hf : ∀ f ∈ s.form, FormOk c.plan f s.ring s.count.val ∧ formWires f ≠ [] ∧ ∀ w ∈ reads f, (node c.plan w).ready.val < s.round.val)
    (hk : (∃ j : Usize, j.val < 32 ∧ s.kind = .Note j ∧ s.ring = .Residue ∧ s.senders = one j ∧ s.form = none) ∨
      s.kind = .Open ∧ s.ring ≠ .Bit) : Fits (told s c).2.plan c.plan.steps.val.length := by
  have l2 := h.publics_room
  have l3 := h.steps_room
  have ok' := (told_refused c s).1 ok
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hs
  have ep : (told s c).2.plan.publics.val = c.plan.publics.val ++ [⟨s.ring, s.count, s.round, false⟩] := by
    rw [told_publics, snoc_val _ (by omega)]
  have es : step (told s c).2.plan c.plan.steps.val.length = { s with «public» := some (word c.plan.publics.val.length) } := by
    rw [step, told_steps, snoc_val _ (by omega), getElem!_snoc]
  have u := word_val (n := c.plan.publics.val.length) (by omega)
  have su : shown (told s c).2.plan c.plan.publics.val.length = ⟨s.ring, s.count, s.round, false⟩ := by rw [shown, ep, getElem!_snoc]
  intro v u' hv hu
  rw [es] at hv hu
  have es' : step { (told s c).2.plan with rounds := v, folds := u' } c.plan.steps.val.length = _ := es
  refine Bare.ok ?_
  unfold Bare
  rw [es']
  refine ⟨hr.elim .inl fun x => x.first ⟨rfl, rfl, rfl, rfl, rfl⟩ (by simp [s6]) hu, ok'.2.2.1, hc, ok'.2.1, hv, ok'.2.2.2.1, ok'.2.2.2.2, s1, s2, s3, s4, s5, by simp [s6], by simp [s7], ?_, hf, by simp [s8],
    by simp [s9], ?_⟩
  · rintro _ ⟨rfl⟩
    rw [u]
    exact ⟨⟨show _ < (told s c).2.plan.publics.val.length by rw [ep]; simp, congrArg Shown.ring su, congrArg (·.count.val) su, not_given su⟩,
      congrArg Shown.ready su⟩
  · rcases hk with ⟨j, hj, k1, k2, k3, k4⟩ | ⟨k1, hb⟩
    · simp only [k1]
      exact ⟨hj, by rw [k3, one_val, Nat.mod_eq_of_lt hj], k4, k2, s6, s7, rfl⟩
    · simp only [k1]
      exact ⟨⟨s6, s7, rfl⟩, fun _ => hb⟩
theorem Atoms.core_told (h : Sound c n) {m : ℕ} (hm : m < 2 ^ 32 - 2 ^ 20) (g : Core c) {s : Step} (hr : RingOk s.ring)
    (h1 : n + 1 ≤ m ∧ s.count.val ≤ m ∧ s.round.val ≤ m) (hs : s.mask = none) (hf : Fits (told s c).2.plan c.plan.steps.val.length) :
    Core (told s c).2 :=
  (g.addShown h s.ring s.count s.round false).addStep (h.addShown hm false h1.1 ⟨hr, h1.2⟩) _ hf (by simp [hs])
theorem Atoms.grown_told (h : Sound c n) {s : Step} (hs : s.mask = none ∧ s.out = none ∧ s.voids = none) : Grown c (told s c).2 := by
  have l2 := h.publics_room
  have l3 := h.steps_room
  refine ⟨extends_told h s hs.2.1, List.prefix_rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    Atoms.later_one (by rw [told_steps, snoc_val _ (by omega)]) ?_⟩
  simp [hs, word_val (n := c.plan.publics.val.length) (by omega)]
/-- One more line keeps Rest, also after one more place with the form of this line. -/
theorem Atoms.rest_line (h : Sound c n) (e : Extends c c') (r : Rest c) {L : Line} (h1 : c'.plan.lines.val = c.plan.lines.val ++ [L])
    (h2 : c'.plan.ties = c.plan.ties) (h3 : c'.plan.numbers = c.plan.numbers)
    (h4 : ∀ s ∈ c'.plan.steps.val, s ∈ c.plan.steps.val ∨ s.form = some L.form ∧ Rowed s L) (hL : LineFits c' L) : Rest c' := by
  refine ⟨fun M hM => ?_, fun s hs f hf => ?_, fun t ht w hw => ?_, fun x hx => ?_⟩
  · rw [h1, List.mem_append, List.mem_singleton] at hM
    rcases hM with hM | rfl
    · exact (r.lines M hM).mono h e hM
    · exact hL
  · rcases h4 s hs with hs | hs
    · obtain ⟨M, hM, eM⟩ := r.forms s hs f hf
      exact ⟨M, by rw [h1]; exact List.mem_append_left _ hM, eM⟩
    · rw [Option.mem_def, hs.1, Option.some.injEq] at hf
      exact ⟨L, by rw [h1]; simp, hf, hs.2⟩
  · rw [h2] at ht
    have := r.ties t ht w hw
    exact ⟨e.has _ this.1, (e.node this.1.1).2.1.trans this.2⟩
  · rw [h3] at hx
    exact (r.numbers x hx).mono h e
end

variable {c : Program} {n m : ℕ} (h : Inv c n) (hm : m < 2 ^ 32 - 2 ^ 20)
include h

theorem need_atom (p : Prop) : Atom c (need c p) n ∧ (need c p).plan = c.plan ∧ ((need c p).refused = false ↔ c.refused = false ∧ p) := 
  ⟨⟨grew_of h (h.1.need p) ⟨extends_need h.1 p, List.prefix_rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Atoms.later_same rfl⟩ ⟨rfl, rfl⟩ rfl
    (fun _ hs => .inl hs) fun _ g => g.need p, fun _ => id, fun _ => .inl⟩, rfl, need_refused c p⟩
include hm
theorem drawn_grew (u : Use) (family : Family) {ring : Ring} {count : Usize} (hr : RingOk ring)
    (h1 : n + room ring count.val + count.val + 1 ≤ m) : let r := drawn u family ring count false c
    Grew c r.2 m ∧ r.2.plan.lines = c.plan.lines ∧ r.2.plan.steps = c.plan.steps ∧ (u ≠ .Blind → u ≠ .Release → u ≠ .RunMask → u ≠ .RunBlind → NoBlind c → NoBlind r.2) ∧
      0 < r.2.plan.regions.val.length ∧
      (∃ op, Made c r.2 r.1 ⟨ring, count, 0#usize, knows c family, false, slotOf c ring, false, op⟩) ∧ Reads r.2.plan r.1.val u family ∧
      (r.2.refused = false ↔ c.refused = false ∧ (Admits c family ∧ (family = .All ∨ ¬ Binary ring ∧ unitOf ring ≠ .Large)) ∧ 0 < count.val) := by
  intro r
  have l := h.1.nodes_room
  have mk : Made c r.2 r.1 (drawnNode c u family ring count false) := Atoms.made_one h.1 rfl rfl
  refine ⟨grew_of h (h.1.drawn hm u family false hr (by omega) (by omega))
    ⟨extends_drawn h.1 u family ring count false, Atoms.prefix_snoc _ (by omega), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Atoms.later_same rfl⟩ ⟨rfl, rfl⟩ rfl
    (fun _ hs => .inl hs) fun ok g => g.drawn h.1 u family false hr (by omega) ok, rfl, rfl, fun a b c d => Atoms.noBlind_grown h.1 ?_ rfl, ?_,
    ⟨_, mk⟩, Atoms.reads_grown h.1 rfl mk.node, drawn_refused ..⟩
  · cases u <;> simp_all
  · rw [drawn_regions, Atoms.grown_val h.1, grown_length]; omega
theorem drawn_calm {u : Use} (hu : u ≠ .Blind) {family : Family} {ring : Ring} {count : Usize} (hf : family = .All ∨ PlainRing ring)
    (h1 : n + room ring count.val + count.val + 1 ≤ m) : Calm c (drawn u family ring count false c).2 := fun _ z =>
  ⟨z.1.drawn h.1 u family ring count false (by omega) (hf.imp id fun a => ⟨not_wide a, not_inner a⟩) (absurd · hu),
    Atoms.blinds_grown h.1 hu (drawn_regions ..) z.2⟩
theorem drawn_atom (u : Use) (family : Family) {ring : Ring} {count : Usize} (hr : PlainRing ring)
    (h1 : n + room ring count.val + count.val + 1 ≤ m) (hu : u ≠ .Blind := by nofun) : let r := drawn u family ring count false c
    Atom c r.2 m ∧ r.2.plan.lines = c.plan.lines ∧ r.2.plan.steps = c.plan.steps ∧ (u ≠ .Blind → u ≠ .Release → u ≠ .RunMask → u ≠ .RunBlind → NoBlind c → NoBlind r.2) ∧
      0 < r.2.plan.regions.val.length ∧
      (∃ op, Made c r.2 r.1 ⟨ring, count, 0#usize, knows c family, false, slotOf c ring, false, op⟩) ∧ Reads r.2.plan r.1.val u family ∧
      (r.2.refused = false ↔ c.refused = false ∧ Admits c family ∧ 0 < count.val) :=
  let ⟨a, b, d, e, f, g, i, j⟩ := drawn_grew h hm u family (.inl hr) h1
  ⟨⟨a, drawn_calm h hm hu (.inr hr) h1, fun _ => .inl⟩, b, d, e, f, g, i, j.trans (by simp [not_wide hr])⟩
theorem apart_grew (u : Use) {ring : Ring} {count slot : Usize} {copy : Option Usize} (hr : RingOk ring)
    (h1 : n + room ring count.val + count.val + 1 ≤ m) (hs : slot.val < c.plan.terms.slots.val)
    (hc : ∀ i ∈ copy, i.val < c.plan.regions.val.length) : let r := apart u ring count slot copy c
    Grew c r.2 m ∧ r.2.plan.lines = c.plan.lines ∧ r.2.plan.steps = c.plan.steps ∧
      (∃ op, Made c r.2 r.1 ⟨ring, count, 0#usize, 0#u32, false, slot, false, op⟩) ∧ Reads r.2.plan r.1.val u .All ∧
      (r.2.refused = false ↔ c.refused = false ∧ 0 < count.val) := by
  intro r
  have l := h.1.nodes_room
  have l' := h.1.regions_room
  have mk : Made c r.2 r.1 (apartNode c ring count slot) := Atoms.made_one h.1 rfl rfl
  have v := word_val (n := c.plan.regions.val.length) (by omega)
  have er : r.2.plan.regions.val = c.plan.regions.val ++ [apartRegion u ring count slot copy] := by
    rw [apart_regions, snoc_val _ (by omega)]
  have eg : region r.2.plan c.plan.regions.val.length = apartRegion u ring count slot copy := by rw [region, er, getElem!_snoc]
  refine ⟨grew_of h (h.1.apart hm u hr (by omega) (by omega) hs hc)
    ⟨extends_apart h.1 u ring count slot copy, Atoms.prefix_snoc _ (by omega), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Atoms.later_same rfl⟩ ⟨rfl, rfl⟩ rfl
    (fun _ hs => .inl hs) fun ok g => g.apart h.1 u copy hr (by omega) hs ok, rfl, rfl, ⟨_, mk⟩,
    ⟨_, _, by rw [mk.node]; rfl, by rw [v, er]; simp, by rw [v, eg]; rfl, by rw [v, eg]; rfl⟩, apart_refused ..⟩
theorem given_atom {count ready : Usize} (h1 : n + 1 ≤ m) (h2 : count.val ≤ m) (h3 : ready.val ≤ m) : let r := given .K count ready 0#u32 c
    Atom c r.2 m ∧ r.2.plan.lines = c.plan.lines ∧ r.2.plan.steps = c.plan.steps ∧ r.2.plan.regions = c.plan.regions ∧
      Made c r.2 r.1 ⟨.K, count, ready, 0#u32, false, c.slot, false, .Given⟩ ∧ (r.2.refused = false ↔ c.refused = false ∧ 0 < count.val) := by
  intro r
  have l := h.1.nodes_room
  have s := h.1.need (((0#u32 : U32).val = 0 ∨ Ring.K = .Bit) ∧ ¬ Inner .K)
  have e : r = addNode ⟨.K, count, ready, 0#u32, false, c.slot, false, .Given⟩ (need c (((0#u32 : U32).val = 0 ∨ Ring.K = .Bit) ∧ ¬ Inner .K)) := by
    show newNode .. = _
    rw [newNode_eq, slotOf_k]; rfl
  have mk : Made c r.2 r.1 ⟨.K, count, ready, 0#u32, false, c.slot, false, .Given⟩ := by rw [e]; exact Atoms.made_one h.1 rfl rfl
  have ok : r.2.refused = false ↔ c.refused = false ∧ 0 < count.val := by rw [e, addNode_refused, need_refused]; simp [Inner]
  have pl := ok_k
  refine ⟨?_, rfl, rfl, rfl, mk, ok⟩
  have nd := mk.node
  rw [e] at nd ok ⊢
  refine ⟨grew_of h (s.addNode hm _ h1 ⟨pl, h2, h3, h.1.slot, trivial⟩)
    ⟨(extends_need h.1 _).trans (extends_addNode s _), Atoms.prefix_snoc _ (by omega), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Atoms.later_same rfl⟩ ⟨rfl, rfl⟩
    rfl (fun _ hs => .inl hs) fun o g => (g.need _).addNode s _ (by simp) (by simp) ?_, fun _ z => ⟨Zoned.addNode s z.1 _, z.2⟩, fun _ => .inl⟩
  rw [addNode_fst, need_plan, word_val (by omega)] at nd
  unfold NodeOk
  rw [need_plan, nd]
  exact ⟨pl.up, (ok.1 o).2, by rw [Proof.cap_eq]; show count.val < _; omega, h.1.slot, trivial⟩
/-- An input or list of party j. -/
theorem listed_atom (j : Usize) {ring : Ring} {count round : Usize} (hr : PlainRing ring)
    (h1 : n + room ring count.val + count.val + 4 ≤ m) (h2 : round.val ≤ m) : let r := listed' j ring count round c
    Atom c r.2 m ∧ r.2.plan.lines = c.plan.lines ∧ (NoBlind c → NoBlind r.2) ∧
      Made c r.2 r.1 ⟨ring, count, round, one j, false, slotOf c ring, false, .Shown⟩ ∧
      (∃ a u, Placed c r.2 c.plan.steps.val.length { bare round (.Input j) ring count (one j) with mask := some a, «public» := some u, out := some r.1 } ∧
        a.val < r.2.plan.nodes.val.length ∧ (node r.2.plan a.val).known = one j) ∧
      (r.2.refused = false ↔ c.refused = false ∧ j.val < 32 ∧ c.plan.parties.preparers.val.testBit j.val ∧ 0 < count.val ∧ 0 < round.val) := by
  intro r
  have ok : r.2.refused = false ↔ c.refused = false ∧ j.val < 32 ∧ c.plan.parties.preparers.val.testBit j.val ∧ 0 < count.val ∧
      0 < round.val := by
    refine (masked_refused ..).trans ?_
    rw [Atoms.admits_known]
    exact ⟨fun ⟨a, ⟨⟨b, c⟩, _⟩, d, e, _⟩ => ⟨a, b, c, e, d⟩, fun ⟨a, b, c, d, e⟩ =>
      ⟨a, ⟨⟨b, c⟩, .inr (not_wide hr)⟩, e, d, Atoms.one_ne j, (Atoms.within_one b _).2 c⟩⟩
  have a1 := masked_grew (kind := .Input j) (U := one j) (known := one j) (family := .Known j 0#u32) h hm (.inl hr) (.inl hr) h1 h2
    fun o => .inl ⟨j, (ok.1 o).2.1, rfl, rfl, rfl⟩
  have v := word_val (n := c.plan.nodes.val.length) (by have := h.1.nodes_room; omega)
  have en := Atoms.masked_nodes_val h.1 (bare round (.Input j) ring count (one j)) (.Known j 0#u32) (one j)
  refine ⟨⟨a1.1, a1.2, fun s hs => (List.mem_append.1 (Atoms.masked_steps_val h.1 _ _ _ ▸ hs)).imp id fun o => by
      rw [List.mem_singleton.1 o]; exact hr⟩, masked_lines .., Atoms.noBlind_grown h.1 (.inr rfl) (masked_regions ..), Atoms.made_masked h.1 _ _ _,
    ⟨_, _, ⟨rfl, Atoms.masked_steps_val h.1 _ _ _⟩, ?_, ?_⟩, ok⟩
  · rw [v]; exact lt_of_lt_of_eq (by simp) (congrArg List.length en).symm
  · rw [v, node]
    exact (congrArg (fun l => (l[c.plan.nodes.val.length]!).known) en).trans (by rw [getElem!_snoc_lt _ (by simp), getElem!_snoc])
/-- A level of the check. -/
theorem level_grew {ring : Ring} {count round : Usize} (U : U32) (hr : CheckRing ring)
    (h1 : n + room ring count.val + count.val + 4 ≤ m) (h2 : round.val ≤ m) : let r := masked (bare round .Kept ring count U) .All 0#u32 c
    (Grew c r.2 m ∧ Calm c r.2) ∧ r.2.plan.lines = c.plan.lines ∧
      (∃ a u, Placed c r.2 c.plan.steps.val.length { bare round .Kept ring count U with mask := some a, «public» := some u, out := some r.1 }) ∧
      (r.2.refused = false ↔ c.refused = false ∧ 0 < count.val ∧ 0 < round.val ∧ U.val ≠ 0 ∧ Within U c.plan.parties.preparers) := by
  intro r
  have a1 := masked_grew (kind := .Kept) (U := U) (known := 0#u32) (family := .All) h hm hr.ok (hr.whole.imp id fun a => ⟨rfl, a, rfl⟩) h1 h2
    fun _ => .inr ⟨rfl, hr.ne_bit, rfl⟩
  refine ⟨a1, masked_lines .., ⟨_, _, rfl, Atoms.masked_steps_val h.1 _ _ _⟩, (masked_refused ..).trans ?_⟩
  exact ⟨fun ⟨a, _, b, c, d⟩ => ⟨a, c, b, d⟩, fun ⟨a, c, b, d⟩ => ⟨a, ⟨trivial, .inl rfl⟩, b, c, d⟩⟩
/-- A note of party j, or an opening whose points the engine hands in. -/
theorem told_grew {kind : Kind} {ring : Ring} {count round : Usize} {U : U32}
    (hk : (∃ j : Usize, j.val < 32 ∧ kind = .Note j ∧ ring = .Residue ∧ U = one j) ∨ kind = .Open ∧ CheckRing ring)
    (h1 : n + count.val + 2 ≤ m) (h2 : round.val ≤ m) : let r := told (bare round kind ring count U) c
    Grew c r.2 m ∧ r.2.plan.lines = c.plan.lines ∧ r.2.plan.regions = c.plan.regions ∧ r.2.plan.nodes = c.plan.nodes ∧
      Placed c r.2 r.1.1.val { bare round kind ring count U with «public» := some r.1.2 } ∧
      (r.2.refused = false ↔ c.refused = false ∧ 0 < count.val ∧ 0 < round.val ∧ U.val ≠ 0 ∧ Within U c.plan.parties.preparers) := by
  intro r
  have l := h.1.steps_room
  have pl : RingOk ring := hk.elim (fun ⟨_, _, _, a, _⟩ => a ▸ ok_res) (·.2.ok)
  have pl' : PlainRing ring ∨ Plainly c (bare round kind ring count U) :=
    hk.imp (fun ⟨_, _, _, a, _⟩ => a ▸ .inr (.inl rfl)) fun a => plainly_whole h.1 _ (.inr a.1) _ _ pl a.2.whole
  have es : r.2.plan.steps.val = c.plan.steps.val ++ [{ bare round kind ring count U with «public» := some r.1.2 }] := by
    rw [told_steps, snoc_val _ (by omega)]; rfl
  refine ⟨grew_of h (h.1.told hm _ pl h1 ⟨h2, rfl, vec_nil, vec_nil, rfl⟩) (Atoms.grown_told h.1 ⟨rfl, rfl, rfl⟩) ⟨rfl, rfl⟩ rfl (fun s hs => ?_)
    fun ok g => Atoms.core_told h.1 hm g pl ⟨by omega, by show count.val ≤ m; omega, h2⟩ rfl
      (Atoms.fits_told h.1 pl' (by rw [Proof.cap_eq]; show count.val < _; omega) ok
        ⟨h.1.slots_some, rfl, rfl, vec_nil, vec_nil, rfl, rfl, rfl, rfl⟩ (by simp [bare]) ?_),
    rfl, rfl, rfl, ⟨word_val (n := c.plan.steps.val.length) (by omega), es⟩, (told_refused ..).trans ?_⟩
  · rw [es, List.mem_append, List.mem_singleton] at hs
    exact hs.imp id fun e => by rw [e]; rfl
  · exact hk.imp (fun ⟨j, a, b, c, d⟩ => ⟨j, a, b, c, d, rfl⟩) fun ⟨a, b⟩ => ⟨a, b.ne_bit⟩
  · exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, c, b, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, c, b, d⟩⟩
theorem told_atom {kind : Kind} {ring : Ring} {count round : Usize} {U : U32}
    (hk : (∃ j : Usize, j.val < 32 ∧ kind = .Note j ∧ ring = .Residue ∧ U = one j) ∨ kind = .Open ∧ (ring = .K ∨ ring = .F))
    (h1 : n + count.val + 2 ≤ m) (h2 : round.val ≤ m) : let r := told (bare round kind ring count U) c
    Atom c r.2 m ∧ r.2.plan.lines = c.plan.lines ∧ r.2.plan.regions = c.plan.regions ∧ r.2.plan.nodes = c.plan.nodes ∧
      Placed c r.2 r.1.1.val { bare round kind ring count U with «public» := some r.1.2 } ∧
      (r.2.refused = false ↔ c.refused = false ∧ 0 < count.val ∧ 0 < round.val ∧ U.val ≠ 0 ∧ Within U c.plan.parties.preparers) :=
  let ⟨a, b, d, e, f, g⟩ := told_grew h hm (hk.imp id fun x => ⟨x.1, x.2.imp id .inl⟩) h1 h2
  ⟨⟨a, .of_eq rfl rfl, fun s hs => (List.mem_append.1 (f.2 ▸ hs)).imp id fun o => by
    rw [List.mem_singleton.1 o]; exact .inr (hk.elim (fun ⟨_, _, _, x, _⟩ => .inl x) fun x => .inr x.2)⟩, b, d, e, f, g⟩
theorem line_atom {ring : Ring} {count : Usize} {f : Form} (w : Option Wire) {slot : Option Usize} (rule : ℕ)
    (h1 : n + (count.val + 1) * (f.products.val.length + 1) ≤ m) (hl : PlainRing ring ∧ f.star = none ∧ formWires f ≠ [] ∧
      (∀ w ∈ formWires f, w < c.plan.nodes.val.length) ∧ ∀ s ∈ slot, s.val < c.plan.terms.slots.val)
    (hL : c.refused = false → LineFits (addLine ring count f w none slot rule c) ⟨ring, count, f, w, none, slot, ruled rule, none, vec [], 0#usize⟩) :
    let r := addLine ring count f w none slot rule c
    Atom c r m ∧ r.plan.steps = c.plan.steps ∧ r.plan.regions = c.plan.regions ∧ r.plan.nodes = c.plan.nodes ∧ r.refused = c.refused ∧
      r.plan.lines.val = c.plan.lines.val ++ [⟨ring, count, f, w, none, slot, ruled rule, none, vec [], 0#usize⟩] := by
  intro r
  have l := h.1.lines_room
  have el : r.plan.lines.val = c.plan.lines.val ++ [⟨ring, count, f, w, none, slot, ruled rule, none, vec [], 0#usize⟩] := by
    rw [addLine_lines, snoc_val _ (by omega)]; rfl
  have e := extends_addLine h.1 ring count f w none slot rule
  exact ⟨⟨⟨⟨h.1.addLine hm w none rule h1 ⟨.inl hl.1, hl.2⟩, fun ok => ⟨(h.2 ok).1.addLine h.1 ring count f w none slot rule,
    Atoms.rest_line h.1 e (h.2 ok).2 el rfl rfl (fun _ hs => .inl hs) (hL ok)⟩⟩,
    ⟨e, List.prefix_rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Atoms.later_same rfl⟩, rfl, rfl⟩, .of_eq rfl rfl, fun _ => .inl⟩, rfl, rfl, rfl, rfl, el⟩
/-- The opening of one fresh value of K. -/
theorem opened_atom {after : ℕ} {w : Wire} {k : U32} {op : Op} (U : U32) (hw : Has c w.val)
    (hn : node c.plan w.val = ⟨.K, 1#usize, 0#usize, k, false, c.slot, false, op⟩) (hs : c.slot.val = 0) (h1 : n + 5 ≤ m) (h2 : after + 1 ≤ m) :
    let r := opened ⟨vec [], some w, none⟩ U (word after) 8 c
    Atom c r.2 m ∧ r.2.plan.regions = c.plan.regions ∧ IsPlace r.2.plan r.1.1.val .Open .K 1 ∧ (step r.2.plan r.1.1.val).round.val = after + 1 := by
  have pl := ok_k
  have l1 := h.1.steps_room
  have l2 := h.1.publics_room
  have l3 := h.1.lines_room
  generalize ef : (⟨vec [], some w, none⟩ : Form) = f
  have fw : formWires f = [w.val] := by simp [formWires, ← ef]
  have fp : f.products.val = [] := by rw [← ef]; exact vec_nil
  have fs : f.star = none := by rw [← ef]
  have fr : reads f = [w.val] := (reads_none fs).trans fw
  have hd : head c f = ⟨.K, 1#usize, 0#usize, k, false, c.slot, false, op⟩ := by rw [head, fw]; exact hn
  have rd : readyOf c f = 0 := by rw [readyOf, fr]; simp [most, hn]
  have es : sends c .Open f U (word after) = { bare (word (after + 1)) .Open .K 1#usize U with form := some f, slot := c.slot } := by
    simp only [sends, hd, rd, word_val (n := after) (by omega)]
    simp [bare, Binary]
  have v := word_val (n := after + 1) (by omega)
  have u := word_val (n := c.plan.publics.val.length) (by omega)
  have p := word_val (n := c.plan.steps.val.length) (by omega)
  simp only [opened]
  generalize sends c .Open f U (word after) = s at es ⊢
  have et := es.symm
  have s1 : s.ring = .K := by rw [← et]; rfl
  have s2 : s.count = 1#usize := by rw [← et]; rfl
  have s3 : s.slot = c.slot := by rw [← et]
  have s4 : s.round.val = after + 1 := by rw [← et]; exact v
  have s5 : s.dot = none ∧ s.inner = none ∧ s.parts.val = [] ∧ s.also.val = [] ∧ s.mask = none ∧ s.out = none ∧ s.packed = none ∧
      s.voids = none := by rw [← et]; exact ⟨rfl, rfl, vec_nil, vec_nil, rfl, rfl, rfl, rfl⟩
  have s6 : s.kind = .Open := by rw [← et]; rfl
  have s7 : s.form = some f := by rw [← et]
  generalize Sendable c .Open f U (word after) = p'
  have sd : Sound (need c p') n := h.1.need _
  have st : Sound (told s (need c p')).2 (max (n + 3) (after + 1)) :=
    sd.told (by omega) s (s1 ▸ pl) (by rw [s2]; simp) ⟨by omega, s5.1, s5.2.2.1, s5.2.2.2.1, s5.2.2.2.2.1⟩
  have g1 : Grown c (told s (need c p')).2 :=
    (need_atom h p').1.grown.trans (Atoms.grown_told sd ⟨s5.2.2.2.2.1, s5.2.2.2.2.2.1, s5.2.2.2.2.2.2.2⟩)
  have g2 := extends_addLine st s.ring s.count f none (some (told s (need c p')).1.2) (some s.slot) 8
  have steps : (told s (need c p')).2.plan.steps.val = c.plan.steps.val ++ [{ s with «public» := some (word c.plan.publics.val.length) }] := by
    rw [told_steps, need_plan, snoc_val _ (by omega)]
  have last : step (told s (need c p')).2.plan c.plan.steps.val.length = { s with «public» := some (word c.plan.publics.val.length) } := by
    rw [step, steps, getElem!_snoc]
  have form : FormOk c.plan f .K 1 := by
    refine ⟨by simp [fs], by rw [fp, Proof.cap_eq]; simp, fun x hx => ?_⟩
    rw [fw, List.mem_singleton] at hx
    rw [hx]
    exact ⟨hw.1, congrArg Node.ring hn, congrArg (·.count.val) hn⟩
  have e := g1.ext.trans g2
  refine ⟨⟨⟨⟨?_, fun ok => ?_⟩, ⟨e, List.prefix_rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, g1.later⟩, rfl, rfl⟩, .of_eq rfl rfl,
    fun t ht => (List.mem_append.1 (steps ▸ ht)).imp id fun o => by rw [List.mem_singleton.1 o]; simp [s1, PlainRing]⟩, rfl, ?_, ?_⟩
  · have sl : Sound (addLine s.ring s.count f none (some (word c.plan.publics.val.length)) (some s.slot) 8 (need c p')) (n + 2) :=
      sd.addLine (by omega) none _ 8 (by rw [s2, fp]; simp) ⟨s1 ▸ pl, fs, by simp [fw], by simpa [fw] using hw.1, by
        rintro _ ⟨rfl⟩; rw [s3]; exact h.1.slot⟩
    exact sl.told hm s (s1 ▸ pl) (by rw [s2]; simpa using h1) ⟨by omega, s5.1, s5.2.2.1, s5.2.2.2.1, s5.2.2.2.2.1⟩
  · have a := h.2 (e.refused ok)
    refine ⟨(Atoms.core_told sd (m := max (n + 3) (after + 1)) (by omega) (a.1.need _) (s1 ▸ pl) ⟨by omega, by rw [s2]; simp, by omega⟩ s5.2.2.2.2.1
      (Atoms.fits_told sd (.inl (by simp [s1, PlainRing])) (by rw [s2, Proof.cap_eq]; simp) ok ⟨by rw [s3]; exact h.1.slot, s5⟩ ?_ (.inr ⟨s6, by simp [s1]⟩))).addLine st ..,
      Atoms.rest_line (L := lineOf s.ring s.count f none (some (word c.plan.publics.val.length)) (some s.slot) 8) h.1 e a.2
        (by rw [addLine_lines, told_lines, need_plan, snoc_val _ (by omega)]; rfl) rfl rfl (fun t ht => ?_) ⟨fun x hx => ?_, ?_⟩⟩
    · rintro _ hf
      rw [Option.mem_def, s7, Option.some.injEq] at hf
      subst hf
      rw [s1, s2, s4]
      exact ⟨form, by simp [fw], by simp [fr, hn]⟩
    · rw [addLine_steps, steps, List.mem_append, List.mem_singleton] at ht
      exact ht.imp id fun e => by rw [e]; exact ⟨s7, rfl, rfl, rfl, .inr ⟨s6, rfl, rfl⟩⟩
    · simp only [lineOf, fr, Option.toList_none, List.map_nil, List.append_nil, List.mem_singleton] at hx
      exact e.has _ (hx ▸ hw)
    · simp only [lineOf, s1, s2, s3]
      refine ⟨fun _ => hs, form, by simp, ?_⟩
      rintro _ ⟨rfl⟩
      have ep : (told s (need c p')).2.plan.publics.val = c.plan.publics.val ++ [⟨s.ring, s.count, s.round, false⟩] := by
        rw [told_publics, need_plan, snoc_val _ (by omega)]
      have su : shown (told s (need c p')).2.plan c.plan.publics.val.length = ⟨s.ring, s.count, s.round, false⟩ := by
        rw [shown, ep, getElem!_snoc]
      rw [u]
      refine ⟨⟨show _ < (told s (need c p')).2.plan.publics.val.length by rw [ep]; simp, (congrArg Shown.ring su).trans s1,
        (congrArg (·.count.val) su).trans (congrArg (·.val) s2), not_given su⟩, { s with «public» := some (word c.plan.publics.val.length) }, ?_, s6, rfl⟩
      show _ ∈ (told s (need c p')).2.plan.steps.val
      rw [steps]; simp
  · rw [told_fst, need_plan, p]
    exact ⟨show _ < (told s (need c p')).2.plan.steps.val.length by rw [steps]; simp, (congrArg Step.kind last).trans s6,
      (congrArg Step.ring last).trans s1, (congrArg (·.count.val) last).trans (congrArg (·.val) s2)⟩
  · rw [told_fst, need_plan, p]
    exact (congrArg (·.round.val) last).trans s4
/-- A coin of the link. -/
theorem coin_atom {after : ℕ} (hs : c.slot.val = 0) (h1 : n + 16 ≤ m) (h2 : after + 1 ≤ m) : let r := coin after c
    Atom c r.2 m ∧ (NoBlind c → NoBlind r.2) ∧ IsPlace r.2.plan r.1.val .Open .K 1 ∧ (step r.2.plan r.1.val).round.val = after + 1 := by
  have pl : PlainRing .K := by simp [PlainRing]
  unfold coin
  rw [source_plain pl]
  obtain ⟨a1, -, -, a4, -, ⟨op, a5⟩, -, -⟩ := drawn_atom (m := n + 6) h (by omega) .Source .All (count := 1#usize) pl (by simp [room])
  obtain ⟨b1, b2, b3, b4⟩ := opened_atom a1.inv hm c.plan.parties.narrow a5.has (a5.node.trans (by rw [slotOf_k]; rfl)) hs (by omega) h2
  exact ⟨a1.trans b1, fun nb G hG => a4 (by simp) (by simp) (by simp) (by simp) nb G (b2 ▸ hG), b3, b4⟩

end Refine.SeedEngine.Batch.Build

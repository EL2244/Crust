import Refine.SeedEngine.Proof.Program.Zones
import Refine.SeedEngine.Statement.Checks
import Refine.SeedEngine.Proof.Program.Turns
import Refine.SeedEngine.Statement.Parts
/-! # The steps of finish: what they keep -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- Sound, and the rules as long as the program is not refused. -/
def Inv (c : Program) (n : ℕ) : Prop := Sound c n ∧ (c.refused = false → Core c ∧ Rest c)
def NoBlind (c : Program) : Prop := ∀ G ∈ c.plan.regions.val, G.stream = .Source ∨ G.stream = .Mask
/-- c' only appends to c. -/
structure Grown (c c' : Program) : Prop where
  ext : Extends c c'
  nodes : c.plan.nodes.val <+: c'.plan.nodes.val
  same : c'.plan.ties = c.plan.ties ∧ c'.plan.numbers = c.plan.numbers ∧ c'.plan.factors = c.plan.factors ∧
    c'.plan.factors_ready = c.plan.factors_ready ∧ c'.plan.own_wires = c.plan.own_wires ∧ c'.plan.weighed = c.plan.weighed ∧ c'.slot = c.slot
  later : ∀ s ∈ c'.plan.steps.val.drop c.plan.steps.val.length, (∀ w ∈ s.mask.toList ++ s.out.toList, c.plan.nodes.val.length ≤ w.val) ∧
    ∀ u ∈ s.public.toList ++ s.voids.toList, c.plan.publics.val.length ≤ u.val
/-- The link and the check stay. -/
def Still (c c' : Program) : Prop := c'.plan.link = c.plan.link ∧ c'.plan.folds = c.plan.folds
/-- The rules on regions, where only units in S have regions of blinds. -/
def Zones (S : program.Unit → Prop) (c : Program) : Prop := Zoned c.plan ∧ ∀ G ∈ c.plan.regions.val, G.stream = .Blind → S G.unit
def Calm (c c' : Program) : Prop := ∀ S, Zones S c → Zones S c'
/-- What each part of the link and of the check gives: the invariant, growth, and link and folds stay. Atom adds what a part of the link gives. -/
structure Grew (c c' : Program) (m : ℕ) : Prop where
  inv : Inv c' m
  grown : Grown c c'
  still : Still c c'
structure Atom (c c' : Program) (m : ℕ) : Prop extends Grew c c' m where
  calm : Calm c c'
  plain : ∀ s ∈ c'.plan.steps.val, s ∈ c.plan.steps.val ∨ PlainRing s.ring

variable {c c' c'' : Program} {n m k : ℕ}
theorem Inv.mono (h : Inv c n) (hm : n ≤ m) (hs : m < 2 ^ 32 - 2 ^ 20) : Inv c m := ⟨h.1.mono hm hs, h.2⟩
theorem Built.inv (h : Built c n) : Inv c n := ⟨h.sound, fun ok => ⟨h.core ok, h.rest ok⟩⟩
theorem Grown.refl (c : Program) : Grown c c := ⟨.refl c, List.prefix_rfl, by simp, by simp⟩
theorem Grown.trans (h : Grown c c') (h' : Grown c' c'') : Grown c c'' := by
  refine ⟨h.ext.trans h'.ext, h.nodes.trans h'.nodes, ?_, fun s hs => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.same
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h'.same
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7⟩
  · obtain ⟨t, ht⟩ := h'.ext.lists.1
    have l1 := h.ext.lists.1.length_le
    have l2 := h.nodes.length_le
    have l3 := h.ext.lists.2.1.length_le
    rw [← ht, List.drop_append_of_le_length l1, List.mem_append] at hs
    rcases hs with hs | hs
    · exact h.later s hs
    · have := h'.later s (by rw [← ht]; simpa using hs)
      exact ⟨fun w hw => l2.trans (this.1 w hw), fun u hu => l3.trans (this.2 u hu)⟩
theorem Grown.node (h : Grown c c') {w : ℕ} (hw : w < c.plan.nodes.val.length) : node c'.plan w = node c.plan w := by
  obtain ⟨t, ht⟩ := h.nodes
  simp [Batch.node, ← ht, List.getElem?_append_left hw]
theorem Grew.refl (h : Inv c n) : Grew c c n := ⟨h, .refl c, rfl, rfl⟩
theorem Grew.trans (h : Grew c c' n) (h' : Grew c' c'' m) : Grew c c'' m :=
  ⟨h'.inv, h.grown.trans h'.grown, h'.still.1.trans h.still.1, h'.still.2.trans h.still.2⟩
theorem Grew.mono (h : Grew c c' n) (hm : n ≤ m) (hs : m < 2 ^ 32 - 2 ^ 20) : Grew c c' m := ⟨h.inv.mono hm hs, h.grown, h.still⟩
theorem Grew.ok (h : Grew c c' n) (ok : c'.refused = false) : c.refused = false := h.grown.ext.refused ok
theorem Calm.trans (h : Calm c c') (h' : Calm c' c'') : Calm c c'' := fun S z => h' S (h S z)
theorem Calm.of_eq (e1 : c'.plan.nodes = c.plan.nodes) (e2 : c'.plan.regions = c.plan.regions) : Calm c c' :=
  fun _ z => ⟨z.1.of_eq e1 e2, e2 ▸ z.2⟩
theorem Zones.mono {S T} (z : Zones S c) (h : ∀ u, S u → T u) : Zones T c := ⟨z.1, fun G a b => h _ (z.2 G a b)⟩
theorem Atom.refl (h : Inv c n) : Atom c c n := ⟨.refl h, fun _ => id, fun _ => .inl⟩
theorem Atom.trans (h : Atom c c' n) (h' : Atom c' c'' m) : Atom c c'' m := 
  ⟨h.toGrew.trans h'.toGrew, h.calm.trans h'.calm, fun s hs => (h'.plain s hs).elim (h.plain s) .inr⟩
theorem Atom.mono (h : Atom c c' n) (hm : n ≤ m) (hs : m < 2 ^ 32 - 2 ^ 20) : Atom c c' m := ⟨h.toGrew.mono hm hs, h.calm, h.plain⟩
theorem Atom.ok (h : Atom c c' n) (ok : c'.refused = false) : c.refused = false := h.grown.ext.refused ok

/-- Wire w stands after round r and stays. -/
def Stays (c : Program) (w r : ℕ) : Prop := Has c w ∧ (node c.plan w).ready.val ≤ r ∧
  ∀ G a, (node c.plan w).op = .Drawn G a ∨ (node c.plan w).op = .Second G a →
    (region c.plan G.val).stream = .Source ∨ (region c.plan G.val).stream = .Mask
theorem Core.inside (g : Core c) {w : ℕ} (hw : w < c.plan.nodes.val.length) {G a}
    (e : (node c.plan w).op = .Drawn G a ∨ (node c.plan w).op = .Second G a) : G.val < c.plan.regions.val.length := by
  have := (g.nodes w hw).2.2.2.2
  rcases e with e | e <;> rw [e] at this <;> exact this.1
theorem From.mono (g : Core c) (e : Grown c c') {w u} (hw : w < c.plan.nodes.val.length) (h : From c.plan w u) : From c'.plan w u := by
  obtain ⟨G, a, h1, h2⟩ := h
  have := (g.nodes w hw).2.2.2.2
  rw [h1] at this
  exact ⟨G, a, by rw [e.node hw, h1], ((e.ext.regions.2 _ this.1).1).trans h2⟩
theorem Stays.mono (g : Core c) (e : Grown c c') {w r} (h : Stays c w r) : Stays c' w r := by
  refine ⟨e.ext.has w h.1, by rw [e.node h.1.1]; exact h.2.1, fun G a hG => ?_⟩
  rw [e.node h.1.1] at hG
  rw [(e.ext.regions.2 _ (g.inside h.1.1 hG)).1]
  exact h.2.2 G a hG
theorem Stays.le {w r r'} (h : Stays c w r) (hr : r ≤ r') : Stays c w r' := ⟨h.1, h.2.1.trans hr, h.2.2⟩
theorem Stays.of (g : Core c) (nb : NoBlind c) {w r} (h : Has c w) (hr : (node c.plan w).ready.val ≤ r) : Stays c w r := by
  exact ⟨h, hr, fun G a hG => nb _ (get_mem (g.inside h.1 hG))⟩

end Refine.SeedEngine.Batch.Build

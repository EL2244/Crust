import Refine.MoulinUnaided.Proof.Program.NoiseDefs
import Refine.MoulinBlock.Proof.Program.Bits
import Refine.MoulinBlock.Proof.Program.Sites
/-! # What the noise of an attempt holds -/
noncomputable section
namespace Refine.MoulinBlock.Prog
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout
open _root_.Block.Joined (Tn Coord)

variable (V : View) (R : Run) (p : program.Program)
/-- The gadget of attempt a: with its pairs if paired, the comparisons cs before round r, and level joins. If rw, pairs
and sets do not wait, and if rc, the comparisons do not. -/
structure NoiseIs (N : gadgets.Noise) (a : ℕ) (paired : Bool) (cs : List Cmp) (r level : ℕ) (rw rc : Prop) (ls : List Lab) : Prop where
  numbers : N.numbers.val.length = 14 ∧ ∀ u < 14, let w := N.numbers.val[u]!
    Means V R p w (2 * (numOf a u).g) (bitOf V (numOf a u)) ∧ Rdys p w ∧ InRow w
  low : Means V R p N.low_bits 124 (fun j => V.bit (.nb (tn a) (.ofNat _ j))) ∧ Rdys p N.low_bits
  pairs : N.pairs.val.length = (if paired then 14 else 0) ∧ ∀ u < N.pairs.val.length, let w := N.pairs.val[u]!
    Means V R p w (numOf a u).g (pairOf V (numOf a u)) ∧ (rw → Rdys p w)
  masks : MasksAt V p N.masks 1165 (tryAt (tn a) + 764) (if paired then taken r level else 0)
  cmps : CmpsAre V R p N.comparisons cs r rc
  sets : N.sets.val.length = 256 ∧ ∀ c : Fin 2, ∀ x < 128, Filled level x → let w := N.sets.val[128 * c.val + x]!
    IsL V R p w (V.sets (tn a) c 2 (setOf x)) ∧ (rw → Rdy p w.val)
  range : Lab.good (.try (tn a) 0) ∈ ls → Lab.good (.try (tn a) 1) ∈ ls ∧ N.in_range.first.val = spotOf V ls (.good (.try (tn a) 0)) ∧
    N.in_range.first.val + 1 = spotOf V ls (.good (.try (tn a) 1))
variable {V R p} {p' : program.Program} {ls ms : List Lab} {h c a b r level stage : ℕ} {paired : Bool} {cs : List Cmp}
  {rw rc rdy : Prop} {N : gadgets.Noise}
theorem NoiseIs.mono (n : NoiseIs V R p N a paired cs r level rw rc ls) (l : Later R p p') :
    NoiseIs V R p' N a paired cs r level rw rc ls where
  numbers := ⟨n.numbers.1, fun u hu => let x := n.numbers.2 u hu; ⟨x.1.mono l, x.2.1.mono x.1.valid l, x.2.2⟩⟩
  low := ⟨n.low.1.mono l, n.low.2.mono n.low.1.valid l⟩
  pairs := ⟨n.pairs.1, fun u hu => let x := n.pairs.2 u hu; ⟨x.1.mono l, fun w => (x.2 w).mono x.1.valid l⟩⟩
  masks := n.masks.mono l
  cmps := n.cmps.mono l
  sets := ⟨n.sets.1, fun c x hx f => let y := n.sets.2 c x hx f; ⟨y.1.mono l, fun w => l.rdy _ y.1.1 (y.2 w)⟩⟩
  range := n.range
theorem NoiseIs.more (n : NoiseIs V R p N a paired cs r level rw rc ls) (hm : Lab.good (.try (tn a) 0) ∉ ms) :
    NoiseIs V R p N a paired cs r level rw rc (ls ++ ms) := by
  refine { n with range := fun hl => ?_ }
  have h0 : Lab.good (.try (tn a) 0) ∈ ls := (List.mem_append.1 hl).resolve_right hm
  obtain ⟨h1, e0, e1⟩ := n.range h0
  exact ⟨List.mem_append_left _ h1, by rw [e0, spotOf, spotOf, List.idxOf_append_of_mem h0],
    by rw [e1, spotOf, spotOf, List.idxOf_append_of_mem h1]⟩
theorem NoiseIs.ready (n : NoiseIs V R p N a paired cs r level rw rc ls) (w : p.waiting.val = []) :
    NoiseIs V R p N a paired cs r level True True ls :=
  { n with
    pairs := ⟨n.pairs.1, fun u hu => ⟨(n.pairs.2 u hu).1, fun _ _ _ => rdy_of_none w _⟩⟩
    cmps := n.cmps.ready w
    sets := ⟨n.sets.1, fun c x hx f => ⟨(n.sets.2 c x hx f).1, fun _ => rdy_of_none w _⟩⟩ }
/-! ## Steps that open nothing -/
section Tools
variable {p'' : program.Program} {d d' : ℕ}
theorem Go.stays (g : Go V R p p' ls [] h c d) : St V R p' ls h (c + d) := by simpa using g.st
theorem Go.then0 (g : Go V R p p' ls [] h c d) (g' : Go V R p' p'' ls ms h (c + d) d') : Go V R p p'' ls ms h c (d + d') :=
  ⟨g.later.trans g'.later, by simpa only [Nat.add_assoc] using g'.st⟩
theorem Go.and0 (g : Go V R p p' ls ms h c d) (g' : Go V R p' p'' (ls ++ ms) [] h (c + d) d') :
    Go V R p p'' ls ms h c (d + d') := by simpa using g.trans g'
theorem St.listed (s : St V R p ls h c) (l : Listed R p p' d) : Go V R p p' ls [] h c d := s.quiet l.quiet

end Tools
end Refine.MoulinBlock.Prog

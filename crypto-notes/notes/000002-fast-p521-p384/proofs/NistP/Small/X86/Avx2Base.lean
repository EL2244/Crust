import NistP.Small.X86.Sound
import NistP.Kernel.All
import NistP.Small.Words.Avx2
/-! # The fields avx2384 and avx2521 -/
namespace NistP.Small.X86
variable [Routines]
open Isa NistP.Arith NistP.Word Isa.Word Isa.Sym
variable {G : Calls} {R : P521.S}

def noCalls : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
/-- Part of the statements. -/
def formatAvx2521 : Format params521.p := Avx2.format521 id

theorem sides {m a b c d a' b' c' d' f g} (h : Lanes.Refines m a b c d f g) (e : (a, b, c, d) = (a', b', c', d')) : Lanes.Refines m a' b' c' d' f g := by
  cases e; exact h
theorem identity {m a b c d f g} (h : Lanes.Refines m a b c d f g) (l : c.elems.length = 1) (e : ∀ a, g [a] = [a]) : Lanes.Refines m a b c d f id := fun x hx => by
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 ((c.length_res m (Lanes.pick a x)).trans l)
  have := h x hx
  rwa [hz, e, ← hz] at this
theorem none_of {q} {X : Format q} {D f k l} (e : l = []) : Means X D f k l := e ▸ fun _ _ => nofun

macro "one " s:ident : tactic => `(tactic| (intro a; obtain ⟨_, h, e⟩ := $s a; exact h ▸ e))
macro "two " s:ident : tactic => `(tactic| (intro a b; obtain ⟨_, h, e⟩ := $s a b; exact h ▸ e))
macro "chain " s:ident " in " p:term : tactic => `(tactic| (
  have t := @$s (ZMod $p) _
  simp only [exists_eq_left] at t
  rintro (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩) l r <;> first | exact t .. | simp at l))

theorem flat (f : Fn) (h : callsBelow 0 f.body) (x) : f.eval G x = f.eval noCalls x := (eval_congr h nofun x).1

theorem zeros_lane {C : Curve} {R : C.S} {Y dg cs c e x y} (n : cs.all (· != 200)) (h : (Avx2.lane Y cs c e).Holds (Avx2.formatOf Y C.p dg) (ideal C R) x y) :
    (Avx2.lane Y cs c e).zeros.Forall (Lane.Holds (Avx2.formatOf Y C.p dg) (ideal C R) x y) := zeros rfl (fun k pos hm => by
  simp only [Avx2.lane, List.mem_map, Arg.elem.injEq] at hm
  obtain ⟨a, ha, rfl, rfl⟩ := hm
  simpa using Avx2.zero (bne_iff_ne.1 (List.all_eq_true.1 n _ (List.fst_mem_of_mem_zipIdx ha)))) h

theorem sound_of {C : Curve} {R : C.S} {Y dg F t} (a : F.avx2) (n : F.ifma = false) (L : F.limbs = Y.planes)
    (h : ∀ G, Gives G (F.fns C.p C.n t) → ∀ i, Means (Avx2.formatOf Y C.p dg) (ideal C R) (G.fn i) (F.width i) (F.baseLanes C.p C.n t i)) :
    Sound C R (Avx2.formatOf Y C.p dg) F t := fun G g j tr f r ht e => by
  simp only [Field.test, Field.halves, a, L, Bool.true_or, if_true] at e
  by_cases c : ∃ l, j = .look l
  · obtain ⟨l, rfl⟩ := c
    simp only [splitTest] at e
    split at e <;> cases e
    refine ⟨fun x L hL => ?_, fun _ => rfl⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hL
    exact Avx2.look (List.all_eq_true.1 ‹_› s hs) x
  · exact Judge.test_core (T := F.scans) j (fun l e => absurd ⟨l, e⟩ c) (h G g) tr f r ht (by cases j <;> first | exact e | exact absurd ⟨_, rfl⟩ c | simp [n] at e)

end NistP.Small.X86

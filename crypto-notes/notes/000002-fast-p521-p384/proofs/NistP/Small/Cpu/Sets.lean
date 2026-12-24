import NistP.Small.Cpu.Main
import NistP.Small.Text.Chosen
/-! # The set of routines that curve.c chooses -/
namespace NistP.Small.Cpu
open Isa NistP.Edge NistP.Edge.Sym NistP.SmallBase.Words NistP.Small.Text
set_option maxRecDepth 100000

def setting (field : ℕ) : Sum := ⟨"curve.c:choose_set", [.num field, .word], [], false, true, 0, none⟩
def valued (cases : List Sets) (w : Way) : Bool :=
  w.π.length ≤ w.outs.length && cases.all (·.ok w.π { w.fn with outs := w.outs.take w.π.length ++ .c 0 :: w.outs.drop w.π.length })

theorem returns {P u cases} (c : Walks P rules [] u (fans 0 0 (fun _ => true) (valued cases))) : Acts P u fun x y => ∀ k ∈ cases, k.Holds x (0 :: y) := acts_ways c fun w h x along k hk => by
  rw [valued, Bool.and_eq_true, decide_eq_true_eq] at h
  have e : Fn.eval none' { w.fn with outs := w.outs.take w.π.length ++ .c 0 :: w.outs.drop w.π.length } x = (w.fn.eval none' x).take w.π.length ++ 0 :: (w.fn.eval none' x).drop w.π.length := by
    simp [Fn.eval, Way.fn, Fn.nodes, Atom.eval]
  have l : ((w.fn.eval none' x).take w.π.length).length = w.π.length := by simpa [Fn.eval, Way.fn] using h.1
  have := Sets.sound (List.all_eq_true.1 h.2 k hk) (x := x) (fun z m => along z (by
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨p, q⟩ := List.getElem?_zip_eq_some.1 hn
    have lt := (List.getElem?_eq_some_iff.1 q).1
    rw [e, List.getElem?_append_left (lt.trans_eq l.symm), List.getElem?_take_of_lt lt] at p
    exact List.mem_iff_getElem?.2 ⟨n, List.getElem?_zip_eq_some.2 ⟨p, q⟩⟩))
  rwa [e, List.drop_left' l] at this

/-- The fields by their numbers in curve.c, each in the build with all fields of its architecture -/
written cSetters : List (ℕ × List Sets × Program) :=
  (["portable384", "portable521", "mulx384", "mulx521", "ifma384", "ifma521", "avx2384", "avx2521"].zipIdx ++ ["ifma128384", "ifma128521"].zipIdx 14).map (fun f => (f.2, setsOf f.1, x86Build "")) ++
    (["portable384", "portable521"].zipIdx ++ ["neon384", "neon521", "sve384", "sve521", "words384"].zipIdx 8).map fun f => (f.2, setsOf f.1, a64Build "")
/-- STATUS: the set of routines that choose_set of curve.c gives for each field, for all words cpu: as in the crate (`choosers`). -/
theorem c_chooses_set : ∀ c ∈ cSetters, Acts c.2.2 (setting c.1) fun x y => ∀ k ∈ c.2.1, k.Holds x (0 :: y) := fun c h =>
  returns ((show ∀ c ∈ cSetters, Walks c.2.2 rules [] (setting c.1) (fans 0 0 (fun _ => true) (valued c.2.1)) by each_way [] (fun _ => Plot.fan)) c h)

end NistP.Small.Cpu

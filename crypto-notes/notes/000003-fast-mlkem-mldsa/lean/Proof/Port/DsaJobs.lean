import Gen.Text.Units
import Proof.Port.Text
import Proof.Port.FlatSound
import Proof.Routine.Acts
import Proof.Dsa.Claims.Carry
import Proof.Dsa.Claims.Small
import Proof.Dsa.Claims.Terms
/-! # The portable routines of ML-DSA -/
namespace PQ.Dsa.Portable
open Spec.Dsa Isa Lanes

c_ready dsaText

def S : Shape where
  a64 := false
  π k := k
  σ k := k
  hatScale := 1
  t1Scale := -8192
  cScale := 1
  hatBound := 7 * q
  t1Bound := 7 * q
  cBound := 7 * q
  low _ := 0
  low' _ := 0
  lowFlip := false
  windowFlip := false
  tailFlip := false

abbrev T := S.target
def readyHat : Meaning := readied (fun _ => True) fun i o => Math.Dsa.Below 2 (small i) → T.C o (small i)

/-- The signature in which the strings behind the pointers are contiguous and constant parameters are dropped. -/
def gathered (g : Sig) : Sig := { g with params := g.params.flatMap fun
  | .const _ => []
  | .pointers _ _ [] _ _ n x => [.buffer ((x.2 - x.1) * n) 1 ((List.range n).map fun j => ((x.2 - x.1) * j, (x.2 - x.1) * j + (x.2 - x.1))) [] [] false]
  | .pointers .. => [.input 1024 64, .input 1024 64]
  | p => [p] }

def Does (f : String) (μ : Meaning) : Prop := ∀ X Λ, Steady (Port.wrapped dsaText) X Λ f μ.tight

/-- The function, run with the signature `g`, which has the strings of `μ`, is `fn`. -/
theorem does {f fs F} {μ : Meaning} {g : Sig} {fn : Fn} (done : Done μ fn)
    (found : fs.map (fun e : String × NistP.Edge.Func => List.lookup e.1 (Port.wrapped dsaText).funcs) = fs.map (fun e => some e.2))
    (own : List.lookup f (Port.wrapped dsaText).funcs = some F)
    (flat : Port.runFlat dsaText.globs g fs F = some (fn.body, fn.outs)) (side : Port.sized g fn.nIn = true)
    (wf : wfBody fn.nIn fn.body = true)
    (same : (g.inSizes == μ.sig.inSizes && g.outSizes == μ.sig.outSizes && fits μ) = true) : Does f { μ with sig := g } := fun _ _ =>
  Port.steady_of_flat (μ := { μ with sig := g }) dsaText.globs_eq found own flat side wf fun x p => by
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    have e := Kem.cut_words μ.sig (of_decide_eq_true same.2) x
    have d := done x
    rw [e] at d
    simp only [same.1.1, same.1.2] at p ⊢
    exact (d p).2

end PQ.Dsa.Portable

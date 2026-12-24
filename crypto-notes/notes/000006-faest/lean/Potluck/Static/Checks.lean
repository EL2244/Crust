import Potluck.Static.Honest
import Potluck.Checks.Main
/-! The propositions of `Potluck/Spec/StaticSketch.lean` and `StaticSanity.lean`. -/
namespace Faest.Static

theorem sketchFits : SketchFits := ⟨fun s => by cases s <;> decide +kernel, by decide +kernel, by decide +kernel⟩

theorem codesAreSafe : CodesAreSafe := fun s _ _ _ _ _ _ => ⟨Sketch.table_safe, Sketch.sketch_safe (sketchFits.1 s)⟩

theorem tableIsFigure : TableIsFigure := fun _ => Sketch.table_release

theorem normalFormIsPublic : NormalFormIsPublic := by
  intro s T b n t f r hn G m x pad head hh
  have hF : ∀ s : ParamSet, GF.IsField s.params.lam := fun s => by
    cases s <;> first | exact isField128 | exact isField192 | exact isField256
  have : GF.IsField G.C.P.lam := hF s
  exact ⟨Sketch.normal_exists (G := G) hn hh x pad, Sketch.normal_public (G := G) hn hh x pad⟩

theorem Sanity.sameDistribution : Sanity.SameDistribution := by
  unfold Sanity.SameDistribution Checks.AllGroups
  refine Checks.allSets fun C hC n t f r ht hn _ _ hp hcode hc _ _ _ _ _ _ _ => ?_
  simp only [Thr.probWith_eq, Prog.bind_eq, Thr.ex_bind,
    Sanity.ex_thresholdSign (G := ⟨C, n, t, f, r⟩) (Checks.interp hC.ok ht hn) ht hp hcode hc]

theorem Sanity.thresholdSharp : Sanity.ThresholdSharp := Checks.allGroups fun _ _ hI _ _ hn hc _ _ strong =>
  Sanity.thief_eq hI hn hc strong

theorem Sanity.oneKeyPerName : Sanity.OneKeyPerName := fun G F a b x y => by
  by_cases h : b = a
  · simp [withPrf, Prog.simulate, realPrf, Group.lazily, Prog.bits, Prog.bind, bind, pure, h]
  · have : (b == a) = false := by simpa using h
    simp [withPrf, Prog.simulate, realPrf, Group.lazily, Prog.bits, Prog.bind, bind, pure, List.lookup, this, h]

end Faest.Static

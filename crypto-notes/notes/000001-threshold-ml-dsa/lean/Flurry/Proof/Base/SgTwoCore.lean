import Flurry.Statement.Vectors
import ShortLived.Commit
import Flurry.Proof.Base.BaseOra
import Flurry.Proof.Base.Ring
import Common.MLDSA
import Common.Oracle
import Common.Basic
import Common.Tools.Verify
import Common.Tools.Norm
import Common.Tools.Rounding
import Common.Tools.Ring

/-! # Two signatures at one point solve MSIS -/

noncomputable section
open Common
namespace Flurry.Strong
open Classical Finset Function
open scoped ENNReal

variable {α β : Type} {w : ℕ}

namespace Two

/-! ## Two signatures at one point -/

/-- The part of w1's input that does not read z. -/
def T (k : PK) (o : Out) : Vec 6 Fq := scale (sampleInBall o) fun i => ((k.t1 i).val * 2 ^ 13 : Fq)

theorem near {k : PK} {A : Mat} (hA : k.A = A) (s : Sig) (o : Out) :
    size (centred ((fun i => (523776 * (w1At k s o i).val : Fq)) - (A.app s.z - T k o))) ≤ 523777 := by
  refine Common.size_le_iff.2 fun i => ?_
  have := Common.useHint_near (s.h i) ((A.app s.z - T k o) i)
  have e : w1At k s o i = useHint (s.h i) ((A.app s.z - T k o) i) := by rw [← hA]; rfl
  simp only [centred, Pi.sub_apply, e]
  exact this

/-- Two decoded signatures with one c~, one c and one w1, whose z differ by x, solve MSIS with u = -A x. -/
theorem solution {k : PK} {A : Mat} (hA : k.A = A) {s s' : Sig} {o : Out} (hw : w1At k s o = w1At k s' o)
    (hs : size (centred s.z) < 524288 - 196) (hs' : size (centred s'.z) < 524288 - 196) (hz : s.z ≠ s'.z) :
    let x := s.z - s'.z
    (x, -A.app x) ≠ 0 ∧ A.app x + -A.app x = 0 ∧ size (centred x) ≤ 1048182 ∧ size (centred (-A.app x)) ≤ 1047554 := by
  intro x
  refine ⟨fun h => hz (sub_eq_zero.1 (congrArg Prod.fst h)), add_neg_cancel _, ?_, ?_⟩
  · have := Common.size_add s.z (-s'.z)
    rw [Common.size_neg, ← sub_eq_add_neg] at this
    show size (centred (s.z - s'.z)) ≤ 1048182
    omega
  · have n1 := near hA s o
    have n2 := near hA s' o
    rw [← hw] at n2
    have e : -A.app (s.z - s'.z) = ((fun i => (523776 * (w1At k s o i).val : Fq)) - (A.app s.z - T k o)) +
        -((fun i => (523776 * (w1At k s o i).val : Fq)) - (A.app s'.z - T k o)) := by
      rw [app_sub]; abel
    show size (centred (-A.app (s.z - s'.z))) ≤ 1047554
    rw [e]
    have := Common.size_add ((fun i => (523776 * (w1At k s o i).val : Fq)) - (A.app s.z - T k o))
      (-((fun i => (523776 * (w1At k s o i).val : Fq)) - (A.app s'.z - T k o)))
    rw [Common.size_neg] at this
    omega

end Two
end Flurry.Strong

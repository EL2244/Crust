import Ml87.Common.Tools.Rounding
import Ml87.Common.Tools.Challenge
import Ml87.Common.Tools.Encoding
-- A copy of `Common.Tools.Verify` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # What the verifier computes, and two signatures with one `w₁` -/
noncomputable section
namespace Common
open Classical Finset Function
variable {Q : Type} {R : Q → Type}

/-- The `w₁` that Verify recomputes, from the answer `o` of the hash at `c~`. -/
def w1At (k : PK) (s : Sig) (o : Out) : Vec 8 (ZMod 16) := fun i =>
  useHint (s.h i) ((k.A.app s.z - scale (sampleInBall o) fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)
theorem w1At_eq (k : PK) (s : Sig) (o : Out) :
    w1At k s o = fun i => useHint (s.h i) ((k.A.app s.z - scale (sampleInBall o) (scaleUp k.t1)) i) := rfl
/-- The hints are fixed by `z`, `c` and `w₁`. -/
theorem hints_eq {k : PK} {s s' : Sig} {o : Out} (hz : s.z = s'.z) (h : w1At k s o = w1At k s' o) : s.h = s'.h := by
  funext i
  have e := congrFun h i
  simp only [w1At, hz] at e
  exact useHint_inj e
theorem size_w1At_near (k : PK) (s : Sig) (o : Out) : size (centred ((fun i => (523776 * (w1At k s o i).val : Fq)) -
    (k.A.app s.z - scale (sampleInBall o) (scaleUp k.t1)))) ≤ 523777 := size_useHint_near _ _
/-- Two decoded signatures with one `c` and one `w₁`, whose `z` differ by `x`, solve MSIS with `u = -A x`. -/
theorem two_signatures {k : PK} {s s' : Sig} {o : Out} (hw : w1At k s o = w1At k s' o)
    (hs : size (centred s.z) < 524288 - 120) (hs' : size (centred s'.z) < 524288 - 120) (hz : s.z ≠ s'.z) :
    let x := s.z - s'.z
    (x, -k.A.app x) ≠ 0 ∧ k.A.app x + -k.A.app x = 0 ∧ size (centred x) ≤ 1048334 ∧
      size (centred (-k.A.app x)) ≤ 1047554 := by
  intro x
  refine ⟨fun h => hz (sub_eq_zero.1 (congrArg Prod.fst h)), add_neg_cancel _, ?_, ?_⟩
  · have := size_sub s.z s'.z
    show size (centred (s.z - s'.z)) ≤ 1048334
    omega
  · have n1 := size_w1At_near k s o
    have n2 := size_w1At_near k s' o
    rw [← hw] at n2
    have e : -k.A.app (s.z - s'.z) = ((fun i => (523776 * (w1At k s o i).val : Fq)) -
        (k.A.app s.z - scale (sampleInBall o) (scaleUp k.t1))) - ((fun i => (523776 * (w1At k s o i).val : Fq)) -
        (k.A.app s'.z - scale (sampleInBall o) (scaleUp k.t1))) := by
      rw [app_sub]; abel
    show size (centred (-k.A.app (s.z - s'.z))) ≤ 1047554
    rw [e]
    exact (size_sub _ _).trans (by omega)

end Common

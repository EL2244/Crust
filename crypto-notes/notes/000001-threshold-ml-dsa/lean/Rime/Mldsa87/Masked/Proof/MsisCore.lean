import Common.Tools.Rounding
import Rime.Mldsa87.Model.Verifier
open Common
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Strong
open Classical Finset Function
open Common (q Fq Vec Bytes Out scale centred size useHint ringMul)

namespace Twice

def w1At (k : PK) (s : Sig) (o : Out) : Vec 8 (ZMod 16) := fun i =>
  useHint (s.h i) ((k.A.app s.z - scale (sampleInBall o) fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)

theorem useHint_ne (r : Fq) : useHint true r ≠ useHint false r := by
  have key : ∀ x : ZMod 16, x + 1 ≠ x ∧ x - 1 ≠ x := by decide
  (rewrite [useHint_fun]; beta_reduce)
  simp only [if_true, Bool.false_eq_true, if_false]
  split_ifs
  · exact (key _).1
  · exact (key _).2

theorem useHint_inj {a b : Bool} {r : Fq} (h : useHint a r = useHint b r) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd h.symm (useHint_ne r)
  · exact absurd h (useHint_ne r)
  · rfl

theorem hints_eq {k : PK} {s s' : Sig} {o : Out} (hz : s.z = s'.z) (h : w1At k s o = w1At k s' o) : s.h = s'.h := by
  funext i
  have e := congrFun h i
  simp only [w1At, hz] at e
  exact useHint_inj e

theorem app_sub (A : Mat) (x y : Vec 7 Fq) : A.app (x - y) = A.app x - A.app y := by
  funext c; simp [Mat.app, ringMul, mul_sub, sum_sub_distrib]

def T (k : PK) (o : Out) : Vec 8 Fq := scale (sampleInBall o) fun i => ((k.t1 i).val * 2 ^ 13 : Fq)

theorem near {k : PK} {A : Mat} (hA : k.A = A) (s : Sig) (o : Out) :
    size (centred ((fun i => (523776 * (w1At k s o i).val : Fq)) - (A.app s.z - T k o))) ≤ 523777 := by
  refine size_le_iff.2 fun i => ?_
  have := useHint_near (s.h i) ((A.app s.z - T k o) i)
  have e : w1At k s o i = useHint (s.h i) ((A.app s.z - T k o) i) := by rw [← hA]; rfl
  simp only [centred, Pi.sub_apply, e]
  exact this

theorem solution {k : PK} {A : Mat} (hA : k.A = A) {s s' : Sig} {o : Out} (hw : w1At k s o = w1At k s' o)
    (hs : size (centred s.z) < 524288 - 120) (hs' : size (centred s'.z) < 524288 - 120) (hz : s.z ≠ s'.z) :
    let x := s.z - s'.z
    (x, -A.app x) ≠ 0 ∧ A.app x + -A.app x = 0 ∧ size (centred x) ≤ 1048334 ∧ size (centred (-A.app x)) ≤ 1047554 := by
  intro x
  refine ⟨fun h => hz (sub_eq_zero.1 (congrArg Prod.fst h)), add_neg_cancel _, ?_, ?_⟩
  · have := size_add s.z (-s'.z)
    rw [size_neg, ← sub_eq_add_neg] at this
    show size (centred (s.z - s'.z)) ≤ 1048334
    omega
  · have n1 := near hA s o
    have n2 := near hA s' o
    rw [← hw] at n2
    have e : -A.app (s.z - s'.z) = ((fun i => (523776 * (w1At k s o i).val : Fq)) - (A.app s.z - T k o)) +
        -((fun i => (523776 * (w1At k s o i).val : Fq)) - (A.app s'.z - T k o)) := by
      rw [app_sub]; abel
    show size (centred (-A.app (s.z - s'.z))) ≤ 1047554
    rw [e]
    have := size_add ((fun i => (523776 * (w1At k s o i).val : Fq)) - (A.app s.z - T k o))
      (-((fun i => (523776 * (w1At k s o i).val : Fq)) - (A.app s'.z - T k o)))
    rw [size_neg] at this
    omega

end Twice
end Rime.Mldsa87.MaskedForm.Strong

import NistP.Models.P521Adx.Pick
import NistP.Models.Link.Stage
import NistP.Models.Link.Laws
import NistP.Models.P521Adx.ThreeScaled
import NistP.Models.Specs.Rep.JacSlope
import NistP.Models.Specs.LadderDouble4m4s
import NistP.Models.Specs.JacNOrd
import NistP.Models.Specs.JacLift
import NistP.Models.Specs.JacNNz
import NistP.Models.Specs.JacLJacN
import NistP.Models.Specs.JacNJac
import NistP.Models.Specs.JacNeg
import NistP.Models.Specs.JacNNeg
import NistP.Models.Specs.JacNDiff
import NistP.Models.Specs.JacNReframe
import NistP.Models.Specs.FrameAdd
import NistP.Models.Specs.FrameSub
import NistP.Models.Specs.FrameAddSym
import NistP.Models.Specs.FrameSubSym
/-! # P-521, [k]P on words: the table and the rules that it takes -/
namespace NistP.Routines.Adx521
open NistP.Link NistP.Arith.Net NistP.Models.P521Adx

def jac (pt : PLin) (x y z : Nat) : Pat := { rep := Id.jac, pt := pt, args := [.var x, .var y, .var z] }

def tableSpec : Link.Spec where
  nArg := 3
  nOut := 65
  nPt := 1
  pre := [jac [(1, 0)] 0 1 2]
  forbid := [[(1, 0)]]
  post := (List.range 32).map fun (j : Nat) => jac [(2 * j + 1, 0)] (4 + 2 * j) (5 + 2 * j) 3

/-- The formulas and lemmas for the table and the result. -/
def inner : Cfg where
  m := params521.p
  n := params521.n
  rules := [Specs.jacL_jacN.rule, Specs.jacN_jac.rule,
    Specs.jac_neg.rule, Specs.jacN_ord.rule, Specs.three_scaled.rule, Specs.ladder_double_4m4s.rule,
    Specs.jacN_diff.rule, Specs.jacN_reframe.rule, Specs.frame_add.rule, Specs.frame_sub.rule,
    Specs.frame_add_sym.rule, Specs.frame_sub_sym.rule, Specs.jacN_neg.rule, Specs.jac_lift.rule,
    Specs.jacN_nz.rule]
  fin := [Id.jac, Id.jacSlope, Id.aff, Id.jacN, Id.jacL]

def at' (i : Nat) : Option Expr := some (.var i)

def sums : Act := .auto { over := Id.jacN, diff := 6, lift := 7, plus := 8, minus := 9, addSym := 10, subSym := 11 }

/-- The point with the given sign, whichever sign was found. -/
def turnTo (pt : PLin) : Act := .try [{ rule := 12, pts := [some (scale (-1) pt)] }, { rule := 14, pts := [some pt] }]

def tableActs : List Act :=
  .use { rule := 4, vars := [at' 0, at' 1, at' 2] } :: .use { rule := 0 } ::
    (List.replicate 4 [.use { rule := 5, vars := List.replicate 4 none ++ [at' 2] }, .use { rule := 0 },
      .use { rule := 3 }]).flatten ++
    sums :: (List.range 32).flatMap fun (j : Nat) =>
      let pt : PLin := [(2 * j + 1, 0)]
      [turnTo pt, .use { rule := 1, pts := [some pt] },
        .use { rule := 13, vars := List.replicate 4 none ++ [at' (4 + 2 * j), at' (5 + 2 * j), at' 3] }]

/-- The statements that the rules use, for the scalar `k`. -/
def meaning (k : Nat) : Interp P521.Point P521.F :=
  interp [E.jac P521, E.jacSlope P521, E.aff P521, E.jacN P521, E.jacL P521, scalar k, isG]

theorem inner_sound (k y : Nat) (R) : ∀ r ∈ inner.rules, r.Sound (meaning k) y R := by
  simp only [inner, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Specs.jacL_jacN.sound _ _ y,
    Specs.jacN_jac.sound _ _ y, Specs.jac_neg.sound _ _ y, Specs.jacN_ord.sound _ _ y, Specs.three_scaled.sound _ _ y,
    Specs.ladder_double_4m4s.sound _ _ y, Specs.jacN_diff.sound _ _ y, Specs.jacN_reframe.sound _ _ y, Specs.frame_add.sound _ _ y,
    Specs.frame_sub.sound _ _ y, Specs.frame_add_sym.sound _ _ y, Specs.frame_sub_sym.sound _ _ y, Specs.jacN_neg.sound _ _ y,
    Specs.jac_lift.sound _ _ y, Specs.jacN_nz.sound _ _ y⟩

/-- Inputs: the scalar and the coordinates of the point. -/
def mulJob : Job where
  nIn := 4
  init := [{ rep := 20, args := [.var 0] }, jac [(1, 0)] 1 2 3]
  rep := Id.jac

theorem odd_ok {L : Nat} (hL : 1 ≤ L) : (Sched.Recoding.odd L).ok params521.n = true := by
  simp only [Sched.Recoding.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact ⟨by decide +kernel, hL⟩

/-- From the digits back to the scalar. -/
theorem signed_value {P : P521.Point} (hP : P ≠ 0) {k L : Nat} (hk : k < P521.n) (hL : 1 ≤ L) :
    (sgn (makeOdd P521.n k).2 * 2 * (signBits L (makeOdd P521.n k).1 : ℕ) + sgn (makeOdd P521.n k).2 * (1 - 2 ^ L)) • P
      = k • P := by
  have := Sched.Recoding.value (r := .odd L) (n := P521.n) (k := k) (odd_ok hL) hk
  rw [← natCast_zsmul, ← sub_eq_zero, ← sub_smul, P521.zsmul_eq_zero_iff hP]
  convert this using 2
  simp only [Sched.Recoding.neg, Sched.Recoding.goal, Sched.Recoding.x, Sched.Goal.eval, neg_zero, ite_self]; ring

end NistP.Routines.Adx521

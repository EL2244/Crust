import NistP.Models.P521Adx.Pick
import NistP.Models.Link.Stage
import NistP.Models.Link.Laws
import NistP.Models.Specs.SlopeStartFrame
import NistP.Models.Specs.SlopeFromTangent1m2s
import NistP.Models.Specs.Dbl2SlopeFrame
import NistP.Models.Specs.Dbl2SlopeLastFrame
import NistP.Models.Specs.MaddTangentCommon
import NistP.Models.P521Adx.ThreeScaled
import NistP.Models.Specs.LadderDouble4m4s
import NistP.Models.Specs.JacLScale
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
/-! # P-521 on 64-bit words of x86-64, `[k]P`: what each stage does to points -/
namespace NistP.Models.P521Adx
open NistP.Link NistP.Arith.Net

/-- The state in the middle of an addition, `D J X Q W R D e w` from variable `s` on, stands for a point with its
tangent: the y-coordinate is `Y = R D + W`, the denominator `e w F`, the tangent's numerator `D (D + J) - 2 R Y`. -/
def cut (s F : Nat) (pt : PLin) : List Pat :=
  let Y : Expr := .add (.mul (.var (s + 5)) (.var s)) (.var (s + 4))
  let Z : Expr := .mul (.mul (.var (s + 7)) (.var (s + 8))) (.var F)
  [{ rep := Id.jacN, pt := pt, args := [.var (s + 2), .smul 2 Y, Z] },
    { rep := Id.jacL, pt := pt, args := [.var (s + 2), .smul 2 Y, Z,
      .sub (.mul (.var s) (.add (.var s) (.var (s + 1)))) (.smul 2 (.mul (.var (s + 5)) Y))] },
    { rep := 0, args := [.var (s + 6), .var s] }, { rep := 0, args := [.var (s + 3), .neg (.sq (.var (s + 5)))] }]

def jac (pt : PLin) (x y z : Nat) : Pat := { rep := Id.jac, pt := pt, args := [.var x, .var y, .var z] }

def tableSpec : Link.Spec where
  nArg := 3
  nOut := 65
  nPt := 1
  pre := [jac [(1, 0)] 0 1 2]
  forbid := [[(1, 0)]]
  post := (List.range 32).map fun (j : Nat) => jac [(2 * j + 1, 0)] (4 + 2 * j) (5 + 2 * j) 3

def firstSpec : Link.Spec where
  nArg := 5
  nOut := 9
  nPt := 2
  pre := [jac [(1, 0)] 1 2 0, jac [(1, 1)] 3 4 0]
  forbid := [[(64, 0), (-1, 1)], [(64, 0), (1, 1)]]
  post := cut 5 0 [(64, 0), (1, 1)]

def turnSpec : Link.Spec where
  nArg := 11
  nG := 1
  nOut := 9
  nPt := 2
  pre := jac [(1, 1)] 9 10 11 :: cut 0 11 [(1, 0)]
  forbid := [[(64, 0), (-1, 1)], [(64, 0), (1, 1)]]
  post := cut 12 11 [(64, 0), (1, 1)]

/-- Of the state, `D X W R D e w` are read. -/
def lastSpec (τ : Bool) : Link.Spec where
  nArg := 9
  nOut := 3
  nPt := 1
  pre := [flag τ 8, { rep := 0, args := [.var 4, .var 0] }, { rep := Id.jacN, pt := [(1, 0)], args :=
    [.var 1, .smul 2 (.add (.mul (.var 3) (.var 0)) (.var 2)), .mul (.mul (.var 5) (.var 6)) (.var 7)] }]
  post := [jac [(if τ then -1 else 1, 0)] 9 10 11]

/-- The formulas and lemmas that are applied inside the stages. -/
def inner : Cfg where
  m := params521.p
  n := params521.n
  rules := [Specs.slope_start_frame.rule, Specs.slope_from_tangent_1m2s.rule, Specs.dbl2_slope_frame.rule,
    Specs.dbl2_slope_last_frame.rule, Specs.madd_tangent_common.rule, Specs.jacL_jacN.rule, Specs.jacN_jac.rule,
    Specs.jac_neg.rule, Specs.jacN_ord.rule, Specs.three_scaled.rule, Specs.ladder_double_4m4s.rule,
    Specs.jacN_diff.rule, Specs.jacN_reframe.rule, Specs.frame_add.rule, Specs.frame_sub.rule,
    Specs.frame_add_sym.rule, Specs.frame_sub_sym.rule, Specs.jacN_neg.rule, Specs.jacL_scale.rule, Specs.jac_lift.rule,
    Specs.jacN_nz.rule]
  fin := [Id.jac, Id.jacSlope, Id.aff, Id.jacN, Id.jacL]

def at' (i : Nat) : Option Expr := some (.var i)

/-- Six doublings and the addition of the entry `(x, y)`, up to the state at local value `s`; `F` is the table's
denominator. -/
def window (F : FPoly.Terms) (x y s : Nat) : List Act :=
  let dbl := fun r => Act.use { rule := r, raw := List.replicate 6 none ++ [some F], max := 0 }
  [dbl 2, dbl 2, dbl 3, .use { rule := 4, raw := [none, none, none, some [([K * x], 1)], some [([K * y], 1)], some F] },
    .use { rule := 18, vars := List.replicate 4 none ++ (((cut s 0 []).headD default).args.take 2).map some },
    .use { rule := 5 }]

def sums : Act := .auto { over := Id.jacN, diff := 11, lift := 12, plus := 13, minus := 14, addSym := 15, subSym := 16 }

/-- The point with the given sign, whichever sign was found. -/
def turnTo (pt : PLin) : Act := .try [{ rule := 17, pts := [some (scale (-1) pt)] }, { rule := 20, pts := [some pt] }]

def tableActs : List Act :=
  .use { rule := 9, vars := [at' 0, at' 1, at' 2] } :: .use { rule := 5 } ::
    (List.replicate 4 [.use { rule := 10, vars := List.replicate 4 none ++ [at' 2] }, .use { rule := 5 },
      .use { rule := 8 }]).flatten ++
    sums :: (List.range 32).flatMap fun (j : Nat) =>
      let pt : PLin := [(2 * j + 1, 0)]
      [turnTo pt, .use { rule := 6, pts := [some pt] },
        .use { rule := 19, vars := List.replicate 4 none ++ [at' (4 + 2 * j), at' (5 + 2 * j), at' 3] }]

def firstActs : List Act := .use { rule := 0, vars := [at' 1, at' 2, at' 0] } :: window [([0], 1)] 3 4 5

def turnActs : List Act :=
  let a := ((cut 0 0 []).getD 1 default).args
  .use { rule := 1, vars := [a[0]?, a[1]?, a[3]?] } :: window [([1], 1)] 9 10 11

def lastActs (τ : Bool) : List Act :=
  .use { rule := 6 } :: (if τ then [.use { rule := 7 }] else []) ++
    [.use { rule := 19, vars := List.replicate 4 none ++ [at' 9, at' 10, at' 11] }]

/-- The statements that the rules use, for the scalar `k`. -/
def meaning (k : Nat) : Interp P521.Point P521.F :=
  interp [E.jac P521, E.jacSlope P521, E.aff P521, E.jacN P521, E.jacL P521, scalar k, isG]

theorem inner_sound (k y : Nat) (R) : ∀ r ∈ inner.rules, r.Sound (meaning k) y R := by
  simp only [inner, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨Specs.slope_start_frame.sound _ _ y, Specs.slope_from_tangent_1m2s.sound _ _ y, Specs.dbl2_slope_frame.sound _ _ y,
    Specs.dbl2_slope_last_frame.sound _ _ y, Specs.madd_tangent_common.sound _ _ y, Specs.jacL_jacN.sound _ _ y,
    Specs.jacN_jac.sound _ _ y, Specs.jac_neg.sound _ _ y, Specs.jacN_ord.sound _ _ y, Specs.three_scaled.sound _ _ y,
    Specs.ladder_double_4m4s.sound _ _ y, Specs.jacN_diff.sound _ _ y, Specs.jacN_reframe.sound _ _ y, Specs.frame_add.sound _ _ y,
    Specs.frame_sub.sound _ _ y, Specs.frame_add_sym.sound _ _ y, Specs.frame_sub_sym.sound _ _ y, Specs.jacN_neg.sound _ _ y,
    Specs.jacL_scale.sound _ _ y, Specs.jac_lift.sound _ _ y, Specs.jacN_nz.sound _ _ y⟩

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

end NistP.Models.P521Adx

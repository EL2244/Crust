import NistP.Models.Specs.Level10RunningLift2
import NistP.Models.Specs.Level6Running
import NistP.Models.Specs.Level3Running
import NistP.Models.Specs.Level8Running
import NistP.Models.Specs.Level4Running
import NistP.Models.Specs.Level2Running
import NistP.Models.Specs.TwicePlusFrame
import NistP.Models.Specs.TwicePlusFrameLift
import NistP.Models.Specs.DblSlopeLastFrame
import NistP.Models.Specs.Reframe5m
import NistP.Models.Specs.SumFromSlope1m1s
import NistP.Models.Specs.OddMultiplesTwoTablesFourLanes
import NistP.Formulas.Shipped.Slopes52SumsFourLanes
import NistP.Models.Specs.Dbl2SlopeFrame
import NistP.Models.Specs.Dbl2SlopeLastFrame4m6s
import NistP.Models.Specs.MaddSlopeFrame
import NistP.Models.Specs.SlopeStartFrame
import NistP.Models.Specs.JacLift
import NistP.Models.Specs.JacXLift
import NistP.Models.Specs.JacRatio
import NistP.Models.Specs.JacXRatio
import NistP.Models.Specs.JacDiff
import NistP.Models.Specs.JacNeg
import NistP.Models.Specs.JacNz
import NistP.Models.Specs.NzLeft
import NistP.Models.Link.Gather
import NistP.Models.Link.Build
import NistP.Models.Link.Laws
import NistP.Spec.P521
/-!
# P-521 in lanes of AVX2: the rules, and the parts of the proof scripts that the routines share
-/
namespace NistP.Models.P521Avx2
open NistP.Link NistP.Sched

def rules : List Rule := [
  Specs.level_10_running_lift_2.rule,
  Specs.level_6_running.rule,
  Specs.level_3_running.rule,
  Specs.level_8_running.rule,
  Specs.level_4_running.rule,
  Specs.level_2_running.rule,
  Specs.twice_plus_frame.rule,
  Specs.twice_plus_frame_lift.rule,
  Specs.dbl_slope_last_frame.rule,
  Specs.reframe_5m.rule,
  Specs.sum_from_slope_1m1s.rule,
  Specs.odd_multiples_two_tables_four_lanes.rule,
  .virt Formulas.slopes_52_sums_four_lanes.prog (names 106 57),
  Specs.dbl2_slope_frame.rule,
  Specs.dbl2_slope_last_frame_4m6s.rule,
  Specs.madd_slope_frame.rule,
  Specs.slope_start_frame.rule,
  Specs.jac_lift.rule,
  Specs.jacX_lift.rule,
  Specs.jac_ratio.rule,
  Specs.jacX_ratio.rule,
  Specs.jac_diff.rule,
  Specs.jac_neg.rule,
  Specs.jac_nz.rule,
  load 67, store 67, load 55, store 55, fetch 4, fetch 5, fetch 6, fetch 7, fetch 8, fetch 9, Specs.nz_left.rule]

/-! The positions of the rules in the list. -/
namespace No
def level10 : Nat := 0
def level6 : Nat := 1
def level3 : Nat := 2
def level8 : Nat := 3
def level4 : Nat := 4
def level2 : Nat := 5
def twice : Nat := 6
def twiceLift : Nat := 7
def dblLast : Nat := 8
def reframe : Nat := 9
def sum : Nat := 10
def tables : Nat := 11
def slopes : Nat := 12
def dbl2 : Nat := 13
def dbl2Last : Nat := 14
def madd : Nat := 15
def start : Nat := 16
def lift : Nat := 17
def liftX : Nat := 18
def ratio : Nat := 19
def ratioX : Nat := 20
def diff : Nat := 21
def neg : Nat := 22
def nz : Nat := 23
def load67 : Nat := 24
def store67 : Nat := 25
def load55 : Nat := 26
def store55 : Nat := 27
def fetch (bits : Nat) : Nat := 24 + bits
def keepNz : Nat := 34
end No

/-- The statements that the rules use; point 0 is `H`. -/
def entries (H : P521.Point) : List (Entry P521) :=
  [E.jac _, E.jacSlope _, E.jacX _, E.aff _, E.tag _, E.base _ H]

abbrev Rel := Nat → List P521.F → List P521.F → Prop

theorem rules_sound (H : P521.Point) (more : List (Entry P521)) (x : Nat) (R : Rel) :
    ∀ r ∈ rules, r.Sound (interp (entries H ++ more)) x R :=
  List.forall_iff_forall_mem.1 ⟨Specs.level_10_running_lift_2.sound P521 _ x,
    Specs.level_6_running.sound P521 _ x,
    Specs.level_3_running.sound P521 _ x,
    Specs.level_8_running.sound P521 _ x,
    Specs.level_4_running.sound P521 _ x,
    Specs.level_2_running.sound P521 _ x,
    Specs.twice_plus_frame.sound P521 _ x,
    Specs.twice_plus_frame_lift.sound P521 _ x,
    Specs.dbl_slope_last_frame.sound P521 _ x,
    Specs.reframe_5m.sound P521 _ x,
    Specs.sum_from_slope_1m1s.sound P521 _ x,
    Specs.odd_multiples_two_tables_four_lanes.sound P521 _ x,
    names_sound _ _ _ _ _,
    Specs.dbl2_slope_frame.sound P521 _ x,
    Specs.dbl2_slope_last_frame_4m6s.sound P521 _ x,
    Specs.madd_slope_frame.sound P521 _ x,
    Specs.slope_start_frame.sound P521 _ x,
    Specs.jac_lift.sound P521 _ x,
    Specs.jacX_lift.sound P521 _ x,
    Specs.jac_ratio.sound P521 _ x,
    Specs.jacX_ratio.sound P521 _ x,
    Specs.jac_diff.sound P521 _ x,
    Specs.jac_neg.sound P521 _ x,
    Specs.jac_nz.sound P521 _ x,
    load_sound _ _ _ _, store_sound P521 _ _ _ _, load_sound _ _ _ _, store_sound P521 _ _ _ _,
    fetch_sound _ _ _ _, fetch_sound _ _ _ _, fetch_sound _ _ _ _, fetch_sound _ _ _ _, fetch_sound _ _ _ _,
    fetch_sound _ _ _ _, Specs.nz_left.sound P521 _ x⟩

/-- What the method contributes: its steps and results, the stages that run programs, rules for the other stages,
and facts about the scalar (input 0). -/
structure Code where
  steps : List Arith.Net.FStep
  res : List Arith.Net.Lin
  progs : List (Nat × Slp)
  extra : List Rule
  init : List Pat := []

def Code.cfg (c : Code) (tables : List Table) : Cfg where
  m := params521.p
  n := params521.n
  rules := rules ++ c.extra
  progs := c.progs
  fin := [Id.jac, Id.jacSlope, Id.jacX, Id.aff]
  tables := ⟨1, []⟩ :: tables

/-- Programs are inlined; for another stage its rules are tried.  A stage that reads a table of x-coordinates comes after
`prepare`, which runs once: `done` goes through from then on. -/
def Code.script (c : Code) (done : List Act) (prepare : Nat → List Act) : Script := fun _ f =>
  if (c.progs.lookup f.id).isSome then [[.inline]] else
  let us := c.extra.zipIdx.filterMap fun e =>
    match e.1 with
    | .real id sp => if id = f.id then some (({ rule := rules.length + e.2 } : Use), sp.pre.any (·.rep == Id.jacX)) else none
    | _ => none
  let t := Act.try (us.map (·.1))
  if us.any (·.2) then [done ++ [t], prepare (f.args.length + f.n) ++ [t]] else [[t]]

/-- The stages do what the method says of them, for the recoded scalar `x`. -/
structure Code.Sound (c : Code) (H : P521.Point) (more : List (Entry P521)) (x : Nat) (R : Rel) : Prop where
  progs : ∀ e ∈ c.progs, ∀ a b, R e.1 a b → e.2.eval a = b
  extra : ∀ r ∈ c.extra, r.Sound (interp (entries H ++ more)) x R

theorem Code.Sound.cfg {c : Code} {H more x R} (h : c.Sound H more x R) (t : List Table) :
    (c.cfg t).Sound (interp (entries H ++ more)) x R :=
  ⟨fun r hr => (List.mem_append.1 hr).elim (rules_sound H more x R r) (h.extra r), h.progs⟩

theorem Code.laws (c : Code) (H more) (t : List Table) : Laws (c.cfg t) (interp (entries H ++ more)) :=
  Link.laws _ rfl rfl rfl

theorem three_of_uncurry {F : Type} {f : F → F → F → Prop} :
    ∀ {l : List F}, uncurry 3 f l → ∃ X Y Z, l = [X, Y, Z] ∧ f X Y Z
  | [X, Y, Z], h => ⟨X, Y, Z, rfl, h⟩

def half : Expr := .const ((params521.p + 1) / 2)

/-- The coordinates of the point of a table lookup that a stage with the given mark has read. -/
def get (mark : Int) (l : Look) : ActM (List Expr) :=
  use (No.fetch (l.low.length + 1)) [.const mark] 2 (l.top :: l.low)

/-- From an affine point over the denominator `F` to the state of the doublings, with `Z = 1`. -/
def start (p : List Expr) (F : Expr) : ActM (List Expr) := do
  let s ← use No.start (p ++ [F, half]) 4
  pure (s ++ [p.getD 1 default, .const 1])

/-- `n ≥ 1` doublings, out to Jacobian coordinates. -/
def double (F : Expr) : Nat → List Expr → ActM (List Expr)
  | 0, s => pure s
  | 1, s => use No.dblLast (s ++ [F]) 3
  | 2, s => use No.dbl2Last (s ++ [F]) 3
  | n + 2, s => do double F n (← use No.dbl2 (s ++ [F]) 6)

/-- The sum in Jacobian coordinates, and as the state of the doublings. -/
def add (F : Expr) (r p : List Expr) : ActM (List Expr × List Expr) := do
  let o ← use No.madd (r ++ p ++ [half, F]) 7
  pure (o.take 3, o.drop 3 ++ (o.take 3).drop 1)

end NistP.Models.P521Avx2

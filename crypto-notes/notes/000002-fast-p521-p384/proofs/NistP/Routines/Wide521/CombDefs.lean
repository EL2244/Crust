import NistP.Models.P521Ifma256.BaseDefs
import NistP.Models.Specs.P521CombLane11
import NistP.Models.Specs.StepFrame
import NistP.Models.Specs.JacNBegun
import NistP.Models.Specs.XnzzEnded
/-! # [k]G on P-521 in eight lanes (gen/wide521.go): rules and script

Script and job guide a search, which `check` does not trust. Rules are named by their places in `baseRules` and behind it. -/
namespace NistP.Routines.Wide521
open NistP.Sched NistP.Link NistP.Arith.Net NistP.Models.P521Ifma256

/-- 528 signs; eight lanes of eleven sets of six teeth; entries at the scale 1/8 = 2 ^ 518; the leaves 8 and 9 are negated. -/
def comb : Comb where
  bits := 528
  tabs := (List.range 11).map fun q => (tableOf (topFirst ((List.range 6).map fun i => 8 * (6 * q + i))), 2 ^ 518)
  twice := false
  lanes := (List.range 8).map fun l => (List.range 11).map fun q => (q, topFirst ((List.range 6).map fun i => 8 * (6 * q + i) + l), q == 8 || q == 9)
  lane := Specs.p521_comb_lane_11.rule

def ext (B : Comb) (k : Nat) : List (Entry P521) := E.hom P521 :: E.xnzz P521 :: baseExt B k

def cfg (S : Stages) (B : Comb) : Cfg :=
  { baseCfg S B with rules := baseRules S B ++ [Specs.jacN_begun.rule, Specs.step_frame.rule, Specs.xnzz_ended.rule], fin := [Id.jac, Id.jacN, Id.xnzz, Id.hom] }

/-- As `Comb.acts`, for any number of lanes: a run of a lane has four results, the last its own factor of the scale. -/
def sums (B : Comb) (k : Nat) : List Act :=
  let (n, w) := ((B.lanes.headD []).length, B.lanes.length)
  let run := fun (l : Nat) (e : Expr) => Act.use { rule := 7, pts := (B.lanes.getD l []).zipIdx.map fun e => some [(sgn e.1.2.2, 1 + n * l + e.2)], vars := List.replicate (2 * n) none ++ [some e] }
  (B.acts k).take (3 * n * w) ++ (List.range w).flatMap (fun l => [run l (.const 1), .use { rule := 8 }]) ++
    (List.range w).map fun l => run l (((List.range w).erase l).foldl (fun e j => .mul e (.var (k + 4 * j + 3))) (.const 1))

/-- The turns of the join have the arguments b X e z K u n m v x. -/
def turns (fs : List FStep) : List FStep := fs.filter fun f => f.args.length == 10 && f.n == 6

/-- The step that the turn `f` began, once its last two products are known. -/
def ended (B : Comb) (f : FStep) : Act :=
  .use { rule := 47 + B.tabs.length, glob := true, vars := [some 1, none, some 3, some 2, some 9, some 6].map (·.map fun i => linE (f.args.getD i default)) }

def script (S : Stages) (B : Comb) (fs : List FStep) : Script := fun i f =>
  match (turns fs).findIdx? (·.base == f.base) with
  | some 0 => [sums B (f.args.length + f.n) ++ [.use { rule := 46 + B.tabs.length, vars := [some (.var 1)] }, .inline]]
  | some (j + 1) => [[.inline, ended B ((turns fs).getD j default)]]
  | none => baseScript S B i f

def job (B : Comb) (ls : List (List (Nat × Nat))) (fs : List FStep) (res : List Arith.Net.Lin) : Job :=
  let close := ((fs.find? fun f => f.args.length == 6 && f.n == 4).map (·.base)).getD 0      -- its results: z e X w
  let first := ((fs.find? fun f => close < f.base).map (·.args)).getD []      -- e and the scale, in lane 0
  { baseJob B ls res with
    last := [ended B ((turns fs).getLastD default), .try <| (first.take 2).map fun c =>
      { rule := 48 + B.tabs.length, glob := true, vars := [some (.var (close + 2)), none, some (.var close), some (.var (close + 1)), some (linE c)] ++ res.map (some <| linE ·) }]
    rep := Id.hom }

/-- `A` is half the base point, `ls` are the entries of the tables, no scale is zero, and the steps pass the check
on the two ranges of k + c in which the bits from 520 on are fixed. -/
def check (S : Stages) (B : Comb) (A : Nat × Nat) (ls : List (List (Nat × Nat))) (fs : List FStep) (res : List Arith.Net.Lin) : Bool :=
  params521.isTables (B.tabs.map (·.1)) 2 A ls && B.tabs.all (fun e => e.2 % params521.p != 0) &&
    decide (params521.n < 2 ^ B.bits) && decide (B.tabs.length ≤ 900) &&
    (job B ls fs res).passes (cfg S B) (script S B fs) fs res (B.c + 1) (B.c + params521.n - 1)
      [⟨B.c + 1, 2 ^ (B.bits - 1) - 1, 520⟩, ⟨2 ^ (B.bits - 1), B.c + params521.n - 1, 520⟩] 2 (1 - 2 ^ B.bits) []

end NistP.Routines.Wide521

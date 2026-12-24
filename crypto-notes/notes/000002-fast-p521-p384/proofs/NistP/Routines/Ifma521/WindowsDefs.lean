import NistP.Models.Link.ReplaySound
import NistP.Models.Link.Code
import NistP.Models.P521Ifma256.Common
import NistP.Models.Specs.JacNOpp
import NistP.Models.Specs.JacUVFTurn
import NistP.Models.Specs.JacNDoubled
import NistP.Routines.Ifma521.OddDefs
/-!
# [k]P on P-521 by paired windows (gen/windows521.go): rules and script

The bits of `x = oddNum k / 2` are the signs of the digits `±2 ^ i`, `i < 521`, of `m = 2 x + 1 - 2 ^ 521`, which is `k` or `k - n`.
-/
namespace NistP.Routines.Ifma521
open NistP.Sched NistP.Link NistP.Arith.Net NistP.Models.P521Ifma256

/-- Bits of `oddNum k` as bits of its half. -/
def halfSel : Sel → Sel
  | .bit i => .bit (i - 1)
  | .nbit i => .nbit (i - 1)
  | s => s

def aboveZero : Sel → Bool
  | .bit i | .nbit i => 0 < i
  | _ => true

/-- The odd multiples 1, 3, .., 31. -/
def odd16 : Table := ⟨16, [1, 2, 4, 8]⟩

/-- 2^520 is 1/2 modulo p. -/
def halfOf (e : Expr) : Expr := .smul (2 ^ 520) e

/-- Arguments r, s, o₁, o₂, t, d.  The sum t and the difference d of two elements change places if the bits are equal, and are negated if bit 1 is set:
then (s − r)/2 is (t − d)/2, negated unless bit 0 is set, and (r + s)/2 is (t + d)/2, negated if bit 1 is set. -/
def exchange : Spec where
  nArg := 6
  nBit := 2
  pre := [{ rep := 9, bits := [.bit 0, .bit 1], args := [.var 2, .var 4, .var 5, .var 5, .var 4] },
    { rep := 9, bits := [.bit 0, .bit 1], args := [.var 3, .var 5, .var 4, .var 4, .var 5] },
    { rep := 9, bits := [.bit 1], args := [.var 0, .var 2, .neg (.var 2)] }, { rep := 9, bits := [.bit 1], args := [.var 1, .var 3, .neg (.var 3)] }]
  post := [{ rep := 5, bits := [.bit 0], args := [halfOf (.sub (.var 1) (.var 0)), halfOf (.sub (.var 4) (.var 5))] },
    { rep := 5, bits := [.bit 0], args := [halfOf (.sub (.var 0) (.var 1)), halfOf (.sub (.var 5) (.var 4))] },
    { rep := 5, bits := [.bit 1, .one], args := [halfOf (.add (.var 0) (.var 1)), halfOf (.add (.var 4) (.var 5))] }]

/-- Arguments r, s, t, d, X, N, Z, with t − d = 2 N.  The point with the sign of the bit has (s − r) / 2 for N. -/
def lowest : Spec where
  nArg := 7
  nPt := 1
  nBit := 1
  looks := [⟨⟨1, []⟩, [(1, 0)], .bit 0, []⟩]
  pre := [{ rep := 9, bits := [.bit 0], args := [.var 0, .var 2, .neg (.var 2)] }, { rep := 9, bits := [.bit 0], args := [.var 1, .var 3, .neg (.var 3)] },
    { rep := 0, args := [.var 5, halfOf (.sub (.var 2) (.var 3))] }, { rep := Id.jacN, pt := [(1, 0)], args := [.var 4, .var 5, .var 6] }]
  post := [{ rep := Id.jacN, pt := [(1, 1)], args := [.var 4, halfOf (.sub (.var 1) (.var 0)), .var 6] }]

/-- Tables 11 and 12 hold the odd multiples of `±P` and of `∓32 P`. -/
def timesExt (k : Nat) : List (Entry P521) :=
  [E.num P521, E.pick P521, E.csign P521, E.pickAt P521, E.scalar k, E.jac P521, E.jacN P521, E.xyzz P521, E.jacUVF P521, E.tw (E.jacN P521),
    E.tab 11 odd16 (E.jacN P521), E.tab 12 odd16 (E.jacN P521)]

/-- Rules 0 to 10 are the common ones. -/
def timesRules (S : Stages) : List Rule := common ++
  [.real S.digits (digitSpec S halfSel), .real S.pick (pickStage 1), .real S.pick (pickStage 2), .real S.pick (pickStage 5),   -- 11 .. 14
    lem (rawPick 4), Specs.jacN_jacUVF.rule, Specs.dbl_uvf_frame.rule, Specs.madd_uvf_frame.rule, Specs.jacUVF_turn.rule,       -- 15 .. 19
    Specs.jacN_opp.rule, lem (mkTab 11 odd16 Id.jacN), lem (mkTab 12 odd16 Id.jacN),                                            -- 20 21 22
    lem (lookBy 11 odd16 Id.jacN), lem (lookBy 12 odd16 Id.jacN), lem exchange, lem lowest,                                     -- 23 .. 26
    lem (resignBy Id.jacN 1 [.bit 0] [.bit 0] [.one]), lem (resignBy Id.jacN 1 [.bit 0] [.bit 0, .one] [.zero]),                -- 27 28
    lem (ofTw Id.jacN 3 true), lem (ofTw Id.jacN 3 false), Specs.jacN_doubled.rule, lem (values { nArg := 0, post := [] } 0)]  -- 29 .. 32

def timesCfg (S : Stages) : Cfg where
  m := params521.p
  n := params521.n
  rules := timesRules S
  progs := S.progs
  fin := [Id.jac, Id.jacN, Id.jacUVF]
  tables := [⟨1, []⟩, ⟨-1, []⟩] ++ [1, -1, 32, -32].map (tblScale · odd16)

def sumsOf (depth rounds : Nat) : Act :=
  .auto { over := Id.jacN, diff := 0, lift := 1, plus := 2, minus := 3, addSym := 4, subSym := 5, near := false, depth, rounds }

/-- The five teeth from place `p` on, the top one first. -/
def five (p : Nat) : List (Option Sel) := ([4, 0, 1, 2, 3].map fun j => some (.bit (p + j)))

/-- From the ten doublings to the points of the windows; `r` and `s` are the picks for the lowest place, `σ` the sign of the tables. -/
def windowActs (σ : Int) (r s : Nat) : List Act :=
  [sumsOf 65536 16, .all { rule := 20 } Id.jacN 40, .use { rule := 21, pts := [some [(σ, 0)]] }, .use { rule := 22, pts := [some [(-32 * σ, 0)]] },
    .try ([[r, s], [s, r]].map fun l => { rule := 26, glob := true, vars := locals l, pts := [some [(σ, 0)]] })] ++
  (List.range 52).flatMap (fun w =>
    let (a, b) := (some (Sel.bit (10 * w + 10)), some (Sel.bit (10 * w + 5)))
    [.use { rule := 25, bits := [b, a] }, .use { rule := 23, bits := five (10 * w + 1) }, .use { rule := 27, bits := [b] }, .use { rule := 29 },
      .use { rule := 24, bits := five (10 * w + 6) }, .use { rule := 28, bits := [a] }, .use { rule := 30 }]) ++
  [sumsOf 105 1, sumsOf 157 1]

def timesScript (S : Stages) (fs : List FStep) : Script := fun _ f =>
  let turned := fun (i : Nat) => Act.try [{ rule := 8, vars := locals [i, i + 1] }, { rule := 32 }]
  let state := fun (i : Nat) => Act.use { rule := 16, vars := locals [i, i + 1] ++ none :: locals [i + 3, i + 4, i + 5] }
  if f.id = S.digits then [[.use { rule := 11 }]]
  else if f.id = S.pick then
    match f.args.length with
    | 3 => [[.use { rule := 12 }]]
    | 5 => [[.use { rule := 13 }]]
    | _ => [[.use { rule := 14 }, .use { rule := 15, vars := locals [f.args.length] }]]
  else
    let p := (S.progs.lookup f.id).getD default
    match p.nIn, f.n with
    | 3, 7 => [[.inline, state 3]]
    | 6, 7 => [.inline :: chainActs 17 18 f p 1 false]
    | 8, 6 => [.inline :: turned 6 :: chainActs 17 18 f p 1 true ++ [.each { rule := 19 } Id.jacUVF 1]]
    | 4, 7 =>
      let l := ((fs.filter (·.id = S.pick)).map (·.base)).reverse
      [1, -1].map fun σ => .inline :: windowActs σ (l.getD 0 0) (l.getD 1 0) ++ [turned 0, state 4]
    | 4, 3 => [1, -1].map fun c => [.inline, .use { rule := 31, vars := locals [0, 1] ++ none :: locals [4, 5] ++ [some (.smul c (.var 6))] }]
    | _, _ => [[.inline]]

def timesJob : Job where
  nIn := 4
  init := [{ rep := 10, args := [.var 0] }, { rep := Id.jac, pt := [(1, 0)], args := [.var 1, .var 2, .var 3] }]
  first := [.use { rule := 6 }]
  rep := Id.jac

/-- The least and the greatest `oddNum k / 2`, at k = 2 and k = n − 2. -/
def lo : Nat := (2 ^ 521 - params521.n + 1) / 2
def hi : Nat := (2 ^ 521 + params521.n - 3) / 2

/-- No scalar is excepted. -/
def timesCheck (S : Stages) (fs : List FStep) (res : List Arith.Net.Lin) : Bool :=
  S.index.all (·.all aboveZero) &&
    timesJob.passes (timesCfg S) (timesScript S fs) fs res lo hi [⟨lo, 2 ^ 520 - 1, 520⟩, ⟨2 ^ 520, hi, 520⟩] 2 (1 - 2 ^ 521) []

end NistP.Routines.Ifma521

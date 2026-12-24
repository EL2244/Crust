import NistP.Models.Link.ReplaySound
import NistP.Models.P521Ifma512.MulRules
import NistP.Models.Specs.SlopeAdd
import NistP.Models.Specs.SlopeSub
import NistP.Models.Specs.SlopeAddSep
import NistP.Models.Specs.SlopeSubSep
import NistP.Models.Specs.SlopeAddSepSigned
import NistP.Models.Specs.SlopeSubSepSigned
import NistP.Models.Specs.JacNDiffSigned
import NistP.Models.Specs.JacNScale
import NistP.Models.Specs.JacNOpp
import NistP.Models.Specs.JacNOrd
import NistP.Models.Specs.JacW3JacN
import NistP.Models.Specs.JacNJacW3
import NistP.Models.Specs.DblModifiedThird4m4s
import NistP.Models.Specs.DblAheadSquaresFrame
import NistP.Models.Specs.MaddReadyToAheadFrame
import NistP.Models.Specs.MaddReadyLastFrame
import NistP.Models.Specs.JacnAsReady
import NistP.Models.Specs.AheadSquaresAsReady
/-!
# P-521, IFMA on 512-bit registers: the script for `[k]P`

`K` is odd; the bits of `x = K / 2` are the signs of the digits of `K = 2 x + 1 = 2 ^ 520 + ∑ ±2 ^ i`.
Stages: 1 chooses `K`, 2 is a doubling of the chain, 3 gives the indices and masks, 11 starts the ladder, 12 ends a doubling, adds
and begins the next doubling, 13 a doubling, 14 the last addition, 15 the end; the other stages below 16 are multiplications and carries.
-/
namespace NistP.Models.P521Ifma512
open NistP.Link NistP.Sched NistP.Arith.Net

/-- The stages that pick one of sixteen by the low four bits, and one of two by bit 63. -/
def pick16 : Nat := 2 ^ 20 + 4
def pick2 : Nat := 2 ^ 20 + 128 * 63 + 1

def odd16 : Table := ⟨16, [1, 2, 4, 8]⟩

def lem (sp : Link.Spec) : Rule := .virt noProg sp

/-- Rules 11 to 50. -/
def mulRules (τ : Bool) : List Rule :=
  [.real 1 (oddSpec τ), .real 3 digitSpec,                                                                  -- 11 12
    .real pick16 (pickAgain 21 perm 4), .real pick16 (pickIdx 21 perm 4),                                   -- 13 14
    .real pick2 (maskAgain ones 2), .real pick2 (pickMask ones 2), lem (selSign 2),                         -- 15 16 17
    Specs.jacN_jacW3.rule, Specs.dbl_modified_third_4m4s.rule, Specs.jacW3_jacN.rule, Specs.jacN_ord.rule,  -- 18 .. 21
    Specs.slope_add.rule, Specs.slope_add_sep.rule, Specs.slope_sub.rule, Specs.slope_sub_sep.rule,         -- 22 .. 25
    Specs.jacN_opp.rule, lem (mkTab 24 odd16 Id.jacN), lem (mkTabWith 24 25 odd16 Id.jacN),                 -- 26 27 28
    lem (pickAs 24 4 false), lem (pickAs 24 4 true), lem (pickAs 25 4 false), lem (pickAs 25 4 true),       -- 29 .. 32
    lem (lookBy 24 odd16 Id.jacN), lem (lookBy 25 odd16 Id.jacN), lem (takeSign Id.jacN),                   -- 33 34 35
    lem (pickRatio 24 4 false 26), lem (pickRatio 24 4 true 26), lem (pickRatio 25 4 false 26),             -- 36 37 38
    Specs.jacN_diff_signed.rule, Specs.slope_add_sep_signed.rule, Specs.slope_sub_sep_signed.rule,          -- 39 40 41
    lem (windowSign false), lem (windowSign true), Specs.jacN_scale.rule, Specs.jacn_as_ready.rule,         -- 42 .. 45
    Specs.madd_ready_to_ahead_frame.rule, Specs.dbl_ahead_squares_frame.rule,                               -- 46 47
    Specs.ahead_squares_as_ready.rule, Specs.madd_ready_last_frame.rule, lem (names 0 0)]                   -- 48 49 50

def mulEntries (k K : Nat) : List (Entry P521) :=
  [E.pick _, E.csign _, E.csel _, E.mask _, E.idx _ 21 perm, E.number _ 22 k, E.number _ 23 K,
    E.tab 24 odd16 (E.jacN _), E.tab 25 odd16 (E.jacN _), E.ratio _ 26, E.tw (E.jacN _), E.alias (E.csign _),
    E.jacW3 _, E.readySq _, E.aheadSq _]

def third : Int := (2 * params521.p + 1) / 3

/-- From the chain of doublings to the points of the windows; `picks` are the elements picked from tables. -/
def windowActs (picks : List Nat) : List Act :=
  let on := fun (o r : Nat) => ({ rule := r, glob := true, vars := [some (.var o)] } : Use)
  let bits := fun (r : Nat) (b : List Sel) => ({ rule := r, bits := b.map some } : Use)
  [.auto { over := Id.jacN, diff := 0, lift := 1, plus := 2, minus := 3, addSym := 4, subSym := 5,
           slopePlus := [22, 23], slopeMinus := [24, 25], near := false },
    .all { rule := 26 } Id.jacN 128, .use { rule := 27, pts := [some [(1, 0)]] },
    .use { rule := 28, pts := [some [(32, 0)]] }] ++
  picks.map (fun o => .try ([29, 30, 31, 32].map (on o) ++ [{ rule := 50 }])) ++
  picks.map (fun o => .try ([36, 37, 38].map (on o) ++ [{ rule := 50 }])) ++
  (List.range 52).flatMap (fun w =>
    [.use (bits 33 (five (10 * w))), .use (bits 35 [.bit (10 * w + 9), .bit (10 * w + 4)]),
      .use (bits 34 (five (10 * w + 5)))]) ++
  .auto { over := twId Id.jacN, diff := 39, lift := 50, plus := 50, minus := 50, addSym := 50, subSym := 50,
          slopePlus := [40], slopeMinus := [41], ghosts := 2, near := false, rounds := 1 } ::
  (List.range 52).map fun w => .use (bits (42 + w % 2) [.bit (10 * w + 9), .bit (10 * w + 4)])

/-- The entry `(3 x, 3 y)` in the local values 6 and 7 as a point over the scale. -/
def entryAct : Act :=
  .each { rule := 44, like := some (.var 6)
          vars := [none, none, none, some (.smul third (.var 6)), some (.smul (2 * third) (.var 7))] } Id.jacN 4

def mulScript (code : Code) : Script := fun i f =>
  let state := at' [0, 2, 4, 5, 1]
  let ready := Act.try [{ rule := 48, vars := at' [0, 2, 4, 5] }, { rule := 50 }]
  if f.id = pick16 then [[.try [{ rule := 13 }, { rule := 14 }]]]
  else if f.id = pick2 then [[.use { rule := 15 }], [.use { rule := 16 }, .use { rule := 17 }]]
  else match f.id with
  | 1 => [[.use { rule := 11 }]]
  | 2 => [[.inline, .use { rule := 19, max := 0 }, .use { rule := 21, vars := at' [1, 0, 3] }, .use { rule := 20 }]]
  | 3 => [[.use { rule := 12 }]]
  | 11 => [.inline :: windowActs (((code.steps.take i).filter (·.id = pick16)).map (·.base)) ++
      [.try ([1024, -1024].map fun c => { rule := 9, pts := [some [(c, 0)]], vars := [none, none, none] ++ at' [0, 1, 2] }),
        .use { rule := 45 }]]
  | 12 => [[.inline, ready, entryAct, .use { rule := 46, max := 0, vars := state ++ at' [6, 7] }]]
  | 13 => [[.inline, .use { rule := 47, max := 0, vars := state }]]
  | 14 => [[.inline, ready, entryAct, .use { rule := 49, max := 0, vars := state ++ at' [6, 7] }]]
  | 15 => [[.inline, .each { rule := 44, vars := [none, none, none, some (.var 4), some (.smul 2 (.var 5))] } Id.jacN 1,
      .use { rule := 7, vars := at' [4, 5, 6] }]]
  | _ => [[.inline]]

def mulJob : Job where
  nIn := 3
  init := [{ rep := 22, args := [.var 0] }, { rep := Id.jac, pt := [(1, 0)], args := [.var 1, .var 2, .const 1] }]
  first := [.use { rule := 6 }, .use { rule := 18, vars := [none, none, none, some (.const (-1))] }]
  rep := Id.jac

def mulCfg (code : Code) (τ : Bool) : Cfg :=
  code.cfg params521 (mulRules τ) [Id.jac, Id.jacN, twId Id.jacN, Id.jacW3, Id.readySq, Id.aheadSq]
    [odd16, tblScale 32 odd16]

def top : Nat := (params521.n + 18) / 2

/-- The case in which the result is negated (`τ`) or not; `K = n - 18` and `K = n` do not occur. -/
def mulCase (code : Code) (τ : Bool) : Bool :=
  mulJob.passes (mulCfg code τ) (mulScript code) code.steps code.res 0 top [⟨0, top, 520⟩] (sgn τ * 2) (sgn τ)
    [(params521.n - 18) / 2, params521.n / 2]

/-- Every step has as many arguments as its program has inputs. -/
def arities (code : Code) : Bool :=
  code.steps.all fun f => code.progs.all fun e => e.1 != f.id || f.args.length == e.2.nIn

def mulCheck (code : Code) : Bool := arities code && mulCase code false && mulCase code true

end NistP.Models.P521Ifma512

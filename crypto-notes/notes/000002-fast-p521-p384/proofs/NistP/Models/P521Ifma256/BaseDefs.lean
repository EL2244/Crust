import NistP.Models.Link.ReplaySound
import NistP.Models.P521Ifma256.Common
import NistP.Models.Specs.JacNNz
import NistP.Spec.CombCheck
/-!
# P-521, IFMA on 256-bit registers: rules and script for [k]G

The bits of `x = k + (2 ^ bits - 1 - n) / 2` are the signs of the digits of `2 k - n`, and the tables hold multiples of
`H = G / 2`.  Each of four lanes sums its entries by one program.  A *frame* is a denominator that several points share:
on the frame `f` the point `(x, y)` is held as `(x f ^ 2, y f ^ 3)`; the lanes end at a common scale.
-/
namespace NistP.Models.P521Ifma256
open NistP.Sched NistP.Link NistP.Arith.Net

/-- A comb: the number of signs; the tables, each with the scale of its entries; whether entries hold `2 y`; for each
lane the table lookups (table, bit positions from the top one on, whether the entry is taken negated); the rule for the
program of a lane, whose last argument is the product of the other lanes' denominators. -/
structure Comb where
  bits : Nat
  tabs : List (Table × Nat)
  twice : Bool
  lanes : List (List (Nat × List Nat × Bool))
  lane : Rule

def Comb.rep (B : Comb) : Nat := if B.twice then Id.jacN else Id.jac
def Comb.entry (B : Comb) : Entry P521 := if B.twice then E.jacN P521 else E.jac P521
def Comb.c (B : Comb) : Nat := (2 ^ B.bits - 1 - params521.n) / 2

def baseExt (B : Comb) (k : Nat) : List (Entry P521) :=
  [E.num P521, E.pick P521, E.csign P521, E.pickAt P521, E.scalar k, E.jac P521, E.jacN P521,
    E.jacUVF P521, E.tw (E.jac P521), E.tw (E.jacN P521)] ++
    B.tabs.zipIdx.map fun e => E.tab (100 + e.2) e.1.1 B.entry

def baseRules (S : Stages) (B : Comb) : List Rule :=
  [.real S.digits (digitSpec S id), lem rawSigns, lem (rawSign1 false),                  -- 0 1 2
    lem (resignBy B.rep 1 [.bit 0] [.bit 0] [.one]), lem (resignBy B.rep 1 [.bit 0] [.bit 0, .one] [.zero]),  -- 3 4
    lem (ofTw B.rep 3 true), lem (ofTw B.rep 3 false), B.lane, Specs.jacN_nz.rule,              -- 5 6 7 8
    Specs.jacN_jacUVF.rule, Specs.dbl_uvf_frame.rule, Specs.madd_uvf_frame.rule, Specs.jacN_jac.rule] ++ -- 9 10 11 12
  (List.range 9).map (fun t => .real S.pick (pickStage t)) ++                                   -- 13 + t
  (List.range 8).map (fun t => lem (rawPick t)) ++                                              -- 22 + t
  (List.range 16).map (fun t => lem (rawSigned (t / 2) (t % 2 == 1))) ++                        -- 30 + 2 t, 31 + 2 t
  B.tabs.zipIdx.map fun e => lem (lookBy (100 + e.2) e.1.1 B.rep)                               -- 46 + table

def baseCfg (S : Stages) (B : Comb) : Cfg where
  m := params521.p
  n := params521.n
  rules := baseRules S B
  progs := S.progs
  fin := [Id.jac, Id.jacN, Id.jacUVF]
  tables := ⟨1, []⟩ :: B.tabs.map (·.1)

/-- From the table lookups to the sums of the lanes; `k` local values are there before.  A first run of each lane's program with
1 for the other lanes' scales shows that its own scale is not zero. -/
def Comb.acts (B : Comb) (k : Nat) : List Act :=
  let n := (B.lanes.headD []).length
  let pts := fun (l : Nat) => (B.lanes.getD l []).zipIdx.map fun e => some [(sgn e.1.2.2, 1 + n * l + e.2)]
  let run := fun (l : Nat) (e : Expr) =>
    Act.use { rule := 7, pts := pts l, vars := List.replicate (2 * n) none ++ [some e] }
  let own := fun (l : Nat) => Expr.var (k + 4 * (l % 4) + 3)
  B.lanes.flatten.flatMap (fun e =>
    let b := e.2.1.map fun p => some (Sel.bit p)
    [.use { rule := 46 + e.1, bits := b }, .use { rule := if e.2.2 then 4 else 3, bits := b.take 1 },
      .use { rule := if e.2.2 then 6 else 5 }]) ++
  (List.range 4).flatMap (fun l => [run l (.const 1), .use { rule := 8 }]) ++
  (List.range 4).map fun l => run l (.mul (own (l + 1)) (.mul (own (l + 2)) (own (l + 3))))

def baseScript (S : Stages) (B : Comb) : Script := fun _ f =>
  let out := fun (r : Nat) => Act.use { rule := r, vars := locals [f.args.length] }
  if f.id = S.digits then [[.use { rule := 0 }]]
  else if f.id = S.pick then
    let t := (f.args.length - 1).log2
    if t = 1 then [1, 2].map fun r => [.use { rule := 14 }, out r]
    else [[.use { rule := 13 + t }, out (21 + t)], [.use { rule := 13 + t }, out (28 + 2 * t), out (29 + 2 * t)]]
  else
    match S.chain.lookup f.id, S.progs.lookup f.id with
    | some (n, add), some p => [.inline :: chainActs 10 11 f p n add]
    | _, some p =>
      if S.start.contains f.id then
        [.inline :: B.acts (f.args.length + f.n + p.nIn + p.lines.length) ++
          [.use { rule := 9, vars := [some (.var 3), some (.var 4), none, some (.var 6), some (.var 7), some (.var 8)] }]]
      else [[.inline]]
    | _, _ => []

/-- The stored form of a table of affine points at the scale `f`. -/
def Comb.stored (B : Comb) (f : Nat) (l : List (Nat × Nat)) : List Expr :=
  .const f :: l.map (fun e => .const (e.1 * f ^ 2 : Nat)) ++
    l.map fun e => .const ((if B.twice then 2 else 1) * e.2 * f ^ 3 : Nat)

def baseJob (B : Comb) (ls : List (List (Nat × Nat))) (res : List Arith.Net.Lin) : Job :=
  { nIn := 1
    init := { rep := 10, args := [.var 0] } :: B.tabs.zipIdx.map fun e =>
      { rep := 100 + e.2, pt := [(1, 0)], args := B.stored e.1.2 (ls.getD e.2 []) }
    last := [.use { rule := 12, glob := true, vars := (res.take 3).map fun l => some (linE l) }]
    rep := Id.jac }

/-- `A` is half the base point, `ls` are the entries of the tables, and the steps pass the check. -/
def baseCheck (S : Stages) (B : Comb) (A : Nat × Nat) (ls : List (List (Nat × Nat))) (fs : List FStep)
    (res : List Arith.Net.Lin) : Bool :=
  params521.isTables (B.tabs.map (·.1)) 2 A ls && B.tabs.all (fun e => e.2 % params521.p != 0) &&
    decide (params521.n < 2 ^ B.bits) && decide (B.tabs.length ≤ 900) &&
    (baseJob B ls res).passes (baseCfg S B) (baseScript S B) fs res (B.c + 1) (B.c + params521.n - 1)
      [⟨B.c + 1, 2 ^ (B.bits - 1) - 1, 520⟩, ⟨2 ^ (B.bits - 1), B.c + params521.n - 1, 520⟩] 2 (1 - 2 ^ B.bits) []

/-- Half the base point. -/
def halfG : Nat × Nat := (params521.mulAff ((params521.n + 1) / 2) (params521.gx, params521.gy)).getD (0, 0)

/-- The entries of the tables (checked by `baseCheck`). -/
def Comb.entries (B : Comb) : List (List (Nat × Nat)) :=
  B.tabs.map fun e =>
    let pt := fun (c : Int) => params521.mulInt c halfG
    let step := fun (l : List EPoint) (c : Int) => let d := pt (2 * c); l ++ l.map (params521.add · d)
    (e.1.low.foldl step [pt (e.1.entry 0)]).map (·.getD (0, 0))

/-- The table of a set of teeth, the top one first. -/
def tableOf (t : List Nat) : Table := ⟨2 ^ t.headD 0, t.tail.map (2 ^ ·)⟩

/-- The top tooth before the others. -/
def topFirst (t : List Nat) : List Nat := t.getLastD 0 :: t.dropLast

end NistP.Models.P521Ifma256

import NistP.Models.Vartime.P521Ifma512HalfRules
/-!
# P-521, IFMA on 512-bit registers: the script for `[u]A + [w]B + [t]G`

The number whose bits are read is `u + 2 ^ 263 + 2 ^ 300 w + 2 ^ 600 |low u| + 2 ^ 620 |low w|`.  The steps are followed twice: first their
equations are learnt; then, with `Z ≠ 0` and its consequences, the points.
-/
namespace NistP.Models.Vartime.P521Ifma512
open NistP.Link NistP.Sched NistP.Arith.Net NistP.Models.P521Ifma512

/-- The teeth of place `i` of `u` (`r = 0`) or `w` (`r = 1`), the top one first; place 51 is the sign of the low digit. -/
def teethAt (r i : Nat) : List Sel :=
  if i = 51 then .bit (300 * r + 8) :: List.replicate 4 (.nbit (300 * r + 8))
  else five (300 * r + 9 + 5 * i)

def topAt (r i : Nat) : Sel := (teethAt r i).headD .one

def lookAt (r i : Nat) : Look := ⟨odd16, [(1, r)], topAt r i, (teethAt r i).tail⟩

/-- What word `j` of the 304 indices and masks says; it is variable `v`. -/
def halfPat (j v : Nat) : Pat :=
  let i := window (j % 56 / 8) (j % 8)
  if j < 56 then { rep := 21, bits := teethAt 1 i, args := [.var v] }
  else if j < 112 then { rep := 21, bits := teethAt 0 i, args := [.var v] }
  else if j < 288 then
    { rep := 8, args := [.var v, .const ones]
      bits := if j < 168 then [topAt 1 i, topAt 0 i] else if j < 224 then [topAt 1 i, .one]
        else if j < 280 then [topAt 0 i, .one] else if j = 281 then [.one, topAt 0 51]
        else if j = 282 then [.one, topAt 1 51] else [.zero, .zero] }
  else if j < 296 then { rep := 82, bits := lowBits (j - 288), args := [.var v] }
  else { rep := 81, bits := lowBits (j - 296), args := [.var v, .const (j - 296 : Nat)] }

/-- The value of that word. -/
def halfVal (x j : Nat) : Nat :=
  let b := (halfPat j 0).bits.map (Sel.eval x)
  if j < 112 then perm.getD (place (b.headD false) b.tail) 0 else if j < 288 then (if parity b then ones else 0)
  else if j < 296 then which b else j - 296 + if any b then 8 else 0

/-- Variable `v` is the word with the number `t`: ten words of `u` and `w`, then the 48 results of the first stage. -/
def word (t v : Nat) : Pat := { rep := 90, args := [.var v, .const t] }

/-- A stage that makes indices and masks from the words `tags`; result `j` is word `no j` of the 304, if any. -/
def wordSpec (tags : List Nat) (n : Nat) (no : Nat → Option Nat) (keep : Bool) : Link.Spec where
  nArg := tags.length
  nOut := n
  abs := true
  pre := tags.zipIdx.map fun e => word e.1 e.2
  post := (List.range n).flatMap fun j => ((no j).map (halfPat · (tags.length + j))).toList ++
    if keep then [word (10 + j) (tags.length + j)] else []

def lowsNo (j : Nat) : Option Nat := if j / 8 = 2 then some 281 else if j / 8 = 3 then some 282 else none

def digitTags : List Nat := List.range 10 ++ List.range' 42 16

structure HalfIds where
  comb : Nat
  join : Nat
  lows : Nat
  uses : Nat
  digits : Nat
  /-- a number that no stage has -/
  free : Nat

/-- Rules 66 to 87, after those of the sum of two multiples. -/
def halfRules (s : HalfIds) : List Rule :=
  ((mul2Rules ⟨0, 0, s.join⟩ false).map fun r => match r with
    | .real i _ => if i < 16 then lem (names 0 0) else r
    | r => r) ++
  [.real s.comb (combSpec 80),                                                                         -- 66
    .real s.digits (wordSpec digitTags 280 some false), .real s.free assume, lem apartSigned, lem apartReady, lem unitSigned,   -- 67 .. 71
    .real pick16 pickWhich, lem chosen, .virt tripled chosenXyzz,                                      -- 72 73 74
    .virt Formulas.add_xyzz_12m2s.prog laneSum, lem laneUse, lem lanesPlus] ++                         -- 75 76 77
  (List.range 8).map (fun j => .real pick16 (pickUse j)) ++                                             -- 78 .. 85
  [.real s.lows (wordSpec [0, 5] 48 lowsNo true), .real s.uses (wordSpec (List.range' 10 16) 16 (fun j => some (288 + j)) false)]

def rowActs (picks : List Nat) : List Act :=
  let on := fun (o r : Nat) => ({ rule := r, glob := true, vars := [some (.var o)] } : Use)
  let bits := fun (r : Nat) (b : List Sel) => ({ rule := r, bits := b.map some } : Use)
  let plain := Act.auto { over := Id.jacN, diff := 0, lift := 1, plus := 2, minus := 3, addSym := 4, subSym := 5,
                          slopePlus := [22, 23], slopeMinus := [24, 25], near := false }
  [plain, .all { rule := 26 } Id.jacN 128, .use { rule := 27, pts := [some [(1, 0)]] },
    .use { rule := 28, pts := [some [(1, 1)]] }] ++
  picks.map (fun o => .try ([29, 30, 31, 32].map (on o) ++ [{ rule := 50 }])) ++
  picks.map (fun o => .try ([36, 37, 38].map (on o) ++ [{ rule := 50 }])) ++
  (List.range 52).flatMap (fun i =>
    [.use (bits 33 (teethAt 0 i)), .use (bits 35 [topAt 1 i, topAt 0 i]), .use (bits 34 (teethAt 1 i))]) ++
  .auto { over := twId Id.jacN, diff := 69, lift := 50, plus := 50, minus := 50, addSym := 50, subSym := 50,
          slopePlus := [40], slopeMinus := [41], ghosts := 2, near := false, rounds := 1 } ::
  (List.range 52).map (fun i => .use (bits 43 [topAt 1 i, topAt 0 i]))

/-- The low digits go into the lanes; `d` is the first word that chooses a point, `c` the first element of the comb's lanes. -/
def laneActs (code : Code) (d c : Nat) : List Act :=
  let by' := fun (w : Nat) => code.steps.filter fun f => f.id = pick16 ∧ f.args.head? = some (.var (d + w))
  let alt := fun (k i : Nat) => linE (((by' 0).getD k default).args.getD (1 + i) default)
  [.auto { over := Id.jacN, diff := 50, lift := 1, plus := 50, minus := 50, addSym := 50, subSym := 50,
           slopePlus := [50], near := false, rounds := 1 }] ++
  ([0, 1].map fun r => .try ([1, -1].map fun (e : Int) => { rule := 71, pts := [some [(e, r)]], bits := [some (topAt r 51)] })) ++
  ([0, 1, 2].map fun i => .each
    { rule := 44, glob := true, like := some (alt 0 i)
      vars := [none, none, none, some (.smul third (alt 0 i)), some (.smul (2 * third) (alt 1 i))] } Id.jacN 6) ++
  (List.range 8).flatMap (fun j =>
    let b := (lowBits j).map some
    [.use { rule := 73, glob := true, bits := b, vars := (by' j).map fun f => some (.var f.base) },
      .use { rule := 74, bits := b },
      .use { rule := 75, glob := true, bits := b, max := 0, vars := at' (List.range' (c + 4 * j) 4) },
      .use { rule := 76, bits := b }]) ++
  [.use { rule := 77 }]

def halfScript (s : HalfIds) (code : Code) : Script := fun i f =>
  let n := code.steps.length
  let find := fun (id : Nat) => ((code.steps.find? (·.id = id)).getD default).base
  if i < n then
    if f.id = s.comb then [[.use { rule := 66 }]] else if f.id = s.digits then [[.use { rule := 67 }]]
    else if f.id = s.lows then [[.use { rule := 86 }]] else if f.id = s.uses then [[.use { rule := 87 }]]
    else if f.id = pick16 then [[.try ([13, 14, 72, 78, 79, 80, 81, 82, 83, 84, 85].map fun r => { rule := r })]]
    else if f.id = pick2 then mulScript code i f else [[.inline]]
  else if i = n then [[.use { rule := 68 }, .spread]]
  else
    let sum := fun (r : Nat) => [[.use { rule := 48, vars := at' [0, 2, 4, 5] }, entryAct,
        .use { rule := 70, vars := at' [0, 2, 4, 5, 1, 6, 7] }, .use { rule := r, max := 0, vars := at' [0, 2, 4, 5, 1, 6, 7] }],
      [entryAct, .use { rule := 70, vars := at' [0, 2, 4, 5, 1, 6, 7] },
        .use { rule := r, max := 0, vars := at' [0, 2, 4, 5, 1, 6, 7] }]]
    let dbl := [Act.use { rule := 19, max := 0, vars := at' [1, 0, 3, 2] }, .use { rule := 20 }]
    if f.id = s.join then (mul2Script ⟨0, 0, s.join⟩ code i f).map (·.tail)
    else match f.id with
    | 2 => [dbl, .use { rule := 9, pts := [some [(1, 1)]], vars := [none, none, none] ++ at' [1, 0, 3] } ::
        .use { rule := 18, vars := at' [1, 0, 3, 2] } :: dbl]
    | 12 => if i ≠ n + 1 + code.steps.findIdx (·.id = 12) then sum 46 else
      [rowActs ((code.steps.filter (·.id = pick16)).map (·.base)) ++ laneActs code (find s.uses) (find s.comb) ++
        .each { rule := 44, like := some (.var 0)
                vars := [none, none, none, some (.smul (-4 * third) (.var 0)), some (.smul (-32) (.var 5))] } Id.jacN 6 ::
        .use { rule := 45 } :: (sum 46).getLastD []]
    | 13 => [[.use { rule := 47, max := 0, vars := at' [0, 2, 4, 5, 1] }]]
    | 14 => sum 53
    | _ => []

/-- The points are `A, R`, then the look-ups of `A` and those of `R`; the inputs are five words of `u`, five of `w`, `t`,
and `2 y, x` of both points. -/
def halfSpec : Link.Spec where
  nArg := 15
  nOut := 3
  nPt := 2
  abs := true
  looks := (List.range 52).map (lookAt 0) ++ (List.range 52).map (lookAt 1)
  pre := (List.range 10).map (fun i => word i i) ++ [{ rep := 28, args := [.var 10] },
    { rep := Id.jacN, pt := [(1, 1)], args := [.var 14, .var 13, .const 1] },
    { rep := Id.jacN, pt := [(1, 0)], args := [.var 12, .var 11, .const 1] },
    { rep := 83, pt := [(1, 53)] }, { rep := 84, pt := [(1, 105)] }]
  forbid := [[(1, 0)], [(1, 1)]]
  post := [{ rep := 72, args := vars 15 3
             pt := (256 * 32 ^ 51, 1) :: (List.range 51).flatMap fun i => [(256 * 32 ^ i, 2 + i), (256 * 32 ^ i, 54 + i)] }]

def halfSteps (s : HalfIds) (code : Code) : List FStep :=
  code.steps ++ ⟨s.free, [code.res.getD 2 default], 0, 0⟩ :: code.steps

def halfCfg (s : HalfIds) (code : Code) : Cfg := { mulCfg code false with rules := common ++ halfRules s ++ code.extra }

def halfFirst : List Act := [.use { rule := 18, vars := [none, none, none, some (.const (-1))] }]

def halfLast (code : Code) : List Act := (mul2Job code).last

def halfCheck (s : HalfIds) (code : Code) : Bool :=
  arities code && code.steps.all (·.id != s.free) && code.progs.all (·.1 != s.free) && code.res.length == 3 &&
    !([s.comb, s.digits, s.lows, s.uses, pick16, pick2].contains s.free) &&
    halfSpec.check (halfCfg s code) (halfScript s code) halfFirst (halfLast code) (halfSteps s code) code.res

end NistP.Models.Vartime.P521Ifma512

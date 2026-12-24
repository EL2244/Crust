import NistP.Models.Link.ReplaySound
import NistP.Models.P521Ifma256.Common
import NistP.Models.Specs.AffJacN
import NistP.Models.Specs.P521Ifma256WindowsTables
import NistP.Models.Specs.DifferenceOnFrameSigned
import NistP.Models.Specs.JacDiffSigned
import NistP.Models.Specs.LiftOnFrame
/-!
# P-521, IFMA on 256-bit registers: rules and script for [k]P

`K` is `k` or `n - k`, below `2 ^ 520`; the bits of `x = K / 2` are the signs of the digits `±2 ^ i`, `i < 519`, of
`K ||| 1 = 2 x + 1`; the digit `2 ^ 519` is always positive.
The four cases (`K = n - k` or not, `K` even or odd) are checked one by one.
-/
namespace NistP.Models.P521Ifma256
open NistP.Sched NistP.Link NistP.Arith.Net

/-- The number whose bits the method reads: `K`, and above it the top word of `k`. -/
def mulX (k : Nat) : Nat := (makeShort 520 params521.n k).1 + 2 ^ 576 * (k >>> 512)

def selOf (b : Bool) : Sel := if b then .one else .zero

/-- Bits of `mulX k` as bits of `K / 2`, if `flip` says that `K = n - k` and `odd` that `K` is odd. -/
def mulSel (flip odd : Bool) : Sel → Sel
  | .bit i => if i = 0 then selOf odd else if i = 584 then selOf flip else .bit (i - 1)
  | .nbit i => if i = 0 then selOf !odd else if i = 584 then selOf !flip else .nbit (i - 1)
  | s => s

def selOk : Sel → Bool
  | .bit i | .nbit i => i < 520 || i == 584
  | _ => true

/-- The odd multiples 1, 3, .., 31. -/
def odd16 : Table := ⟨16, [1, 2, 4, 8]⟩

/-- The statements in use.  Tables 11 and 12 hold the odd multiples of `P` and of `-32 P`. -/
def mulExt (k : Nat) : List (Entry P521) :=
  [E.num P521, E.pick P521, E.csign P521, E.pickAt P521, E.scalar k, E.aff P521, E.jac P521, E.jacN P521,
    E.jacUVF P521, E.tw (E.jac P521), E.tw (E.jacN P521), E.alias (E.tw (E.jac P521)),
    E.tab 11 odd16 (E.jac P521), E.tab 12 odd16 (E.jac P521)]

/-- For each of `n` inputs the product of the others, then the product of all. -/
def others (n : Nat) : Slp :=
  ⟨n, (List.range (n + 1)).map (fun i => if i = 0 then .const 1 else .mul (.var (n + i - 1)) (.var (i - 1))) ++
    (List.range (n + 1)).map (fun i => if i = 0 then .const 1 else .mul (.var (2 * n + i)) (.var (n - i))) ++
    (List.range n).map fun i => .mul (.var (n + i)) (.var (3 * n - i)),
    List.range' (3 * n + 2) n ++ [2 * n]⟩

def mulRules (S : Stages) (flip odd : Bool) : List Rule :=
  [.real S.digits (digitSpec S (mulSel flip odd)),                                              -- 0
    .real S.pick (pickStage 1), .real S.pick (pickStage 2), .real S.pick (pickStage 5),         -- 1 2 3
    lem (rawPick 4), lem rawSigns, lem (rawSign1 false), lem rawSign2,                   -- 4 5 6 7
    lem (pickConst [.zero] 2 0), lem (pickConst [.one] 2 1),                                    -- 8 9
    lem (pickConst [selOf odd, selOf flip] 4 (odd.toNat + 2 * flip.toNat)),                     -- 10
    lem (pickConst [selOf flip, selOf odd] 4 (flip.toNat + 2 * odd.toNat)),                     -- 11
    Specs.aff_jacN.rule, Specs.jacN_jacUVF.rule, Specs.dbl_uvf_frame.rule, Specs.madd_uvf_frame.rule,  -- 12 13 14 15
    Specs.p521_ifma256_windows_tables.rule, Specs.difference_on_frame_signed.rule,        -- 16 17
    lem (mkTab 11 odd16 Id.jac), lem (mkTab 12 odd16 Id.jac),                                   -- 18 19
    lem (lookBy 11 odd16 Id.jac), lem (lookBy 12 odd16 Id.jac),                                 -- 20 21
    lem (resign' Id.jac 2 [.bit 1] [.bit 0, .bit 1, .one] [.bit 0]),                            -- 22
    lem (resign' Id.jac 2 [.bit 1] [.bit 1, .bit 0, .one] [.bit 0]),                            -- 23
    lem (scaleBy 11 4 false 1 5 none), lem (scaleBy 12 4 false (-1) 5 none),                    -- 24 25
    lem (scaleBy 11 4 true 1 6 (some [.bit 5, .bit 0, .one])),                                  -- 26
    lem (scaleBy 11 4 true 1 6 (some [.bit 0, .bit 5, .one])),                                  -- 27
    lem (resignBy Id.jacN 1 [.bit 0] [.bit 0] [.one]),                                          -- 28
    lem (resignBy Id.jacN 1 [.bit 0] [.bit 0, .one] [.zero]),                                   -- 29
    lem (ofTw Id.jacN 3 true), lem (ofTw Id.jacN 3 false),                                      -- 30 31
    Specs.jacN_neg.rule, Specs.jacN_jac.rule, Specs.jac_diff_signed.rule,                       -- 32 33 34
    .virt ⟨5, [.sub (.var 0) (.var 3)], [0, 1, 3, 4, 5]⟩ (values Specs.jac_diff_signed.spec 5),  -- 35
    .virt (others 52) (values { nArg := 52, post := [] } 53), Specs.lift_on_frame.rule]         -- 36 37

def mulCfg (S : Stages) (flip odd : Bool) : Cfg where
  m := params521.p
  n := params521.n
  rules := mulRules S flip odd
  progs := S.progs
  fin := [Id.jac, Id.jacN, Id.jacUVF]
  tables := [⟨1, []⟩, odd16, tblScale (-32) odd16]

/-- The five teeth from place `p` on, the top one first. -/
def teeth (p : Nat) : List Sel :=
  (if p + 4 = 519 then .one else .bit (p + 4)) :: (List.range 4).map fun j => .bit (p + j)

def withBits (r : Nat) (b : List Sel) : Use := { rule := r, bits := b.map some }

/-- From the ten doublings to the points of the 52 digits. -/
def windowActs (k : Nat) : List Act :=
  let top := fun (p : Nat) => (teeth p).headD .one
  [.use { rule := 16, pts := [1, 4, -8, 16, -32, -128, 256, -512, 1024, -512].map fun c => some [(c, 0)] },
    .use { rule := 18, pts := [some [(1, 0)]] }, .use { rule := 19, pts := [some [(-32, 0)]] }] ++
  (List.range 52).flatMap (fun w =>
    let a := 10 * w + 5
    let b := 10 * w
    [.use (withBits 20 (teeth b)), .try [withBits 22 [top a, top b], withBits 23 [top a, top b]],
      .use (withBits 21 (teeth a)), .use (withBits 24 (teeth b)), .use (withBits 25 (teeth a)),
      .try [withBits 26 (teeth b ++ [top a]), withBits 27 (teeth b ++ [top a])]]) ++
  (List.range 52).flatMap (fun w =>
    [.use (withBits 34 [top (10 * w + 5)]), .use (withBits 35 [top (10 * w + 5)])]) ++
  .use { rule := 36, vars := locals ((List.range 52).map fun w => k + 70 + 5 * w) } ::
  .use { rule := 37, pts := [some [(1, 0)]], vars := [none, none, some (.var (k + 378))] } ::
  (List.range 52).map (fun w => .use { withBits 17 [top (10 * w + 5)] with
    vars := locals (List.range' (k + 66 + 5 * w) 4 ++ [k + 326 + w, k + 378]) }) ++
  .use { rule := 30 } :: .use { rule := 32 } ::
  (List.range 51).flatMap fun w =>
    [.use (withBits (if w % 2 = 0 then 29 else 28) [top (10 * w + 5)]), .use { rule := if w % 2 = 0 then 31 else 30 }]

def pickPlans (f : FStep) : List (List Act) :=
  let out := fun (r : Nat) => Act.use { rule := r, vars := locals [f.args.length] }
  match f.args.length with
  | 3 => [8, 9, 5, 6].map fun r => [.use { rule := 1 }, out r]
  | 5 => [10, 11, 7].map fun r => [.use { rule := 2 }, out r]
  | _ => [[.use { rule := 3 }, out 4]]

/-- `first` is the number of the step that starts the ten doublings, `last` that of the last addition, which counts for even `K` only. -/
def mulScript (S : Stages) (odd : Bool) (first last : Nat) : Script := fun i f =>
  if f.id = S.digits then [[.use { rule := 0 }]]
  else if f.id = S.pick then pickPlans f
  else if S.start.contains f.id then
    let u := Act.use { rule := 13, vars := [some (.var 3), some (.var 4), none, some (.var 6), some (.var 7), some (.var 8)] }
    let p := (S.progs.lookup f.id).getD default
    if i = first then [[.inline, u]] else [.inline :: windowActs (f.args.length + f.n + p.nIn + p.lines.length) ++ [u]]
  else
    match S.chain.lookup f.id, S.progs.lookup f.id with
    | some (n, add), some p => if i = last ∧ odd then [] else [.inline :: chainActs 14 15 f p n add]
    | _, _ => [[.inline]]

def lastAdd (S : Stages) (fs : List FStep) : Nat :=
  fs.length - 1 - fs.reverse.findIdx fun f => ((S.chain.lookup f.id).map (·.2)).getD false

def mulJob (flip odd : Bool) (res : List Arith.Net.Lin) : Job :=
  let r := fun (i : Nat) => linE (res.getD i default)
  { nIn := 3
    init := [{ rep := 10, args := [.var 0] }, { rep := Id.aff, pt := [(1, 0)], args := [.var 1, .var 2] }]
    first := [.use { rule := 12 }]
    last := (if flip = odd then [] else
        [.use { rule := 32, glob := true, vars := [some (r 0), some (.smul 2 (r 1)), some (r 2)] }]) ++
      [.use { rule := 33, glob := true, vars := [some (r 0), some (r 1), some (r 2)] }]
    rep := Id.jac }

/-- The check of one case. -/
def mulCase (S : Stages) (fs : List FStep) (res : List Arith.Net.Lin) (flip odd : Bool) : Bool :=
  (mulJob flip odd res).passes (mulCfg S flip odd) (mulScript S odd (fs.findIdx (S.start.contains ·.id)) (lastAdd S fs)) fs res
    (if odd then 0 else 1) (2 ^ 519 - 1) [⟨if odd then 0 else 1, 2 ^ 519 - 1, 519⟩]
    (sgn flip * 2) (sgn flip * odd.toNat) []

def mulCheck (S : Stages) (fs : List FStep) (res : List Arith.Net.Lin) : Bool :=
  S.index.all (·.all selOk) && mulCase S fs res false false && mulCase S fs res false true &&
    mulCase S fs res true false && mulCase S fs res true true

end NistP.Models.P521Ifma256

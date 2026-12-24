import NistP.Arith.Hint.Field
import Isa.Word.Text
import NistP.Word.Table
import NistP.Spec.Params
/-!
# A text form of arithmetic specifications

    spec NAME FUNCTION MODULUS        numbers: 12, 0xff, 3*2^58-3, 2^521-1; MODULUS also p384 n384 p521 n521
    in range LO HI : I J ...          ranges of input words (default 0 .. 2^64-1)
    in sum LO HI : I*W J*W ...        range of a weighted sum (LO = HI: the first word is determined by the others)
    in elem I*W J*W ...               an element; or: in elem rK I0 I1 ... (weights 2^(K i)), optionally sC first (all times C)
    in rel LO HI : EXPR               range of a polynomial in the words (vI: word I)
    in dvd D : EXPR                   D divides the polynomial
    out range | out sum | out elem    the same for results; ranges that are not given are inferred
    line EXPR                         prefix form: + - * with two operands, sq, neg, vN, numbers; lines define vN in order
    outs N ...                        results of the program; without 'outs' the program is inferred
    opt lowAtomise N | samples N | lpWork N | lateRel | atomLo | keepInputs | given     settings of the search
    use NAME ...                      specifications of called functions
    end
-/
namespace NistP.Arith.Hint
open Isa NistP.Word Isa.Word

def parseTerm (s : String) : Except String Int := do
  let mut r : Int := 1
  for f in s.splitOn "*" do
    match f.splitOn "^" with
    | [a, b] => r := r * ((← parseNat a) ^ (← parseNat b) : Nat)
    | [a] =>
      if a.startsWith "0x" then
        let some v := parseHex (a.drop 2).toString | throw s!"bad number {a}"
        r := r * v
      else match a with
        | "p384" => r := r * (2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1)
        | "p521" => r := r * (2 ^ 521 - 1)
        | "n384" => r := r * 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
        | "n521" => r := r * 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409
        | _ => r := r * (← parseNat a)
    | _ => throw s!"bad number {s}"
  pure r

def parseInt (s : String) : Except String Int := do
  let mut r : Int := 0
  for a in s.splitOn "+" do
    let mut first := true
    for b in a.splitOn "-" do
      if b ≠ "" then
        let x ← parseTerm b
        r := if first then r + x else r - x
      first := false
  pure r

def parseFe (ws : List String) : Except String Fe := do
  let (c, ws) ← match ws with
    | w :: r => if w.startsWith "s" then pure (← parseInt (w.drop 1).toString, r) else pure (1, ws)
    | [] => pure (1, ws)
  match ws with
  | w :: r =>
    if w.startsWith "r" then
      let k ← parseNat (w.drop 1).toString
      return ← ((List.range r.length).zip r).mapM fun (i, x) => do pure (← parseNat x, c * pow2 (k * i))
  | [] => pure ()
  ws.mapM fun w => do
    match w.splitOn "*" with
    | [i] => pure (← parseNat i, c)
    | i :: r => pure (← parseNat i, c * (← parseInt ("*".intercalate r)))
    | [] => throw "empty"

partial def parseExpr : List String → Except String (NistP.Expr × List String)
  | [] => throw "expression ends early"
  | w :: r => do
    let two := fun (k : NistP.Expr → NistP.Expr → NistP.Expr) => do
      let (a, r) ← parseExpr r; let (b, r) ← parseExpr r; pure (k a b, r)
    match w with
    | "+" => two .add
    | "-" => two .sub
    | "*" => two fun a b => match a with | .const c => .smul c b | _ => .mul a b
    | "sq" => let (a, r) ← parseExpr r; pure (.sq a, r)
    | "neg" => let (a, r) ← parseExpr r; pure (.neg a, r)
    | _ => if w.startsWith "v" then pure (.var (← parseNat (w.drop 1).toString), r) else pure (.const (← parseInt w), r)

structure Job where
  name : String
  fn : String
  spec : Spec
  infer : Bool := true
  uses : List String := []
  opts : Opts := {}
  given : Bool := false
  deriving Inhabited

def addSide (d : Side) : List String → Except String Side
  | "range" :: lo :: hi :: ":" :: r => do
      let g : Rng := ⟨← parseInt lo, ← parseInt hi⟩
      pure { d with words := d.words ++ (← r.mapM fun i => do pure (← parseNat i, g)) }
  | "sum" :: lo :: hi :: ":" :: r => do pure { d with sums := d.sums ++ [(← parseFe r, ⟨← parseInt lo, ← parseInt hi⟩)] }
  | "rel" :: lo :: hi :: ":" :: r => do pure { d with rels := d.rels ++ [((← parseExpr r).1, ⟨← parseInt lo, ← parseInt hi⟩)] }
  | "dvd" :: k :: ":" :: r => do pure { d with dvds := d.dvds ++ [((← parseExpr r).1, ← parseInt k)] }
  | "elem" :: r => do pure { d with elems := d.elems ++ [← parseFe r] }
  | l => throw s!"bad line {l}"

def parseJobs (text : String) : Except String (Array Job) := do
  let mut res := #[]
  let mut j : Job := default
  for line in text.splitOn "\n" do
    let ws := ((line.splitOn "#").head!.splitOn " ").filter (· ≠ "")
    match ws with
    | [] => pure ()
    | ["spec", n, f, m] => j := { name := n, fn := f, spec := ⟨(← parseInt m).toNat, default, default, ⟨0, [], []⟩⟩ }
    | "in" :: r => j := { j with spec := { j.spec with inp := ← addSide j.spec.inp r } }
    | "out" :: r => j := { j with spec := { j.spec with out := ← addSide j.spec.out r } }
    | "line" :: r => j := { j with spec := { j.spec with prog := { j.spec.prog with lines := j.spec.prog.lines ++ [(← parseExpr r).1] } } }
    | "outs" :: r => j := { j with infer := false, spec := { j.spec with prog := { j.spec.prog with outs := ← r.mapM parseNat } } }
    | ["opt", "lowAtomise", n] => j := { j with opts := { j.opts with lowAtomise := ← parseNat n } }
    | ["opt", "samples", n] => j := { j with opts := { j.opts with samples := ← parseNat n } }
    | ["opt", "lpWork", n] => j := { j with opts := { j.opts with lpWork := ← parseNat n } }
    | ["opt", "lateRel"] => j := { j with opts := { j.opts with lateRel := true } }
    | ["opt", "sameRounding"] => j := { j with opts := { j.opts with sameRounding := true } }
    | ["opt", "keepInputs"] => j := { j with opts := { j.opts with keepInputs := true } }
    | "opt" :: "zero" :: r => j := { j with opts := { j.opts with zero := ← r.mapM parseNat } }
    | ["opt", "atomLo"] => j := { j with opts := { j.opts with atomLo := true } }
    | ["opt", "given"] => j := { j with given := true }
    | "after" :: _ => pure ()
    | "use" :: r => j := { j with uses := j.uses ++ r }
    | ["end"] => res := res.push { j with spec := { j.spec with prog := { j.spec.prog with nIn := j.spec.inp.elems.length } } }
    | l => throw s!"bad line {l}"
  pure res

def numText (x : Int) : String :=
  if x.natAbs < 1000 then toString x
  else if x.natAbs &&& (x.natAbs - 1) = 0 then (if x < 0 then "-" else "") ++ s!"2^{x.natAbs.log2}" else hexI x

def exprText : NistP.Expr → String
  | .var i => s!"v{i}"
  | .const c => numText c
  | .add a b => s!"+ {exprText a} {exprText b}"
  | .sub a b => s!"- {exprText a} {exprText b}"
  | .mul a b => s!"* {exprText a} {exprText b}"
  | .smul c a => s!"* {numText c} {exprText a}"
  | .neg a => s!"neg {exprText a}"
  | .sq a => s!"sq {exprText a}"

def sideText (t : String) (d : Side) : String :=
  let fe := fun (e : Fe) => String.join (e.map fun x => s!" {x.1}*{numText x.2}")
  String.join (d.words.map fun (i, r) => s!"{t} range {numText r.lo} {numText r.hi} : {i}\n") ++
  String.join (d.sums.map fun (e, r) => s!"{t} sum {numText r.lo} {numText r.hi} :{fe e}\n") ++
  String.join (d.rels.map fun (e, r) => s!"{t} rel {numText r.lo} {numText r.hi} : {exprText e}\n") ++
  String.join (d.dvds.map fun (e, k) => s!"{t} dvd {numText k} : {exprText e}\n") ++
  String.join (d.elems.map fun e => s!"{t} elem{fe e}\n")

def jobText (j : Job) (s : Spec) : String :=
  s!"spec {j.name} {j.fn} {numText s.m}\n" ++ (if j.uses.isEmpty then "" else s!"use {" ".intercalate j.uses}\n") ++
    sideText "in" s.inp ++ sideText "out" s.out ++
    String.join (s.prog.lines.map fun e => s!"line {exprText e}\n") ++
    "outs" ++ String.join (s.prog.outs.map fun i => s!" {i}") ++ "\nend\n"

partial def tableFn (t : Array (String × Option Fn)) (i : Nat) (x : List W) : List W :=
  match t[i]? with
  | some (_, some f) => let v := nodeArray (tableFn t) f x; f.outs.map (·.eval (lookup v))
  | _ => []

/-- `arith FUNCTIONS SPECS [NAME..]`: searches and checks; prints the completed specifications. -/
def cli (args : List String) : IO UInt32 := do
  let fnFile :: specFile :: only := args | IO.eprintln "arith FUNCTIONS SPECS [NAME..]"; return 2
  let t ← IO.ofExcept (parseTable (← IO.FS.readFile fnFile))
  let jobs ← IO.ofExcept (parseJobs (← IO.FS.readFile specFile))
  let mut done : List (String × Nat × Spec) := []
  let mut bad := 0
  for j in jobs do
    let some i := t.findIdx? (·.1 == j.fn) | throw (IO.userError s!"no function {j.fn}")
    let some f := t[i]!.2 | throw (IO.userError s!"no body for {j.fn}")
    if !only.isEmpty && !only.contains j.name && !j.infer then done := (j.name, i, j.spec) :: done; continue
    let calls := j.uses.filterMap (done.lookup ·)
    let t0 ← IO.monoMsNow
    match search j.spec j.infer calls (tableFn t) f { j.opts with verbose := (← IO.getEnv "ARITH_V").isSome } with
    | .error e => bad := bad + 1; IO.println s!"# {j.name}: FAILED: {e.take 3000}"
    | .ok r =>
      for l in r.log.extract 0 40 do IO.println s!"# {l.take 600}"
      let t1 ← IO.monoMsNow
      let ok := r.complete && check r.spec calls f r.cert r.final
      IO.println s!"# {j.name}: {if ok then "CHECKED" else "NOT PROVED"}"
      let t2 ← IO.monoMsNow
      IO.println s!"# search {t1 - t0} ms, check {t2 - t1} ms"
      IO.print (jobText j r.spec)
      if ok then done := (j.name, i, r.spec) :: done else bad := bad + 1
  pure (if bad = 0 then 0 else 1)

end NistP.Arith.Hint

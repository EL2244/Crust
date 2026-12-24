import Advice.Common
import TowerChecks.PlainFromModel
/-! rounds IMAGE : prints the rounds of each protocol, as Lean's references have them for this circuit file.
A line 'round P words coins bits' is a challenge, after that many words of 16 bytes (8 for lanes); 'open P tree columns words' reads columns;
'level P R l n k t gq gf pins' is a commitment level with its certificate's verdict. -/
open TowerProofs TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes TowerProofs.SliceQuantum ReferenceVerifier CompiledCircuits Advice

def ofRef (name : String) (ref : List Ins) : IO Unit := do
  let mut words := 0
  for i in ref do
    match i with
    | .snd _ n => words := words + n
    | .coin g _ n => IO.println s!"round {name} {words} {n} {g}"; words := 0
    | .opn l nw qs _ => IO.println s!"open {name} {l} {qs.length} {nw}"
    | _ => pure ()

/-- the ground bits that the check of a message's last step tests -/
def ground : Ins → Option ℕ
  | .chk (.view m (.var _)) => some (m.countP (· ≠ 0))
  | _ => none

def ofLeaf (name : String) (s : NL) : IO Unit := do
  let z := s.run (0, 0)
  let mut bits := z.2.2.2.filterMap ground
  let mut lanes := 0
  for e in z.2.2.1 do
    match e with
    | .step a _ =>
      lanes := lanes + (a.take s.ML).countP (· = none)
      if a[s.ML]? = some none then IO.println s!"round {name} {lanes} 8 {bits.headD 0}"; bits := bits.tail; lanes := 0
    | .seed _ => IO.println s!"seed {name}"
    | .qry _ _ nw .. => IO.println s!"open {name} 0 1 {nw}"
    | _ => pure ()
  let n := s.t * 2 ^ s.nb
  IO.println s!"leaf {name} k {s.kd} n {n} polynomials {8 * s.CX + 20} rho {s.rho} A {bestA s.mx n s.t s.gq} t {s.t} gq {s.gq} blocks {s.NB} words {44 + s.nwd}"

def ofLevels (name : String) (f : Fmt) (c : (LvC ⊕ UdC) × List LvC) : IO Unit := do
  let row := fun (x : LvC ⊕ UdC) => match x with
    | .inl p => ([p.R, p.R + p.nv, p.n, p.k, p.t, p.gq, p.gf + p.X], p.ok)
    | .inr p => ([p.R, p.R + p.nv, p.n, p.k, p.t, p.gq, p.gf + p.X], decide p.ok)
  for (x, q) in (c.1 :: c.2.map .inl).zip f.lv do
    let r := row x
    IO.println s!"level {name} {" ".intercalate (r.1.map toString)} {q.np} {r.2}"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (.userError "rounds IMAGE")
  let m ← IO.FS.readBinFile file
  let I := opn m
  for j in [0, 1] do ofLeaf (if j = 0 then "V" else "S") { nlOf (shpLane m j) (sec m (7 + 11 * j)) with CB := cbQ }
  let k : Vk := { I.v with f := TL.nF { fmtK (sec m 3) with ns := I.nb } }
  ofRef "batch" k.ref
  ofLevels "batch" k.f (levels I 0)
  IO.println s!"schedule tests {k.schedB} stages {k.DM} lengths {" ".intercalate ((List.range k.DM).reverse.map fun l => toString (k.cov (l + 1) 1).size)} calls {k.P.ncall}"
  for i in List.range' I.ns (I.nf - I.ns) do
    ofRef s!"top{i - I.ns}" ((I.gd (fun _ _ => 0) i).ref ())
    ofLevels s!"top{i - I.ns}" (I.f0 i) (levels I (1 + i))
  let S := Kit.c4.child
  let t := HiddenChild.text S
  for r in HiddenChild.rounds t.sp [] do
    IO.println s!"round history {r.1.length} {r.2.sq.length} {r.2.g}"
    if !r.2.ix.isEmpty then IO.println s!"open history {r.2.l} {(r.2.ix.map (·.qs.length)).sum} {t.nw r.2.l}"
  IO.println s!"steps history {t.sp.length}"
  for (x, l) in S.lv.zipIdx do IO.println s!"level history {x.1} {S.m l} {x.2.1 * 2 ^ x.2.2.1} {S.k l} {x.2.1} {x.2.2.2}"

import Transfer.Signs
import NistP.Small.Check.RoutineA64
/-! # The way of a call through the guards (checks; proved in Ways.lean) -/
namespace Compose.Arm
open Isa Isa.Core Isa.Sym NistP.Word NistP.Small NistP.Small.A64
open Isa.A64 (xLoc spLoc)

def ghosts (Z : Plan) (nD : Nat) (g : NistP.Small.Call) : List (Place × Val) := [(.reg gF, .c 3), (.reg gS, .ptr nD (.ofNat 64 (g.stack - Z.depth)))]

/-- On the guarded text v the call gets to autiasp with the return address in x30 and the caller's sp. -/
def gets (Z : Plan) (v p : Program) (d : Done) (over : Bool) (x : Body) (g : NistP.Small.Call) (dit : W) : Bool :=
  let nD := p.data.length
  let l := lean g (aapcs dit) nD x.words true 0 d.uses.reverse
  let j := { l with pre := ghosts Z nD g ++ l.pre }
  Nat.ble Z.depth g.stack && Z.entries.contains g.entry && !Z.sites.any (·.back == g.entry) && (l.pre.lookup (.reg gS)).isNone && (l.pre.lookup (.reg gF)).isNone &&
  foundOk (fun _ => ((stepsUntil v j (.code (store p))).getD 0, (stepsUntil v j (.code Z.leave)).getD 0)) fun n =>
    (if over then check2 v j (nD + 6) [nD + 4, nD + 5] n.1 (n.2 - n.1) else check v { j with steps := n.2 }).any fun r => d.calls r.2 && r.1.exit == .code Z.leave &&
      r.1.post.lookup (.reg (xLoc 30)) == some (.inp g.nArg) && r.1.post.lookup (.reg spLoc) == some (.ptr nD (.ofNat 64 g.stack))

def told (j : Job) : Job := { j with pre := (.reg gS, (j.pre.lookup (.reg spLoc)).getD .any) :: j.pre }

/-- What lies between entry and end is found with the units d₀ and checked once, on v0; the rest on the text of the mode. -/
def passes (Z : Plan) (p v0 v8 v16 v24 : Program) (U : Setup) (d₀ d : Done) (D : Dump) (ms : List Mode) (k : NistP.Small.A64.Kind) (run : Dump → Run) : Bool :=
  let d := k.units d
  foundOk (fun _ => let x := (findBody p U (k.units d₀) k.over (run (forMode D (ms.headD default).1)) (ms.headD default).2).toOption.getD default; { x with job := told x.job }) fun x =>
    (check v0 { x.job with uses := d.uses.reverse }).any fun r => d.calls r.2 && callsBelow d.fns.size r.2.body && (d.lanes.get d.fns.size).isNone && d.uses.all (·.f != d.fns.size) &&
      ms.all fun m => let g := call p U.F (run (forMode D m.1))
        if m.1.testBit 3 then if m.1.testBit 4 then gets Z v24 p (extend d r) k.over x g m.2 else gets Z v8 p (extend d r) k.over x g m.2
        else if m.1.testBit 4 then gets Z v16 p (extend d r) k.over x g m.2 else gets Z v0 p (extend d r) k.over x g m.2

/-- Programs 0 to 18, END 1 alone (99), and digests of n bytes (100 + n) -/
def numbered (D : Dump) (i : Nat) : NistP.Small.A64.Kind × (Dump → Run) := if i < 19 then (kind D i, (·.run i)) else if i < 100 then (wiping, wipeRun) else (digest, (digestRun · (i - 100)))

def siteOf (Z : Plan) (u : Use) : Site := (Z.sites.find? (·.pac == u.c.entry)).getD ⟨0, 0, 0⟩
def ready (Z : Plan) (u : Use) : Ready := ⟨(siteOf Z u).contract u.c, u.nArg, u.nOut, []⟩
/-- The handlers and the checks against a bound as units, in front of the units l (a search) -/
def handled (Z : Plan) (v p : Program) (F : Field) (choice : Nat) (hs : List (X86.Routine × List (Nat × List Place × Contract))) (bs : List (Nat × Contract)) (l : Units) : Bare :=
  let n := bases.length
  hs.zipIdx.flatMap (fun ((r, on), k) => on.map fun x =>
    let j := told { Routed.job r p F choice x.1 x.2.1 with uses := [] }
    let u := ready Z (Routed.use r p)
    ({ j with steps := (stepsUntil v { j with uses := [⟨n + k, u.c, u.nArg, u.nOut⟩] } (.code (Routed.next p))).getD 0 }, [n + k], ())) ++
  bs.map (fun b => let j := Routed.boundJob p b.1; ({ j with steps := (stepsUntil v j (.code ((p.labels.lookup "Lm_check_st").getD 0))).getD 0 }, [], ())) ++
  l.map fun u => (u.1, u.2.1.map fun i => if i < n then i else i + hs.length, ())

end Compose.Arm

import NistP.Machine.Safe.Entry
/-!
# Contracts that do not list the cells of which they say nothing

A contract names every cell that may change, tens of thousands for a large buffer, and the checker reads that list at each
use.  Here the checker works on contracts without these entries; what it shows is the contract with them (`Sum.full`).
-/
namespace Isa.Safe
open Isa.Core X86 Sym

/-- Every cell of a writable region, with any value. -/
def anyCells (c : Contract) : List (Place × Val) :=
  c.writable.flatMap fun r => (List.range ((r.hi + 7) / 8 - r.lo / 8)).map fun k => (.cell r.base (r.lo / 8 + k), .any)

def Sum.full (u : Sum) : Sum := { u with c := { u.c with post := u.c.post ++ anyCells u.c } }

def Job.full (j : Job) : Job := { j with u := j.u.full, sums := j.sums.map Sum.full }

/-- Not trusted: without the cells of which nothing is said. -/
def Sum.short (u : Sum) : Sum := { u with c := { u.c with post := u.c.post.filter fun | (.cell .., .any) => false | _ => true } }

def Job.short (j : Job) : Job := { j with u := j.u.short, sums := j.sums.map Sum.short }

/-- `postOk` but for the cells of the writable regions. -/
def postShort (u : Sum) (nD : Nat) : Bool :=
  postOk { u with c := { u.c with regions := [] } } nD && u.c.regions.all fun r => r.base < 2 ^ 32 && nD ≤ r.base

/-- `check1` with `postShort`. -/
def check1Short (t : Cfg) (j : Job) : Bool :=
  let g := j.cfg t
  let nodes := Trie.ofList j.nodes
  ownOk j.u.c g.nD && postShort j.u g.nD && j.sums.all (fun u => u.c.tidy g.nD u.nOut) &&
  j.u.c.pre.all (fun e => match e.1 with
    | .cell b k => accOk j.u.c.regions b (8 * k) 8 false
    | _ => true) &&
  j.u.inB.all (·.1 < j.nIn) &&
  (match j.nodes with
    | n :: _ => n.covers g.rs j.nIn (n.bind j.nIn j.start) j.start
    | [] => false) &&
  allFrom (nodeOk j g nodes) 0 j.nodes

def checkShort (t : Cfg) (j : Job) : Bool :=
  if j.finer = 0 then check1Short t j else
  match j.u.c.aligns with
  | (b, m, r) :: _ =>
    0 < m && j.finer % m == 0 && j.cases.length == j.finer / m &&
      allFrom (fun i nodes => check1Short t (j.case (b, j.finer, m * i + r) nodes)) 0 j.cases
  | [] => false

/-- Each job may apply the contracts of those before it. -/
def checkAllShort (t : Cfg) : List Sum → List Job → Bool
  | _, [] => true
  | done, j :: r => j.sums.all (done.contains ·) && checkShort t j && checkAllShort t (j.u :: done) r

end Isa.Safe

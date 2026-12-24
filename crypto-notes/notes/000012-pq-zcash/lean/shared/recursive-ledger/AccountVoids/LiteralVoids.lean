import AccountVoids.LiteralVoidKey
import LedgerRules.NodeCore
/-! Literal voids. lit c is c with its hash, validator, relations, device, Build and Prove untouched. The machine names the void by a public word v:
    Build is given 0 for v, a note to 0 is booked under v, and the key field of a shown note, request or plan reads v for 0 (and 0 for v). -/
namespace LedgerRules.LiteralVoids
open LedgerRules.ChainCircuits
section
variable {W : Type} [DecidableEq W] (z v : W)
def sgW (x : W) : W := if x = z then v else if x = v then z else x
def srW (r x : W) : W := if r = z then x else sgW z v x
def swN (n : Note W) : Note W := { n with pk := srW z v n.rcm n.pk }
def swA (a : Act W) : Act W := { a with nt := swN z v a.nt }
def swF (f : W × W × U × U) : W × W × U × U := (srW z v f.2.1 f.1, f.2)
def swC (c : Cell W) : Cell W := { c with acts := c.acts.map (swA z v), fee := c.fee.map (swF z v) }
def swQ (q : SReq W) : SReq W := { q with cells := q.cells.map (swC z v), conds := q.conds.map fun c => { c with nt := swN z v c.nt } }
def swD (d : Draft W) : Draft W := { d with acts := d.acts.map (·.map fun y => (swA z v y.1, y.2)), chg := srW z v (d.rc.getD v) d.chg }
def swP (p : Plan W) : Plan W := { p with dr := swD z v p.dr, q := swQ z v p.q }
def swR {N} (r : Req N W) : Req N W := { r with outs := r.outs.map fun y => (sgW z v y.1, y.2), chg := sgW z v r.chg }
/-- key: the names of the idle party's addresses; idle: its seed, which stands for its signing key -/
def lit (c : Core W) (n : c.Note → c.Note) (q : c.SReq → c.SReq) (p : c.Plan → c.Plan) (key : W → W) (idle : W → Bool) : Core W :=
  { c with pk := fun k => key (c.pk k), sk := fun sd j => if idle sd then sd else c.sk sd j, owner := fun x => c.owner (n x), docNote := fun x => c.docNote (n x),
           docSReq := fun x => c.docSReq (q x), docPlan := fun x => c.docPlan (p x), part := fun ks d ch r co => c.part ks d ch (swR z v r) co }
end
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (em : Bool) (v : W) (key : W → W) (idle : W → Bool)
def litV : Core W := lit (o.num 0) v (coreV o P em Hs (fun _ => 0) (arch o P Hs)) (swN (o.num 0) v) (swQ (o.num 0) v) (swP (o.num 0) v) key idle
def litN : Core W := lit (o.num 0) v (node P Hs em none W o) (swN (o.num 0) v) (swQ (o.num 0) v) (swP (o.num 0) v) key idle
end LedgerRules.LiteralVoids

import LedgerRules.LaneNetworkRun
/-! The lane's entries as a tree by id. A block is judged by the model's rules on the entries that it names; the digest is updated along their paths. -/
namespace LedgerRules.ChainCircuits.TransparentLane
open _root_.Lane
inductive Tr | nil | leaf (e : Ent Nat) (h : Nat) | node (l r : Tr) (h : Nat)
namespace Tr
variable {W E : Type} (c : Cf W E)
def dig : Tr → Nat | nil => (c.P.h 0 []).getD 0 | leaf _ h => h | node _ _ h => h
def mk (l r : Tr) : Tr := match l, r with
  | nil, nil => nil | nil, leaf e h => leaf e h | leaf e h, nil => leaf e h | l, r => node l r ((c.P.h 0 [l.dig c, r.dig c]).getD 0)
def one (e : Ent Nat) : Tr := leaf e ((hEnt c e).getD 0)
def list : Tr → List (Ent Nat) → List (Ent Nat) | nil, a => a | leaf e _, a => e :: a | node l r _, a => l.list (r.list a)
def find (i : Nat) : Nat → Tr → Option (Ent Nat)
  | _, nil => none | _, leaf e _ => if e.id = i then some e else none
  | 0, node .. => none | d + 1, node l r _ => find i d (if i.testBit d then r else l)
def del (i : Nat) : Nat → Tr → Tr
  | _, nil => nil | _, leaf e h => if e.id = i then nil else leaf e h
  | 0, t => t | d + 1, node l r _ => if i.testBit d then mk c l (del i d r) else mk c (del i d l) r
def ins (e : Ent Nat) : Nat → Tr → Tr
  | _, nil => one c e | 0, t => t
  | d + 1, leaf f h => let (l, r) := if f.id.testBit d then (nil, leaf f h) else (leaf f h, nil)
    if e.id.testBit d then mk c l (ins e d r) else mk c (ins e d l) r
  | d + 1, node l r _ => if e.id.testBit d then mk c l (ins e d r) else mk c (ins e d l) r
def of (U : List (Ent Nat)) : Tr := U.foldl (fun t e => t.ins c e 256) nil
def near (t : Tr) (ids : List Nat) : List (Ent Nat) := ids.eraseDups.filterMap (t.find · 256)
/-- u: the entries taken out; v: what the rules left of them, and new ones -/
def swap (t : Tr) (u v : List (Ent Nat)) : Tr := v.foldl (fun t e => t.ins c e 256) (u.foldl (fun t e => t.del c e.id 256) t)
/-- drops the kept mu that lapse at height y: one subtree, k levels down -/
def lapse (y : Nat) : Nat → Tr → Tr
  | _, nil => nil | _, leaf e h => if e.ht = y then nil else leaf e h
  | 0, _ => nil | k + 1, node l r _ => if y.testBit k then mk c l (lapse y k r) else mk c (lapse y k l) r
end Tr
variable (net : Prim) (o : Ops W4) (c : Cf W4 Bytes)
def stTop (t : Tr × Tr) : Option Nat := c.P.h 18 [t.1.dig c, t.2.dig c]
/-- the kept mu that a block may ask for -/
def mus (lb : Bytes) (hs : List (LHead W4)) : List Nat := (c.dec lb).toList.flatMap fun b => (((txs c b hs).map Tx.eff).filter Eff.bare ++ [(⟨0, [], b.cb, 0, 0, b.y, b.extra⟩ : Eff Nat)]).map fun e : Eff Nat => (kept ((hMu c.P e).getD 0, e.exp)).id
def fine (u : List (Ent Nat)) (v : List (Nat × Nat)) : Bool := (u.all fun e => (hEnt c e).isSome) && (v.all fun m => (hEnt c (kept m)).isSome) && decide (v.map (kept · |>.id)).Nodup
/-- caps first, then the rules without the tail, on the entries named (inputs, new ids); the field U of the state is empty -/
def stepT (s : (laneNet net o c).S × Tr × Tr) (n : Nat) (lb : Bytes) (hs : List (LHead W4)) (ms : List Mint) : Except Ck ((laneNet net o c).S × Tr × Tr) :=
  if !(c.dec (cutG lb).1).all (fun b => capB net.v0 b (c.P.must b.y).length (cutG lb).1.length) then .error (.slot 9) else
  let u := s.2.1.near ((rows0 c ((cutG lb).1, hs, ms)).map (·.1)); let v := s.2.2.near (mus c (cutG lb).1 hs)
  ((laneNet net o { c with off := 7 }).block ({ s.1.1 with U := u, seen := v.map fun e => (e.w, e.ht) }, s.1.2) n lb hs ms).bind fun t =>
    if fine c t.1.U t.1.seen then .ok (({ t.1 with U := [], seen := [] }, t.2), s.2.1.swap c u t.1.U, (s.2.2.lapse c s.1.1.ht 32).swap c v (t.1.seen.map kept)) else .error (.slot 8)
def blockT (s : (laneNet net o c).S × Tr × Tr) (n : Nat) (lb : Bytes) (hs : List (LHead W4)) (ms : List Mint) : Except Ck ((laneNet net o c).S × Tr × Tr) :=
  (stepT net o c s n lb hs ms).bind fun t =>
    if (c.dec (cutG lb).1).any fun b => b.cnt == t.1.1.B && stTop c t.2 == some b.st then .ok t else .error (.slot 8)
def laneT : LaneB W4 := { S := (laneNet net o c).S × Tr × Tr, Un := (laneNet net o c).S × Tr × Tr, init := ((.empty, 0, 0), .nil, .nil)
                          block := blockT net o c, mark := id, undo := fun _ u => u, word := (laneNet net o c).word }
/-- the miner: mine on the named inputs, then the digest of the tree -/
def mineT (s : (laneNet net o c).S × Tr × Tr) (n : Nat) (hs : List (LHead W4 × Option (Sec Bytes))) (fr : List (Sec Bytes)) (pay : Nat → Out Nat)
    (extra := 0) (memos : List Bytes := []) : Option (Bytes × List Mint) := do
  let u := s.2.1.near ((hs.filterMap (·.2) ++ fr).flatMap (·.ins.map (·.id)))
  let (lb, ms) ← mine net o c ({ s.1.1 with U := u }, s.1.2) n hs fr pay extra memos
  let (b, mm) ← wireM.parse (cutG lb).1
  match stepT net o c s n lb (hs.map (·.1)) ms with
  | .ok t => pure (wireM.enc ({ b with st := ← stTop c t.2 }, mm) ++ lb.drop (cutG lb).1.length, ms)
  | .error _ => pure (lb, ms)      -- over a cap: the self-test refuses it
/-- A host keeps its own entries and follows the rows of each block (new open outputs, then spends); g is tested against the header. x.1: rows of the coinbase, the server's word. -/
def follow (own : Ent Nat → Bool) (s : List (Ent Nat) × Nat × Nat) (x : Nat × List (Nat × Out Nat)) : Option (List (Ent Nat) × Nat × Nat) :=
  (gNext c s.2.1 s.2.2 x.2).map fun g => let (sp, nw) := x.2.partition (·.2.v == 0)
    let es := (nw.reverse.zipIdx.map fun (m, j) => (⟨m.1, m.2.v, m.2.d, m.2.w, 1 + s.2.2, j < x.1⟩ : Ent Nat)).filter own
    ((es ++ s.1).filter fun e => !sp.any (·.1 == e.id), g, s.2.2 + 1)
end LedgerRules.ChainCircuits.TransparentLane

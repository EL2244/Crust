import LedgerRules.GateRelation
/-! Completeness test: every row of the file follows from the rows of the plain layout (one block an op) under a linear map of columns. -/
namespace CompiledCircuits
open TowerField RowChecker Leaf
def kgo : Nat → K → K → K
  | 0, _, r => r
  | n + 1, s, r => let s := kmul s s; kgo n s (kmul r s)
/-- a^(2^64 - 2) -/
def kinv (a : K) : K := if a = 1 then 1 else kgo 63 a 1
/-- the plain layout: op r owns block nv + 1 + r, fresh words 100..; variable i of program k is word 200 + k of block i -/
def L0 (k nv : Nat) : Lay := ⟨fun i => vr (256 * i + (200 + k)), (nv + 1 + ·), fun r k => vr (256 * (nv + 1 + r) + (100 + k))⟩
def sub (f : Nat → Kv) (x : Kv) : Kv := x.foldr (fun e a => add (scl e.2 (f e.1)) a) []
def Rq.map (f : Kv → Kv) (q : Rq) : Rq := (q.1.map fun p => (f p.1, f p.2), f q.2)
abbrev Sg := Std.HashMap Nat Kv
/-- substitutes the solved columns, n times at most -/
def red (σ : Sg) : Nat → Kv → Kv
  | 0, x => x
  | n + 1, x => if x.any (σ.contains ·.1) then red σ n (sub (fun c => σ[c]?.getD (vr c)) x) else x
/-- products with a zero factor go, a b + b a goes -/
def cancel (l : List (Kv × Kv)) : List (Kv × Kv) := l.foldr (fun p m => if p.1 = [] ∨ p.2 = [] then m else if p.swap ∈ m then m.erase p.swap else p :: m) []
/-- a row with no product left is solved for its last column -/
def elim (σ : Sg) (q : Rq) : Sg := if cancel (q.map (red σ σ.size)).1 = [] then let y := red σ σ.size (sub vr q.2); match y.getLast? with
  | some e => if e.2 = 0 then σ else σ.insert e.1 (scl (kinv e.2) (add [e] y))
  | none => σ else σ
/-- Untrusted: register r of program k has number S k + r; variables that are bits; owners of the hash and adder parts of each block; values of free columns -/
structure Adv where
  (nv S : Nat)
  isb : Nat → Nat → Bool
  (oh oa : Nat → Option Nat)
  fr : Nat → Kv
def Tm.plain : Tm → Bool
  | .app (.call _ _ false) _ => true
  | _ => false
/-- a column of the file as a form over plain columns -/
def Adv.dl (a : Adv) (tm : Nat → Tm) (c : Nat) : Kv := let b := c / 256; let j := c % 256
  if 168 ≤ c ∧ c < 176 then vr c
  else if 166 ≤ j ∧ j < 188 then match a.oh b with
    | some r => if (tm r).plain ∧ 180 ≤ j ∧ j < 184 then a.fr c else vr (256 * (a.nv + 1 + r) + j)
    | none => if j = 167 then [] else a.fr c
  else if 188 ≤ j ∧ j < 193 then match a.oa b with
    | some r => vr (256 * (a.nv + 1 + r) + j)
    | none => a.fr c
  else a.fr c
/-- outputs of idle parts -/
def Adv.der (a : Adv) (c : Nat) : Bool := let j := c % 256; 184 ≤ j ∧ j < 188 ∧ a.oh (c / 256) = none ∨ 190 ≤ j ∧ j < 193 ∧ a.oa (c / 256) = none
def back (l : Lc) : Kv := l.map fun e => (e.1, e.2.c0)
def Adv.fit (a : Adv) (l : Lc) : Bool := l.all fun e => e.2 = kT e.2.c0 && !a.der e.1 && 166 ≤ e.1 % 256
/-- variables that an op reads as bits -/
def Opc.bv : Opc → List Nat
  | .bit i | .bit1 i => [i]
  | .dig i => [i, i + 1, i + 2]
  | _ => []
def Op.bitOk (isb : Nat → Bool) : Op → Bool
  | .app (.var i) _ => !isb i
  | .app o _ => o.bv.all isb
  | _ => true
def Tm.nth : Tm → Nat → Tm
  | .cons h _, 0 => h
  | .cons _ t, n + 1 => t.nth n
  | _, _ => .nil
/-- the digit of a ternary step is one bit, or a digit of dig -/
def Tm.ex : Tm → Bool
  | .app (.tri _) a => match a.nth 13, a.nth 14 with
    | _, .app (.cst c) _ => c = 0
    | .out j (.app (.dig i) _), .out l (.app (.dig k) _) => i = k ∧ l = j + 1 ∧ (j = 3 ∨ j = 5)
    | _, _ => false
  | _ => true
def Adv.row (a : Adv) (tm : Nat → Tm) (σ : Sg) (V : Array Row) (find : Row → Nat) (r : Row) : Bool :=
  r.ps.all (fun p => a.fit p.1 && a.fit p.2) && a.fit r.c &&
    let x := toRow (Rq.map (fun y => red σ σ.size (sub (a.dl tm) y)) (r.ps.map fun p => (back p.1, back p.2), back r.c)); triv x || V[find x]? = some x
/-- program k in the plain layout, without its port rows -/
def Adv.run (a : Adv) (k : Nat) (p : Prog) : Sy (Array Rq) := Prog.run { p with port := [] } (L0 k (a.nv + a.S * k)) (a.nv + a.S * k + 1 + p.ops.size) Array.push #[]
structure Part where
  (s : Stm) (p : Prog) (k : Nat) (z : Sy (Array Rq))
def Part.ok (a : Adv) (x : Part) : Bool := x.z.ok && x.p.ops.all (·.bitOk (a.isb x.k)) && (x.z.regs.size ≤ a.S && x.z.regs.all (·.t.ex)) && x.p.pub.length ≤ 4 && same x.s.tm (x.p.stm x.z.regs).tm
def Part.ports (x : Part) : List Kv := x.p.port.map fun e => (x.z.regs[e.1]!.at 0).1
def Adv.parts (a : Adv) (l : List (Stm × Prog)) : List Part := l.zipIdx.map fun x => ⟨x.1.1, x.1.2, x.2, a.run x.2 x.1.2⟩
def Adv.tm (a : Adv) (Z : Array Part) (g : Nat) : Tm := match Z[g / a.S]? with | some x => x.z.regs[g % a.S]!.t | none => .nil
/-- the ports of the first part meet those of the others, in order -/
def links (f : α → List β) (l : List α) : List (β × β) := ((l.take 1).flatMap f).zip ((l.drop 1).flatMap f)
/-- the test of one row, and the side conditions -/
def fullP (l : List (Stm × Prog)) (a : Adv) : (Row → Bool) × Bool :=
  let Z := a.parts l; let E := (Z.flatMap (·.z.s.toList) ++ (links Part.ports Z).map fun x => eqR x.1 x.2).toArray
  let σ := E.foldl elim ((E.filter fun q => q.1 = [] ∧ q.2.length < 2).foldl elim {}); let V := (E.filter (·.1 ≠ [])).map fun q => toRow (q.map (red σ σ.size)); let i := index V; let A := Z.toArray
  (a.row (a.tm A) σ V i.find, Z.all (·.ok a) && l.length ≤ 56 && a.oh 0 = none)
/-- T = rows of the file; l = statements with their op lists; the op lists and a are untrusted -/
def full (T : Array Row) (l : List (Stm × Prog)) (a : Adv) : Bool := let f := fullP l a; f.2 && T.all f.1
/-- gs = the verifiers on the ports, with their op lists (none: the port columns are free) -/
def Rel.fullL (R : Rel ν) (cv : Nat → Dg) (ex : ByteArray) (n : Nat) (p : Prog) (gs : List (Stm × Prog)) (a : Adv) : Bool :=
  gs.all (·.1.pub.isEmpty) && CompiledCircuits.full (table (parse ex) n) ((R.stm cv, p) :: gs) a
/-- copies of one verifier G -/
def Rel.full (R : Rel ν) (cv : Nat → Dg) (G : Stm) (ex : ByteArray) (n : Nat) (p : Prog) (gs : List Prog) (a : Adv) : Bool := R.fullL cv ex n p (gs.map (G, ·)) a
/-- Untrusted: the advice from layouts; a free column is solved from the first fresh form in which it is the only unknown -/
def advOf (l : List (Prog × Lay)) : Adv := Id.run do
  let nv := l.foldl (fun n x => x.1.ops.foldl (fun n o => match o with | .app (.var i) _ => max n i | .app o _ => o.bv.foldl max n | _ => n) n) 0; let S := l.foldl (max · ·.1.ops.size) 1
  let mut oh : Std.HashMap Nat Nat := {}; let mut oa : Std.HashMap Nat Nat := {}; let mut bs : Std.HashMap (Nat × Nat) Unit := {}; let mut todo : Array (Kv × Kv) := #[]
  for ((p, L), k) in l.zipIdx do
    let P := L0 k (nv + S * k); let fs := fun r n => (List.range n).map fun k => (L.f r k, P.f r k)
    for (o, r) in p.ops.zipIdx do match o with
      | .app (.var i) _ => todo := todo.push (L.var i, P.var i)
      | .app (.dig i) _ => todo := todo ++ ([i, i + 1, i + 2].map fun i => (L.var i, P.var i)) ++ (fs r 7).drop 5; bs := bs.insertMany [((k, i), ()), ((k, i + 1), ()), ((k, i + 2), ())]
      | .app (.bit i) _ | .app (.bit1 i) _ => todo := todo.push (L.var i, P.var i); bs := bs.insert (k, i) ()
      | .app .dot _ | .app .gate _ => todo := todo ++ fs r 1
      | .app .isz _ => todo := todo ++ fs r 2
      | .app .fdot _ => todo := todo ++ fs r 3
      | .app .bits _ => todo := todo ++ fs r 64
      | .app (.tst _) _ => todo := todo ++ fs r 1; oa := oa.insert (L.blk r) (S * k + r)
      | .app .alu _ | .app .band _ => oa := oa.insert (L.blk r) (S * k + r)
      | .app (.call ..) _ | .app (.node _) _ | .app (.tri _) _ => oh := oh.insert (L.blk r) (S * k + r)
      | _ => pure ()
    if k = 0 ∧ p.port ≠ [] then let R := (p.run P 0 (fun _ _ => ()) ()).regs; todo := todo ++ p.port.map fun e => (vr e.2, (R[e.1]!.at 0).1)
  let A := (l.map (·.1.ops)).toArray; let tm := fun g => match A[g / S]![g % S]! with | .app o _ => Tm.app o .nil | _ => .nil
  let h := oh; let u := oa; let b := bs; let a : Adv := ⟨nv, S, fun k i => b.contains (k, i), (h[·]?), (u[·]?), fun _ => [(0, 0)]⟩; let own := a.dl tm
  let mut fr : Sg := {}
  for _ in [0:99] do
    let mut nx := #[]
    for (x, y) in todo do match x.filter fun e => own e.1 = [(0, 0)] && !fr.contains e.1 with
      | [] => pure ()
      | [e] => let v := scl (kinv e.2) (add y (sub (fun c => fr[c]?.getD (own c)) (x.filter (·.1 ≠ e.1)))); fr := fr.insert e.1 v
      | _ => nx := nx.push (x, y)
    if nx.size = todo.size then if let some (x, _) := nx[0]? then if let some e := x.find? fun e => own e.1 = [(0, 0)] && !fr.contains e.1 then fr := fr.insert e.1 []
    todo := nx
  let f := fr
  { a with fr := fun c => f.getD c [] }
end CompiledCircuits

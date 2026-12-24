import LeafSpec.Blake3LeafSpec
/-! Limb terms, SSA lists, the rows an op needs under an untrusted layout, and the check. -/
namespace CompiledCircuits
open TowerField RowChecker Leaf
/-- ext n = a function that no row computes (the check refuses it) -/
inductive Opc
  | var (i : Nat) | bit (i : Nat) | cst (c : K) | xor | sc (c : K) | dot | gate | not | isz | tst (j : Nat)
  | call (len fl : Nat) (hi : Bool) | node (fl : Nat) | alu | ext (n : Nat) | fdot | bits
  | dig (i : Nat) | bit1 (i : Nat) | tri (fl : Nat) | band
deriving DecidableEq, Inhabited
/-- a compression function: counter, length + 2^32 flags, chaining value, block -> both halves of the output -/
abbrev Cf := K → K → Dg → Dg → Dg → Dg × Dg
structure Env where
  v : Nat → K
  c : Cf
  x : Nat → List K → List K
def dg (x : List K) (o : Nat) : Dg := ⟨x.getD o 0, x.getD (o + 1) 0, x.getD (o + 2) 0, x.getD (o + 3) 0⟩
def kmF (a b : K) : K := (kU ⟨a⟩ ⟨b⟩).toBitVec
@[csimp] theorem kmul_fast : @kmul = @kmF := by funext a b; exact (kU_eq ⟨a⟩ ⟨b⟩).symm
/-- sum of products of pairs, plus an odd last entry -/
def dotK : List K → K
  | a :: b :: l => kmul a b ^^^ dotK l
  | [a] => a
  | [] => 0
/-- the same in F = K[y]/(y^3 + y + 1), three limbs an element -/
def dotF : List K → T
  | a :: b :: c :: d :: e :: f :: l => fadd (fmul ⟨a, b, c⟩ ⟨d, e, f⟩) (dotF l)
  | l => ⟨l.getD 0 0, l.getD 1 0, l.getD 2 0⟩
/-- call: t, cv[4], m[8]; node: t, cv[4], b, cur[4], sib[4]; alu: x, y, carry in -> sum, carry, and; gate: x, b;
    dig: three bits, then two digits below 3 as pairs (is 1, is 2); tri: t, three slots cv, m0, m1, a digit -> output, the slot -/
def sem (ρ : Env) (o : Opc) (x : List K) : List K := let g := (x.getD · 0); match o with
  | .var i => [ρ.v i]
  | .bit i => [bitK (ρ.v i = 1)]
  | .cst c => [c]
  | .xor => [x.foldr (· ^^^ ·) 0]
  | .sc c => [kmul (g 0) c]
  | .dot => [dotK x]
  | .gate => [if g 1 = 1 then g 0 else 0]
  | .not => [bitK (g 0 ≠ 1)]
  | .isz => [bitK (g 0 = 0)]
  | .tst j => [bitK ((g 0).getLsbD j)]
  | .call n f hi => let y := ρ.c (g 0) (n64 (n + 2 ^ 32 * f)) (dg x 1) (dg x 5) (dg x 9); y.1.l ++ if hi then y.2.l else []
  | .node f => (ρ.c (g 0) (n64 (64 + 2 ^ 32 * f)) (dg x 1) (dg x (if g 5 = 1 then 10 else 6)) (dg x (if g 5 = 1 then 6 else 10))).1.l
  | .alu => [g 0 + g 1 + bitK (g 2 = 1), bitK (2 ^ 64 ≤ (g 0).toNat + (g 1).toNat + (bitK (g 2 = 1)).toNat), g 0 &&& g 1]
  | .ext n => ρ.x n x
  | .fdot => let t := dotF x; [t.c0, t.c1, t.c2]
  | .bits => (List.range 64).map fun j => bitK ((g 0).getLsbD j)
  | .dig i => let p := decide (ρ.v i = 1); let q := decide (ρ.v (i + 1) = 1); let r := decide (ρ.v (i + 2) = 1)
      [bitK p, bitK q, bitK r, bitK (if q && r then p else r), bitK (q && !r), bitK (p && !(q && r)), bitK (q && r)]
  | .bit1 i => [bitK (ρ.v i = 1)]
  | .tri f => (ρ.c (g 0) (n64 (64 + 2 ^ 32 * f)) (dg x 1) (dg x 5) (dg x 9)).1.l ++ (dg x (if g 14 = 1 then 9 else if g 13 = 1 then 5 else 1)).l
  | .band => [g 0 &&& g 1]
inductive Tm | nil | cons (h t : Tm) | app (o : Opc) (a : Tm) | out (j : Nat) (t : Tm)
deriving Inhabited
def Tm.ev (ρ : Env) : Tm → List K
  | .nil => []
  | .cons h t => (h.ev ρ).getD 0 0 :: t.ev ρ
  | .app o a => sem ρ o (a.ev ρ)
  | .out j t => [(t.ev ρ).getD j 0]
def Tm.v (ρ : Env) (t : Tm) : K := (t.ev ρ).getD 0 0
def tup (l : List Tm) : Tm := l.foldr .cons .nil
def ap (o : Opc) (l : List Tm) : Tm := .app o (tup l)
/-! Forms over columns 256 b + j (j: 166 t, 167 lf, 168 m, 176 cv, 180 cur, 184 out, 188 X, Y, C, CO, AND, 193 aux); column 168 is the constant 1. -/
abbrev Kv := List (Nat × K)
def ev (w : Nat → K) : Kv → K
  | [] => 0
  | e :: l => kmul e.2 (w e.1) ^^^ ev w l
def addF : Nat → Kv → Kv → Kv
  | n + 1, a :: l, b :: m => if a.1 = b.1 then (if a.2 = b.2 then addF n l m else (a.1, a.2 ^^^ b.2) :: addF n l m) else if a.1 < b.1 then a :: addF n l (b :: m) else b :: addF n (a :: l) m
  | _, l, m => l ++ m
def add (a b : Kv) : Kv := addF (a.length + b.length) a b
def scl (c : K) (a : Kv) : Kv := if c = 0 then [] else if c = 1 then a else a.map fun e => (e.1, kmul e.2 c)
def ck (c : K) : Kv := if c = 0 then [] else [(168, c)]
def vr (c : Nat) : Kv := [(c, 1)]
/-- sum of products = form -/
abbrev Rq := List (Kv × Kv) × Kv
def eqR (a b : Kv) : Rq := ([], add a b)
def wire (x : List Kv) (c o n : Nat) : List Rq := (List.range n).map fun i => eqR (vr (c + i)) (x.getD (o + i) [])
def prs (f : Kv) : List Kv → Rq
  | a :: b :: l => let q := prs f l; ((a, b) :: q.1, q.2)
  | l => ([], add f (l.getD 0 []))
/-- limb j of dotF as an argument list of dotK -/
def fx (j : Nat) : List Kv → List Kv
  | a :: b :: c :: d :: e :: f :: l => (if j = 0 then [a, d, b, f, c, e] else if j = 1 then [a, e, b, add d f, c, add e f] else [a, f, b, e, c, add d f]) ++ fx j l
  | l => [l.getD j []]
/-- Untrusted. By variable: its form. By register: block, fresh forms. -/
structure Lay where
  var : Nat → Kv
  blk : Nat → Nat
  f : Nat → Nat → Kv
/-- outputs (form, known to be a bit), side condition, rows -/
structure Res where
  val : List (Kv × Bool)
  ok : Bool
  rows : List Rq
def cols (c n : Nat) : List (Kv × Bool) := (List.range n).map fun i => (vr (c + i), false)
/-- selectors that move cur from cv to m0, m1 -/
abbrev e1 : K := 0x1e00000000000000
abbrev e2 : K := 0x6600000000000000
/-- y = arguments, r = this register, cap = number of blocks -/
def symb (L : Lay) (cap r : Nat) (o : Opc) (y : List (Kv × Bool)) : Res :=
  let x := y.map (·.1); let g := (x.getD · []); let b := fun i => (y.getD i ([], false)).2; let B := 256 * L.blk r; let f := L.f r 0; let inb := decide (L.blk r < cap); match o with
  | .var i => ⟨[(L.var i, false)], true, []⟩
  | .bit i => ⟨[(L.var i, true)], true, [([(L.var i, L.var i)], L.var i)]⟩
  | .cst c => ⟨[(ck c, c = 0 || c = 1)], true, []⟩
  | .xor => ⟨[(x.foldr add [], y.all (·.2))], true, []⟩
  | .sc c => ⟨[(scl c (g 0), false)], true, []⟩
  | .dot => ⟨[(f, false)], true, [prs f x]⟩
  | .gate => ⟨[(f, b 0)], b 1, [([(g 1, g 0)], f)]⟩
  | .not => ⟨[(add (ck 1) (g 0), true)], b 0, []⟩
  | .isz => ⟨[(f, true)], true, [([(g 0, L.f r 1)], add (ck 1) f), ([(g 0, f)], [])]⟩
  | .tst j => ⟨[(f, true)], inb && j < 64, [eqR (vr (B + 188)) (g 0), eqR (vr (B + 189)) (ck (.twoPow 64 j)), eqR (vr (B + 192)) (scl (.twoPow 64 j) f)]⟩
  | .call n fl hi => ⟨cols (B + 184) 4 ++ if hi then cols (B + 180) 4 else [], inb && n < 256 && fl < 256,
      eqR (vr (B + 167)) (ck (.ofNat 64 (n + fl * 2 ^ 32 + 2 ^ 56 + hi.toNat * 2 ^ 63))) :: (wire x (B + 166) 0 1 ++ wire x (B + 176) 1 4 ++ wire x (B + 168) 5 8)⟩
  | .node fl => ⟨cols (B + 184) 4, inb && fl < 256 && b 5,
      eqR (vr (B + 167)) (add (ck (.ofNat 64 (64 + fl * 2 ^ 32 + 0x19 * 2 ^ 56))) (scl 0x7800000000000000 (g 5))) :: (wire x (B + 166) 0 1 ++ wire x (B + 176) 1 4 ++ wire x (B + 180) 6 4 ++
        (List.range 4).map fun i => eqR [(B + 168 + i, 1), (B + 172 + i, 1), (B + 180 + i, 1)] (g (10 + i)))⟩
  | .alu => let co := add (vr (B + 191)) (scl 2 (g 2))
      ⟨[([(B + 188, 1), (B + 189, 1), (B + 190, 1)], false), (co, true), (vr (B + 192), false)], inb && b 2, ([(co, co)], co) :: wire x (B + 188) 0 2⟩
  | .ext _ => ⟨[], false, []⟩
  | .fdot => ⟨[(f, false), (L.f r 1, false), (L.f r 2, false)], true, [prs f (fx 0 x), prs (L.f r 1) (fx 1 x), prs (L.f r 2) (fx 2 x)]⟩
  | .bits => ⟨(List.range 64).map fun j => (L.f r j, true), true, eqR ((List.range 64).foldr (fun j => add (scl (.twoPow 64 j) (L.f r j))) []) (g 0) :: (List.range 64).map fun j => ([(L.f r j, L.f r j)], L.f r j)⟩
  | .dig i => let p := L.var i; let q := L.var (i + 1); let u := L.var (i + 2); let a := L.f r 5; let s := L.f r 6; let z := [p, q, u, p, q, u]
      ⟨[(p, true), (q, true), (u, true), (add (add u s) (add p a), true), (add q s, true), (a, true), (s, true)], true,
        [prs p (fx 0 z), prs u (fx 1 z), prs (add q u) (fx 2 z), ([(q, scl e1 u)], scl e1 s), ([(add p (ck 5), scl e1 s)], add (scl e1 (add p a)) (scl e2 s))]⟩
  | .bit1 i => ⟨[(L.var i, true)], true, [([(scl e1 (L.var i), add (scl e1 (L.var i)) (ck e1))], [])]⟩
  | .tri fl => ⟨cols (B + 184) 4 ++ cols (B + 180) 4, inb && fl < 256 && b 13 && b 14,
      eqR (vr (B + 167)) (add (ck (.ofNat 64 (64 + fl * 2 ^ 32 + 7 * 2 ^ 56))) (add (scl e1 (g 13)) (scl e2 (g 14)))) :: (wire x (B + 166) 0 1 ++ wire x (B + 176) 1 4 ++ wire x (B + 168) 5 8)⟩
  | .band => ⟨[(vr (B + 192), false)], inb, wire x (B + 188) 0 2⟩
inductive Op | app (o : Opc) (a : List Nat) | out (j r : Nat)
deriving Inhabited
/-- ops; registers that must vanish; registers of the public words 169..; registers shown to foreign rows, with their columns -/
structure Prog where
  ops : Array Op
  (zs pub : List Nat)
  port : List (Nat × Nat)
structure Rg where
  t : Tm
  val : List (Kv × Bool)
instance : Inhabited Rg := ⟨⟨.nil, []⟩⟩
def Rg.at (x : Rg) (j : Nat) : Kv × Bool := x.val.getD j ([], false)
structure Sy (σ : Type) where
  regs : Array Rg
  ok : Bool
  s : σ
/-- emit folds the rows into any state: a list (the emitter) or a test (the check) -/
def step {σ} (L : Lay) (cap : Nat) (emit : σ → Rq → σ) : Sy σ → Op → Sy σ
  | ⟨R, ok, s⟩, .app o a => let a := a.map (R[·]!); let y := symb L cap R.size o (a.map (·.at 0))
      ⟨R.push ⟨ap o (a.map (·.t)), y.val⟩, ok && y.ok, y.rows.foldl emit s⟩
  | ⟨R, ok, s⟩, .out j r => let x := R[r]!; ⟨R.push ⟨.out j x.t, [x.at j]⟩, ok, s⟩
/-- registers tied to columns -/
def Prog.ties (p : Prog) : List (Nat × Nat) := p.pub.zipIdx 169 ++ p.port
def Prog.tail (p : Prog) (R : Array Rg) : List Rq := p.zs.map (fun r => ([], (R[r]!.at 0).1)) ++ p.ties.map fun x => eqR (vr x.2) (R[x.1]!.at 0).1
def Prog.run {σ} (p : Prog) (L : Lay) (cap : Nat) (emit : σ → Rq → σ) (s : σ) : Sy σ :=
  let z := p.ops.foldl (step L cap emit) ⟨#[], true, s⟩; { z with s := (p.tail z.regs).foldl emit z.s }
def toL (x : Kv) : Lc := x.map fun e => (e.1, kT e.2)
def toRow (q : Rq) : RowChecker.Row := normR ⟨q.1.map fun p => (toL p.1, toL p.2), toL q.2⟩
/-- equality of terms as graphs: pointers first -/
def eqv : (a b : Tm) → {r : Bool // r = true ↔ a = b}
  | .nil, .nil => ⟨true, by simp⟩
  | .cons h t, .cons h' t' => ⟨withPtrEq h h' (fun _ => (eqv h h').1) (eqv h h').2.2 && withPtrEq t t' (fun _ => (eqv t t').1) (eqv t t').2.2, by simp [withPtrEq, (eqv h h').2, (eqv t t').2]⟩
  | .app o t, .app o' t' => ⟨o = o' && withPtrEq t t' (fun _ => (eqv t t').1) (eqv t t').2.2, by simp [withPtrEq, (eqv t t').2]⟩
  | .out o t, .out o' t' => ⟨o = o' && withPtrEq t t' (fun _ => (eqv t t').1) (eqv t t').2.2, by simp [withPtrEq, (eqv t t').2]⟩
  | .nil, .cons .. | .nil, .app .. | .nil, .out .. | .cons .., .nil | .cons .., .app .. | .cons .., .out ..
  | .app .., .nil | .app .., .cons .. | .app .., .out .. | .out .., .nil | .out .., .cons .. | .out .., .app .. => ⟨false, by simp⟩
def deq (a b : Tm) : Decidable (a = b) := decidable_of_iff _ (eqv a b).2
def same (a b : Tm) : Bool := let x := ShareCommon.shareCommon' (a, b); @decide _ (deq x.1 x.2)
/-- the statement: terms that vanish, terms of the public words, terms shown at ports -/
structure Stm where
  (zs pub port : List Tm)
def Stm.tm (s : Stm) : Tm := tup [tup s.zs, tup s.pub, tup s.port]
def Prog.stm (p : Prog) (R : Array Rg) : Stm := ⟨p.zs.map (R[·]!.t), p.pub.map (R[·]!.t), p.port.map (R[·.1]!.t)⟩
/-- R = rows of the file; find, p, L are untrusted -/
def check (R : Array RowChecker.Row) (cap : Nat) (s : Stm) (find : RowChecker.Row → Nat) (p : Prog) (L : Lay) : Bool :=
  let z := p.run L cap (fun s q => s && let r := toRow q; R[find r]? = some r) true
  z.ok && z.s && same s.tm (p.stm z.regs).tm
end CompiledCircuits

import LedgerRules.LimbTerms
import LedgerRules.ExpandedCircuit
/-! The text of a hidden child's verifier: its calls as events, the rows that tie them, the check against the file. Column = 256 block + word. -/
namespace CompiledCircuits.HiddenVerifierText
open TowerField
/-- three bits: lower node, upper node, columns of the bits (top first); or one bit: the node -/
inductive Gp | tri (lo up p q r : Nat) | one (b : Nat)
structure Qr where
  (j c0 idx : Nat) (cs : List Nat) (gs : List Gp)
/-- one index word: its AND block, its queries -/
structure Ix where
  alu : Option Nat
  qs : List Qr
/-- block; second half shown; squeezes; steps that hold tops; ground bits and their block; tree asked -/
structure Sp where
  (b : Nat) (hi : Bool) (sq : List Nat) (cm g gb l : Nat) (ix : List Ix)
structure Text where
  fd : List K
  sp : List Sp
  (nc nw dp : Nat → Nat)
  rows : List RowChecker.Row
def v0 : K := 0x0700001b00000040
def c1 : K := 0x1e00000000000000
def c2 : K := 0x6600000000000000
def i1 : K := 0x8ae7518ae7518aeb
/-- kind (1 step, 2 squeeze; 4 column and 5 node are the kinds of the tower) and two fields -/
def tg (k a b : Nat) : K := .ofNat 64 (k + 16 * a + 1048576 * b + 0x400000000000)
def eqs (a b n : Nat) : List Rq := (List.range n).map fun i => eqR (vr (a + i)) (vr (b + i))
def cst (a : Nat) (k : K) : Rq := eqR (vr a) (ck k)
def call (b : Nat) (t : K) (hi : Bool) : List Rq := [cst (256 * b + 166) t, cst (256 * b + 167) (if hi then 0x8100001b00000040 else 0x0100001b00000040)]
def colR (l : Nat) : List Nat → Nat → Nat → List Rq
  | [], _, _ => []
  | b :: r, a, v => eqs (256 * b + 176) (256 * v + 184) 4 ++ call b (tg 4 l (a + 1)) false ++ colR l r (a + 1) b
def node (l t b v : Nat) : List Rq := cst (256 * b + 166) (tg 5 l t) :: eqs (256 * b + 180) (256 * v + 184) 4
def gpR (l : Nat) : List Gp → Nat → Nat → List Rq
  | [], _, _ => []
  | .tri lo up p q r :: s, G, v => let x := [vr p, vr q, vr r, vr p, vr q, vr r]; let T := [(256 * lo + 167, 1), (256 * up + 167, 1), (q, c2), (p, c1), (r, c1)]
      [prs (vr p) (fx 0 x), prs (vr r) (fx 1 x), prs (add (vr q) (vr r)) (fx 2 x), ([(vr q, [(r, c1)])], T), ([([(p, 1), (168, 5)], T)], [(256 * up + 167, 1), (168, v0), (p, c1)])] ++
        node l (2 * G) lo v ++ node l (2 * G + 1) up lo ++ gpR l s (G + 1) up
  | .one b :: s, G, v => ([([(256 * b + 167, 1), (168, v0)], [(256 * b + 167, 1), (168, v0 ^^^ c1)])], []) :: node l (2 * G) b v ++ gpR l s (G + 1) b
def last : List Gp → Nat → Nat
  | [], v => v | .tri _ b .. :: s, _ | .one b :: s, _ => last s b
def ht : List Gp → Nat
  | [] => 0 | .tri .. :: s => ht s + 3 | .one _ :: s => ht s + 1
def idF : List Gp → Kv
  | [] => [] | .tri _ _ p q r :: s => (p, .twoPow 64 (ht s + 2)) :: (q, .twoPow 64 (ht s + 1)) :: (r, .twoPow 64 (ht s)) :: idF s
  | .one b :: s => scl (.twoPow 64 (ht s)) (scl i1 [(256 * b + 167, 1), (168, v0)]) ++ idF s
def blks : List Gp → List Nat
  | [] => [] | .tri a b .. :: s => a :: b :: blks s | .one b :: s => b :: blks s
def shape (d : Nat) : List Bool := .replicate (d / 3) true ++ .replicate (d % 3) false
def Gp.t : Gp → Bool | .tri .. => true | _ => false
/-- r = the steps that hold the tops -/
def Qr.R (q : Qr) (l : Nat) (r : List Nat) : List Rq := call q.c0 (tg 4 l 0) false ++ colR l q.cs 0 q.c0 ++ gpR l q.gs 0 (q.cs.getLastD q.c0) ++
  eqR (vr q.idx) (idF q.gs) :: eqs (256 * last q.gs (q.cs.getLastD q.c0) + 184) (256 * r.getD (q.j / 2) 0 + (168 + 4 * (q.j % 2))) 4
def Qr.cols (q : Qr) : List Nat := List.range' (256 * q.c0 + 176) 4 ++ (q.c0 :: q.cs).flatMap fun b => List.range' (256 * b + 168) 8
def outs (b : Nat) : List Nat := List.range' (256 * b + 184) 4 ++ List.range' (256 * b + 180) 4
def andR (b x n : Nat) (y : Kv) : List Rq := [eqR (vr (256 * b + 188)) (vr x), cst (256 * b + 189) (.ofNat 64 (2 ^ n - 1)), eqR y (vr (256 * b + 192))]
def Ix.R (x : Ix) (l d cw : Nat) (r : List Nat) : List Rq := let s := x.qs.zipIdx.map fun q => (q.1.idx, BitVec.twoPow 64 (q.2 * d))
  x.alu.elim [eqR s (vr cw)] (andR · cw (x.qs.length * d) s) ++ x.qs.flatMap (·.R l r)
def nr (s : Sp) (H : List Nat) : List (List Nat) := if s.cm = 0 then [] else [((s.b :: H).take s.cm).reverse]
variable (t : Text)
/-- rows, blocks read, side conditions; H = steps so far (newest first), R = roots -/
def walk : List Sp → List Nat → List (List Nat) → List Rq × List Nat × Bool
  | [], _, _ => ([], [], true)
  | s :: l, H, R => let R' := R ++ nr s H; let y := walk l (s.b :: H) R'; let n := H.length; let r := R'.getD s.l []; let d := t.dp s.l; let cw := s.sq.flatMap outs
    ((match H with | [] => (List.range 4).map fun i => cst (256 * s.b + 176 + i) (t.fd.getD i 0) | v :: _ => eqs (256 * s.b + 176) (256 * v + 184) 4) ++ call s.b (tg 1 n 0) s.hi ++
      (s.sq.zipIdx.flatMap fun q => eqs (256 * q.1 + 168) (256 * s.b + 168) 12 ++ call q.1 (tg 2 n q.2) true) ++ (if s.g = 0 then [] else andR s.gb (256 * s.b + 183) s.g []) ++
      (s.ix.zipIdx.flatMap fun x => x.1.R s.l d (cw.getD x.2 0) r) ++ y.1,
    s.b :: s.gb :: s.sq ++ (s.ix.flatMap fun x => x.alu.toList ++ x.qs.flatMap fun q => q.c0 :: q.cs ++ blks q.gs) ++ y.2.1,
    decide (n < 65536 ∧ s.sq.length ≤ 256 ∧ s.g ≤ 64 ∧ (s.g = 0 ∨ s.hi) ∧ s.ix.length ≤ 8 * s.sq.length ∧ s.l < 65536 ∧ 0 < d ∧ t.nc s.l < 4096 ∧ (t.sp.map (·.cm)).getD n 0 = s.cm) &&
      s.ix.all (fun x => x.qs.length * d ≤ 64 && x.qs.all fun q => q.cs.length = t.nc s.l && q.gs.map Gp.t = shape d && q.j / 2 < r.length) && y.2.2)
/-- Untrusted: blocks and free words of the text in the file -/
structure Map where
  (b w : Nat → Nat)
def Map.c (m : Map) (c : Nat) : Nat := if c = 168 then 168 else if c % 256 < 193 then 256 * m.b (c / 256) + c % 256 else m.w c
def Map.l (m : Map) (x : Lc) : Lc := x.map fun e => (m.c e.1, e.2)
def Map.r (m : Map) (r : RowChecker.Row) : RowChecker.Row := ⟨r.ps.map fun p => (m.l p.1, m.l p.2), m.l r.c⟩
def raw (q : Rq) : RowChecker.Row := ⟨q.1.map fun p => (toL p.1, toL p.2), toL q.2⟩
/-- The check: every row of the text is in the table T -/
def check (T : Array RowChecker.Row) (cap : Nat) (find : RowChecker.Row → Nat) (m : Map) : Bool := let y := walk t t.sp [] []
  y.2.2 && y.2.1.all (fun b => 0 < b && m.b b < cap) && (y.1.map raw ++ t.rows).all fun r => (parts (m.r r)).all fun x => T[find x]? = some x
end CompiledCircuits.HiddenVerifierText

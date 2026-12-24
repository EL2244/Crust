import LedgerRules.LimbTerms
/-! Arithmetic of E = K[z]/(z^2 + z + x^61) on limb terms, as the row lays it. ch is advice: it picks the lane of a single product. -/
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf
abbrev E := Tm × Tm
abbrev KK := K × K
def C (c : K) : Tm := ap (.cst c) []
def isC (c : K) : Tm → Bool | .app (.cst a) .nil => a = c | _ => false
def Z := C 0
def X (l : List Tm) : Tm := match l.filter (!isC 0 ·) with | [] => Z | [a] => a | a => ap .xor a
def S (c : K) (a : Tm) : Tm := if c = 0 ∨ isC 0 a then Z else if c = 1 then a else if isC 1 a then C c else ap (.sc c) [a]
def WW : K := .twoPow 64 61
def E0 : E := (Z, Z)
def E1 : E := (C 1, Z)
def is0 (e : E) := isC 0 e.1 && isC 0 e.2
def is1 (e : E) := isC 1 e.1 && isC 0 e.2
def ad (l : List E) : E := (X (l.map (·.1)), X (l.map (·.2)))
def ez (e : E) : E := (S WW e.2, X [e.1, e.2])
def cm (c : KK) (e : E) : E := let y := ez e; (X [S c.1 e.1, S c.2 y.1], X [S c.1 e.2, S c.2 y.2])
def g (l : List E) (i : Nat) : E := l.getD i E0
def w (l : List Tm) (i : Nat) : Tm := l.getD i Z
def R (n : Nat) (f : Nat → α) : List α := (List.range n).map f
def cut (n : Nat) : Nat → List α → List (List α) | f + 1, a :: l => (a :: l).take n :: cut n f ((a :: l).drop n) | _, _ => []
def es : List Tm → List E | a :: b :: l => (a, b) :: es l | _ => []
def outs (n : Nat) (q : Tm) : List Tm := R n (.out · q)
/-- products by a word -/
def dk (s : E → Tm) (q : List (E × E)) (c : Tm) : Tm := if isC 0 c && q.all (fun x => isC 0 (s x.2)) then Z else ap .dot (q.flatMap (fun x => [x.1.1, s x.2]) ++ [c])
def de (s : E → Tm) (q : List (E × E)) (c : Tm) : Tm := ap .dot (q.flatMap (fun x => [x.1.1, s x.2, x.1.2, s (ez x.2)]) ++ [c])
def fold3 (f : Tm × Tm × Tm) : E := (X [f.1, S WW f.2.2], X [f.2.1, f.2.2])
variable (ch : Tm → Bool)
/-- the running sum has three limbs (1, z, z^2) -/
def grp (one : Bool) (f : Tm × Tm × Tm) (q : List (E × E)) : Tm × Tm × Tm := let t := ap .fdot (q.flatMap (fun x => [x.1.1, x.1.2, Z, x.2.1, x.2.2, Z]) ++ [f.1, f.2.1, f.2.2])
  if 4 < q.length || one && ch t then (.out 0 t, .out 1 t, .out 2 t) else let c := fold3 f; (de (·.1) q c.1, de (·.2) q c.2, Z)
def dot (p : List (E × E)) (c : E := E0) : E := let c := p.foldl (fun c x => if is1 x.1 then ad [c, x.2] else if is1 x.2 then ad [c, x.1] else c) c
  let p := p.filter fun x => !(is1 x.1 || is1 x.2 || is0 x.1 || is0 x.2); let k := p.filter (isC 0 ·.1.2); let p := p.filter (!isC 0 ·.1.2)
  let c := (cut 8 k.length k).foldl (fun c q => (dk (·.1) q c.1, dk (·.2) q c.2)) c
  fold3 ((cut 8 p.length p).foldl (grp ch (p.length = 1)) (c.1, c.2, Z))
def mu (a b : E) : E := dot ch [(a, b)]
/-- squares of words, three a row -/
def sq3 (a b c : Tm) : List Tm := let q := ap .fdot [a, b, c, a, b, c]; [.out 0 q, X [.out 1 q, .out 2 q], .out 1 q]
def sqs : List Tm → List Tm | a :: b :: c :: l => sq3 a b c ++ sqs l | [a, b] => (sq3 a b Z).take 2 | [a] => (sq3 a Z Z).take 1 | [] => []
def kk (a b : KK) : KK := let l := kmul a.1 b.1; (l ^^^ kmul (kmul a.2 b.2) WW, kmul (a.1 ^^^ a.2) (b.1 ^^^ b.2) ^^^ l)
def frK : Nat → KK → KK | 0, a => a | n + 1, a => let b := frK n a; kk b b
def zs : Array KK := (Array.range 128).map (frK · (0, 1))
def cj (e : E) (n : Nat) : E := let z := zs.getD (n % 128) (0, 0); (X [e.1, S z.1 e.2], S z.2 e.2)
def put : List (E × Nat) → Nat → List E → List (E × Nat)
  | x :: l, s, v => if s < x.2 then (g v 0, x.2) :: put l s v.tail else x :: put l s v
  | [], _, _ => []
def nxt (l : List (E × Nat)) (s : Nat) := put l s (es (sqs ((l.filter (s < ·.2)).flatMap fun x => [x.1.1, x.1.2])))
/-- level s: the words of element i squared min(s, n_i) times -/
def lvls (l : List (E × Nat)) (n : Nat) : Array (List (E × Nat)) := ((List.range n).scanl nxt l).toArray
def fr (L : Array (List (E × Nat))) (i k : Nat) : E := cj ((L.getD (k % 64) []).getD i (E0, 0)).1 k
def sqStep (r : List E) : List E := let L := lvls (r.map (·, 1)) 1; R r.length (fr L · 1)
def eq (r : List E) : List E := r.foldl (fun T y => let p := T.map (mu ch y); T.zipWith (fun a b => ad [a, b]) p ++ p) [E1]
def tn (a b : List E) (n := 999) : List E := ((a.flatMap fun y => b.map (y, ·)).take n).map fun x => mu ch x.1 x.2
def eq6 (r : List E) (n := 999) := tn ch (eq ch (r.drop 3)) (eq ch (r.take 3)) n
/-- products of the first two, queued, n times -/
def red : Nat → List E → List E | n + 1, a :: b :: l => red n (l ++ [mu ch a b]) | _, l => l
def te (v : List E) (n : Nat) : List E := v.foldl (fun T a => T ++ (T.take (n - T.length)).map (mu ch a)) [E1]
def by_ (l : List (Nat × α)) : List (Nat × List α) := (l.map (·.1)).eraseDups.map fun k => (k, (l.filter (·.1 = k)).map (·.2))
def AND (a : Tm) (c : K) : Tm := .out 2 (ap .alu [a, C c, Z])
end CompiledCircuits.BlakeRowVerifier

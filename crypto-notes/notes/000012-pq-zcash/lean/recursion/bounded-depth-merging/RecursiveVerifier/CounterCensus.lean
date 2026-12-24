import RecursiveVerifier.NodeText
/-! The census of counters: a closed test on a compiled circuit. Every block has its control word unread, or a counter with bit 63 clear, or role 6 or 7, or the rank of a child. -/
namespace RecursiveVerifier.CounterCensus
open CompiledCircuits TowerField List
def ct (j : Nat) : Kv := vr (256 * j + 166)
/-- an op without arguments, on advised forms: its flagged values are bits -/
def bop (x : Opc × List Kv) : Res := symb ⟨(x.2.getD · []), fun _ => 0, fun _ j => x.2.getD j []⟩ 0 0 x.1 []
/-- column j = k + earlier columns + multiples of bits -/
structure Ce where
  j : Nat
  k : K
  ks : List Nat
  bs : List ((Opc × List Kv) × List (Nat × K))
deriving Inhabited
def Ce.fs (e : Ce) : List Kv := ck e.k :: e.ks.map vr ++ e.bs.flatMap fun x => x.2.map fun y => scl y.2 ((bop x.1).val.getD y.1 ([], false)).1
def Ce.ok (has : Rq → Bool) (S : Array Bool) (e : Ce) : Bool := !e.k.msb && e.ks.all (S.getD · false) &&
  e.bs.all (fun x => (bop x.1).ok && (bop x.1).rows.all has && x.2.all fun y => ((bop x.1).val.getD y.1 ([], false)).2 && !y.2.msb) && has (eqR (vr e.j) (e.fs.foldr add []))
def low (has : Rq → Bool) (S : Array Bool) (l : List Ce) : Array Bool := l.foldl (fun S e => if e.ok has S then S.setIfInBounds e.j true else S) S
def tag (has : Rq → Bool) (j : Nat) (k : K) (rk : Kv) : Bool := has (eqR (ct j) (add (ck k) (scl (.twoPow 64 55) rk)))
def lcs (g : Glue) : List Lc := g.mul.flatMap (fun r => [r.1, r.2.1, r.2.2]) ++ g.lin ++ g.dot.flatMap fun r => r.2 :: r.1.flatMap fun p => [p.1, p.2]
/-- advice: blocks whose control word no row reads; certificates; the constant of a tagged counter -/
structure Adv where
  idle : Nat → Bool
  ces : List Ce
  k : Nat → K
def off (A : Adv) (c : Nat) : Bool := c % 256 = 167 && A.idle (c / 256)
def cenT (own : Kv) (kids : List Kv) (T : Array RowChecker.Row) (cap : Nat) (A : Adv) : Bool := let i := index T; let has := fun q => let r := toRow q; decide (T[i.find r]? = some r); let S := low has (.replicate (256 * cap) false) A.ces
  (range cap).all fun j => A.idle j || S.getD (256 * j + 166) false || (6 ≤ (A.k j).toNat / 2 ^ 44 % 8 && [[], own].any (tag has j (A.k j))) || ((A.k j).toNat / 2 ^ 55 = 256 && kids.any (tag has j (A.k j)))
/-- own, kids = the forms of the rank words -/
def cen (own : Kv) (kids : List Kv) (b : ByteArray) (cap : Nat) (A : Adv) : Bool := (lcs (glueC b)).all (·.all (!off A ·.1)) && cenT own kids (tableC b) cap A
/-- under the layout L of the node's text -/
def cenN (N : NodeText.Nd) (L : Lay) := cen (L.var 1) ((range N.kids.length).map fun j => L.var (1000 * j + 1000 + 1))
end RecursiveVerifier.CounterCensus

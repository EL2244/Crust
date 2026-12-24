import LedgerRules.RecursiveNodeFrame
/-! Stock keyed BLAKE3 of at most 2,048 words over any compression function c: the root call and the calls under it. -/
namespace RecursiveGate
open CompiledCircuits TowerField Leaf
/-- counter, length and flags, chaining value, message halves -/
abbrev Cu := K × K × Dg × Dg × Dg
def lfK (n f : Nat) : K := n64 (n + 2 ^ 32 * f)
def lfk (i n : Nat) : Nat × Nat := let l := (n - 1) / 8; (if i = l then 8 * (n - 8 * l) else 64, 16 + (i % 16 == 0).toNat + 2 * (i == l || i % 16 == 15).toNat + 8 * (i == l && l < 16).toNat)
variable (c : Cf) (k : Dg) (m : List K)
def lo (u : Cu) : Dg := (c u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2).1
/-- block b, zeros behind the end -/
def bk (b : Nat) (v : Dg) : Cu := (n64 (b / 16), lfK (lfk b m.length).1 (lfk b m.length).2, v, dg m (8 * b), dg m (8 * b + 4))
/-- blocks a..a+j of a chunk: the last call, the earlier ones -/
def chn (a : Nat) : Nat → Cu × List Cu
  | 0 => (bk m a k, [])
  | j + 1 => let y := chn a j; (bk m (a + (j + 1)) (lo c y.1), y.1 :: y.2)
/-- parents over the n <= 2^h chunks from chunk a -/
def tr : Nat → Nat → Nat → Bool → Cu × List Cu
  | 0, a, _, _ => chn c k m (16 * a) (min 15 ((m.length - 1) / 8 - 16 * a))
  | h + 1, a, n, f => if n ≤ 2 ^ h then tr h a n f else let p := tr h a (2 ^ h) false; let q := tr h (a + 2 ^ h) (n - 2 ^ h) false
    ((0, lfK 64 (20 + 8 * f.toNat), k, lo c p.1, lo c q.1), p.1 :: q.1 :: (p.2 ++ q.2))
def top : Cu × List Cu := tr c k m 4 0 ((m.length + 127) / 128) true
/-- output block j -/
def xof (j : Nat) : Dg × Dg := let u := (top c k m).1; c (n64 j) u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2
end RecursiveGate

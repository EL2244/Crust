import RecursiveGate.FastDecider
/-! A stored table meets the rows of a circuit: public words, block rows (192 blocks a pass, one bit each), glue rows with their copies. -/
namespace RecursiveGate
open LedgerRules.BackendDecider CompiledCircuits TowerField
variable (st : Nat) (t : ByteArray)
/-- word c % 256 of block c / 256; st words a block are stored -/
@[inline] def wt (c : Nat) : U := if c % 256 < st then wu t (st * (c / 256) + c % 256) else 0
def asg (c : Nat) : K := (wt st t c).toBitVec
/-- bit s of the words o + 256 i, i < n, below r -/
def sl (W : Ws) (o : Nat) (s : U) : Nat → U → U
  | 0, r => r
  | n + 1, r => sl W o s n (r <<< 1 ||| (W[o + 256 * n]! >>> s &&& 1))
def cutB (g : Nat) : Fs := let W := (Array.range 49152).map fun c => wt st t (49152 * g + c)
  (Array.range 16384).map fun y => let f := fun l => sl W (16384 * l + y % 256) (.ofNat (y / 256)) 64 0; ⟨f 0, f 1, f 2⟩
def an (a b : F) : F := ⟨a.a &&& b.a, a.b &&& b.b, a.c &&& b.c⟩
/-- the matrices q, q + 1, q + 2 of the block file -/
def blkB (k : ByteArray) (q : Nat) : Bool := let O := ko k
  (par (fun g => let T := cutB st t g; Nat.all 16384 fun r _ => an (krow k T O[q]! r) (krow k T O[q + 1]! r) = krow k T O[q + 2]! r) (.range (t.size / 8 / st / 192 + 1))).all id
variable (b : ByteArray)
def rowF (o r y : Nat) : F := let tb := wn b 5; let z := 256 * wn b 1; ents b (fun x => kf (wt st t ((if x / 256 < tb then x else x + 256 * y) - z))) (cnt b o r) (o + 2 + wn b o + 4 * fst b o r) 0 0 0
def lcF (O : Array Nat) (k r q : Nat) : F := let n := wn b O[q]! * k
  if r < n then rowF st t b O[q]! (r / k) (r % k) else if r - n < wn b O[32 + q]! then rowF st t b O[32 + q]! (r - n) 0 else 0
def glueB (nb : Nat) : Bool := let O := offs b; let k := 2 ^ kb b
  (par (fun g => Nat.all (2 ^ nb) fun r _ => let L := lcF st t b O k (4 * r + g); fm (L 0) (L 1) = L 2 ∧ L 3 = 0 ∧ sum 8 (fun i => fm (L (16 + i)) (L (24 + i))) = L 8) (.range 4)).all id
/-- The test; k = block file, b = circuit, x = statement -/
def rowsB (k : ByteArray) (wide : Bool) (nb : Nat) (x : List K) : Bool := (Nat.all 8 fun j _ => asg st t (168 + j) = x.getD j 0) && glueB st t b nb && blkB st t k (3 * wide.toNat)
end RecursiveGate

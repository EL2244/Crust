import LedgerRules.SpanVerifier
/-! The table at product weights, on the block data k and the compiled circuits: decider and the true values of the two claims. -/
namespace RecursiveVerifier.ProductDecider
open LedgerRules.BackendDecider CompiledCircuits TowerField
def fT (t : T) : F := ⟨⟨t.c0⟩, ⟨t.c1⟩, ⟨t.c2⟩⟩
def gv (G eb ew : Fs) (y : Nat) : F := if 166 ≤ y % 256 ∧ y % 256 < 208 ∧ y < G.size then G[y]! else eb[y / 256]! * ew[y % 256]!
def rowv (f : Nat → F) (o : Nat) : Lc → F
  | [] => 0
  | e :: l => (let c := fT e.2; if c = 1 then f (e.1 + o) else c * f (e.1 + o)) + rowv f o l
def nrow (b : ByteArray) (O : Array Nat) (q : Nat) : Nat := wd b O[q]! * 2 ^ min (wd b 4) 13 + wd b O[32 + q]!
def valC (g : Nat) (b : ByteArray) (es : Nat → F) (er : Fs) (f : Nat → F) : F := let O := offs b; let n := 2 ^ min (wd b 4) 13; let o := 256 * wd b 1
  sum 32 fun q => if es q = 0 then 0 else es q * sum (min (nrow b O q) (2 ^ g)) fun r => er[r]! * rowv f o (matC b O n q r)
def pm (q x : Nat) : Nat := if q < 3 then x else x % 256 * 64 + x / 256
variable (k : ByteArray)
def valK (er eb ew es : Fs) : F := let T := bits eb ew; let O := ko k
  sum 6 fun q => if es[q]! = 0 then 0 else es[q]! * sum 16384 fun x => er[x]! * krow k T O[q]! (pm q x)
/-- C i = the byte array of id i -/
def val (C : Nat → ByteArray) (g ib : Nat) (er eb ew es : Fs) : F := let G := grid eb ew
  valK k er eb ew es + sum (2 ^ ib - 1) fun i => valC g (C (i + 1)) (fun q => es[q + 32 * (i + 1)]!) er (gv G eb ew)
/-- the accumulator A (point, value) is true -/
def decider (C : Nat → ByteArray) (g b ib : Nat) (A : Fs) : Bool := A.size = g + b + 8 + (5 + ib) + 1 &&
  A[g + b + 8 + (5 + ib)]! = val k C g ib (eq (A.extract 0 g)) (eq (A.extract g (g + b))) (eq (A.extract (g + b) (g + b + 8))) (eq (A.extract (g + b + 8) (g + b + 8 + (5 + ib))))
def lagv (u : F) : Fs := (Array.range 64).map fun i => prod 64 fun j => if j = i then 1 else u + om j
def v1n (u a : F) (t w s : Fs) : F := valK k (bits (lagv u) (eq (t.extract 0 8))) s (eq w) #[a, a * a, 1]
def v2n (b : ByteArray) (cf t Q : Fs) : F := let eb := eq (Q.extract 8); let ew := eq (Q.extract 0 8); let G := grid eb ew
  valC (t.size - 6) b (cf[·]!) (eq (t.extract 6)) (gv G eb ew)
/-- closed tests on the byte arrays -/
def kOk : Bool := let O := ko k; (List.range 6).all fun q => (List.range 16384).all fun r => let a := kw k (O[q]! + r)
  (List.range' (O[q]! + 16385 + a) (min (kw k (O[q]! + r + 1) - a) 16384)).all (kc k · < 16384)
def cOk (b : ByteArray) (zb nb : Nat) : Bool := let O := offs b; let n := 2 ^ min (wd b 4) 13
  wd b 1 = zb && (List.range 32).all fun q => nrow b O q ≤ 2 ^ (nb + 2) && (List.range (nrow b O q)).all fun r => (matC b O n q r).all (·.1 + 256 * zb < 2 ^ (nb + 8))
end RecursiveVerifier.ProductDecider

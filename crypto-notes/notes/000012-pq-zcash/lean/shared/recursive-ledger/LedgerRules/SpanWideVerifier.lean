import LedgerRules.SpanVerifier
/-! Vf for registries with mixed id bits and wide circuits, no region. Objects of narrow shape only (pool, seal). Repeated rows are summed once (eq is a tensor; copies start at multiples of 2^kb). Definitions only. -/
namespace LedgerRules.BackendDecider
open LedgerRules.ChainCircuits CompiledCircuits
def Sp.wide (s : Sp) : Bool := s.e[8]! = 7
/-- 32 repeated matrices at copy 0, 32 plain ones -/
def Sp.raw (s : Sp) : Array Mat := (offs s.b).pop.map fun o => (Array.range (min (wd s.b o) 524288)).map fun r => ((rowC s.b o r 0).map (en s.zb)).toArray
def grid2 (eb ew : Fs) (n : Nat) : Fs := (Array.range (46 * min n eb.size)).map fun y => eb[y / 46]! * ew[166 + y % 46]!
def rowv (g : Nat → F) (r : Array En) : F := r.foldl (fun (s : F) (x : En) => let y := g x.col; s + if x.c = 1 then y else y * x.c) 0
def ev2 (s : Sp) (M : Array Mat) (es : Nat → F) (pr pb er ew : Fs) (g : Nat → F) : F := let kb := wd s.b 4; let tb := wd s.b 5; let k := 2 ^ kb
  let u := prod kb fun i => 1 + pr[i]! + pb[i]!; let rh := if kb = 0 then er else ((Array.range (min (er.size / k) (2 ^ (s.e[0]! + 2) / k))).map fun r => sum k fun c => er[r * k + c]!)
  let H := if kb = 0 then #[] else grid2 (eq (pb.extract kb)) (ew.map (· * u)) (wd s.b 2 / k); let h := fun c => if c / 256 < tb ∨ kb = 0 then g c else H[c / 256 / k * 46 + c % 256 - 166]!
  let f := fun (m : Mat) (e : Nat → F) g => sum m.size fun r => if m[r]!.isEmpty then 0 else e r * rowv g m[r]!
  sum 32 fun q => (f M[q]! (rh[·]!) h + f M[32 + q]! (er[M[q]!.size * k + ·]!) g) * es q
def nbOf (S : Array Sp) (ib : Nat) : Nat := S.foldl (fun n s => if s.id < 2 ^ ib then max n s.e[0]! else n) 12
variable (k : ByteArray)
def decider2 (S : Array (Sp × Array Mat)) (nb ib : Nat) (A : Fs) : Bool := let ng := nb + 2; let pr := A.extract 0 ng; let pb := A.extract ng (ng + nb); let n := ng + nb + 8
  let er := eq pr; let eb := eq pb; let ew := eq (A.extract (ng + nb) n); let es := eq (A.extract n (n + 5 + ib)); let T := bits eb ew; let G := grid2 eb ew 10240; let O := ko k
  let g := fun c => if c < 2621440 then G[c / 256 * 46 + c % 256 - 166]! else eb[c / 256]! * ew[c % 256]!
  A[n + 5 + ib]! = (sum 6 fun q => es[q]! * sum 16384 fun r => er[if q < 3 then r else r % 64 * 256 + r / 64]! * krow k T O[q]! r) + S.foldl (fun a y => if y.1.id < 2 ^ ib then a + ev2 y.1 y.2 (es[32 * y.1.id + ·]!) pr pb er ew g else a) 0
def Sp.digSpan (s : Sp) (w : ByteArray) : Ws := let O := offs s.b; let x := fun a b => s.b.extract (8 * a) (8 * b)
  hsh ((List.range 64).foldl (fun v q => v ++ x O[q]! (O[q]! + 1) ++ x (O[q]! + 2) O[q + 1]!) (bytes (s.e.map (·.toUInt64)) ++ x 4 6) ++ w ++ k.extract 0 (8 * (ko k)[3]!))
def regKeyWide (S : Array Sp) : Ws := let W := (par hsh (wide k)).flatten ++ words (k.extract (8 * (ko k)[6]!) k.size)
  b2 0x6765727170 ((#[1] : Ws) ++ ka ++ W ++ (par (fun s => #[s.id, s.r0, s.r1, s.ch, s.ib].map (·.toUInt64) ++ s.digSpan k (if s.wide then bytes W else .empty)) S).flatten)
/-- as Sp.ok, with wide shapes -/
def Sp.okShape (s : Sp) : Bool := if !s.wide then s.ok && (wd s.b 4 = 0 || al) else let b := s.b; let O := offs b
    [wd b 0, wd b 1, wd b 3, wd b 6, 8 * O[64]!, s.e[1]!, s.e[3]!] = [s.id, 0, 46, 1, b.size, 106, 2] && wd b 4 ≤ 6 && s.e[0]! ≤ 17 && wd b 2 ≤ 2 ^ s.e[0]! && al &&
    (List.range 32).all (fun q => s.rows q ≤ if q < 4 ∨ q = 8 ∨ 16 ≤ q then 2 ^ (s.e[0]! + 2) else 0) && (List.range 64).all fun q => let o := O[q]!; let n := wd b o
    (List.range n).all (fun r => r = 0 ∨ wd b (o + 1 + r) ≤ wd b (o + 2 + r)) && wd b (o + 1) = (if n = 0 then 0 else wd b (o + 1 + n)) &&
    (List.range (wd b (o + 1))).all fun i => let x := wd b (o + 2 + n + 4 * i); x / 256 < wd b 2 ∧ 166 ≤ x % 256 ∧ x % 256 < 212
  where al := let b := s.b; wd b 2 % 2 ^ wd b 4 = 0 && (List.range 32).all fun q => let o := (offs b)[q]!; (List.range (wd b (o + 1))).all fun i => let x := wd b (o + 2 + wd b o + 4 * i) / 256; x < wd b 5 ∨ x % 2 ^ wd b 4 = 0
def VfRank (reg : Ws) (S : Array (Sp × Array Mat)) (top : Sp × Array Mat) (id rank : Nat) (d : Leaf.Dg) (x : Bytes) : Bool := let s := top.1; let nb := nbOf (S.map (·.1)) s.ib; let w := words ⟨x.toArray⟩; let n := 2 * nb + 16 + s.ib
  s.id = id && !s.wide && x.length % 8 = 0 && 3 * n ≤ w.size && s.r0 ≤ rank && rank ≤ s.r1 && verify k reg s top.2 rank (ws4 (decW d)) (w.extract (3 * n)) && decider2 k S nb s.ib ((Array.range n).map fun j => el w (3 * j))
end LedgerRules.BackendDecider

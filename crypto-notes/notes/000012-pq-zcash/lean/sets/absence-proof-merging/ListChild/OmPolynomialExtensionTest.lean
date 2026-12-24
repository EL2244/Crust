import ListChild.GenericOmTerm
import ListChild.ChildRelationBitWeights
/-! omG with both sides as polynomials over GF(2) (a monomial = a product of primes), compared by one test. -/
set_option linter.unusedSectionVars false
namespace CompiledCircuits.BinaryPolyCompare
open TowerProofs TowerProofs.KeccakLincheck TowerProofs.OracleLayers TowerProofs.IndexMaps LedgerRules.ChainCircuits.ChildRowRelation
open LedgerRules.ChainCircuits (U)
open CompiledCircuits.OpsTransport (Ops Hom omG)
open CompiledCircuits.SignatureRow (R)
def Po := List ℕ
instance : Add Po := ⟨List.append⟩
instance : Zero Po := ⟨[]⟩
instance : One Po := ⟨[1]⟩
instance : Mul Po := ⟨fun a b => List.flatMap (fun x => List.map (Nat.mul x) b) a⟩
def PR : List ℕ := (List.range 4000).filter fun n => n.Prime
def PA : Array ℕ := PR.toArray
def atm (s i : ℕ) (e : ℕ := 1) : Po := [PA.getD (32 * s + i) 0 ^ e]
def sL (l : List Po) : Po := List.flatten l
def sm (n : ℕ) (f : ℕ → Po) : Po := sL ((List.range n).map f)
def xk (c : U) : Po := sm 64 fun z => if tb c z then atm 0 0 z else 0
instance : Ops Po := ⟨(· + ·), fun a b c _ => sL (a.zipWith (· * ·) b) + c, id, (atm 0 1 * ·), id, fun c a => xk ⟨c⟩ * a, 0, 1, 0⟩
def e1 (i b : ℕ) : Po := if b % 2 = 0 then 1 + atm 0 i else atm 0 i
def Up (w z : ℕ) : Po := atm 1 (z % 8) * (atm 2 (z / 8 % 4) * (e1 11 (z / 32) * (e1 12 w * ((if 416 ≤ w ∧ w < 472 then atm 15 (w / 2 % 4) * e1 17 (w / 8) else e1 13 (w / 2) * atm 3 (w / 4 % 4)) * atm 12 (w / 16)))))
def Eqq (q : ℕ) : Po := e1 8 q * ((if q < 256 then e1 9 (q / 2) * (atm 4 (q / 4 % 4) * atm 5 (q / 16 % 8)) else atm 13 (q / 2 % 4) * (atm 14 (q / 8 % 8) * e1 16 (q / 64))) * (e1 7 (q / 128) * e1 15 (q / 256)))
def Ez (z : ℕ) : Po := atm 6 (z % 8) * (atm 7 (z / 8 % 4) * e1 10 (z / 32))
def vwP (e : Pd) : Po := xk (.ofNat e.co) * if e.vw = 0 then sm 64 fun z => (if tb (bm e.j) z then atm 0 0 z else 0) * Up e.w z else Up e.w e.j
def svP (s : ℕ) (l : List Pd) : Po := sL (l.map fun e => if e.src = s then vwP e else 0)
def t3P (s t q : ℕ) : Po := let f := fun j => sm 3 fun c => atm 0 1 c * svP s (pk8 t q (3 * j + c)); f 0 + atm 0 5 * f 1 + atm 0 6 * f 2
def hvP : ℕ → ℕ → Po := nv (fun h z => if h = 0 ∨ 480 < h then 0 else Up (240 + (h - 1) / 2) (z + 32 * ((h - 1) % 2))) fun a b r z => a ((z + r) % 32) + b ((z + r) % 32)
def SP : Po := sm 16 (fun l => atm 11 l * sm 25 fun j => sm 64 fun z => atm 0 14 (j % 5 + 1) * atm 8 (j / 5) * (atm 9 (z % 8) * atm 10 (z / 8)) * KeccakPerm.linB (fun j z => (if j < 21 then inSrc l j else none).elim 0 (Up · z)) j z) +
  (sm 128 (fun q => Eqq q * (t3P 0 2 q + atm 0 3 * t3P 1 2 q + atm 0 4 * t3P 2 2 q + atm 0 2 * svP 0 (pk8 0 q 0) + atm 0 2 2 * t3P 0 1 q)) +
  sm 384 fun p => Eqq (128 + p) * sm 64 fun z => let y := br hvP Up p z; Ez z * (y.2.2 + atm 0 2 * y.1 + atm 0 2 2 * y.2.1))
def OP (S : CompiledCircuits.HiddenChildVerifier.Sh) : Po := omG S (atm 0 2) (atm 0 3) (atm 0 4) (atm 0 7) (atm 0 8) (atm 0 9) (atm 0 10) (atm 0 11) (atm 0 12) (atm 0 13) (atm 0 14) (atm 0 15) (atm 0 16) (atm 0 17) [1, atm 0 5, atm 0 6] (R 4 fun i => e1 8 i * e1 9 (i / 2)) (R 4 (atm 4)) (R 8 (atm 5)) (R 16 (atm 11))
  (R 8 (atm 1)) (R 4 (atm 2)) (R 2 (e1 11)) (R 4 fun i => e1 12 i * e1 13 (i / 2)) (R 4 (atm 3)) (R 32 (atm 12)) (R 8 (atm 6)) (R 4 (atm 7)) (R 5 (atm 8)) (R 8 (atm 9)) (R 8 (atm 10)) (R 4 (atm 13)) (R 8 (atm 14)) (R 4 (atm 15)) (R 4 fun i => e1 10 i * e1 8 (i / 2))
def paired : List ℕ → Bool
  | a :: b :: l => if a = b then paired l else false
  | l => l.isEmpty
def omOk (S : CompiledCircuits.HiddenChildVerifier.Sh) : Bool := 512 ≤ PR.length && paired (List.mergeSort (OP S + SP : Po) Nat.ble)
end CompiledCircuits.BinaryPolyCompare

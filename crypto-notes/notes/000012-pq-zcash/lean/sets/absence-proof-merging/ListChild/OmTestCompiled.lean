import ListChild.GenericOmTerm
import ListChild.ChildRelationRowFacts
import TowerProofs.KeccakPermutation
/-! The polynomial test over GF(2) in a form for the compiled check, shown to be the same test. -/
namespace CompiledCircuits.BinaryPolyTest
open TowerProofs LedgerRules.ChainCircuits.ChildRowRelation
open LedgerRules.ChainCircuits (U)
open CompiledCircuits.OpsTransport (Ops omG)
open CompiledCircuits.SignatureRow (R)
def Po := List Nat
instance : Add Po := ⟨List.append⟩
instance : Zero Po := ⟨[]⟩
instance : One Po := ⟨[1]⟩
instance : Mul Po := ⟨fun a b => List.flatMap (fun x => List.map (Nat.mul x) b) a⟩
def pk8 (t q ka : Nat) : List Pd := if ka < 8 then pl t (q % 16) (q / 16) ka else []
def nd (h : Nat) : Nat × Nat × Nat × Nat := nodes.getD (h - 481) (0, 0, 0, 0)
def nv {M} (b : Nat → M) (op : M → M → Nat → M) (h : Nat) : M := if _ : 480 < h ∧ (nd h).2.1 < h ∧ (nd h).2.2.1 < h ∧ (nd h).2.2.2 ∈ [7, 8, 12, 16] then op (nv b op (nd h).2.1) (nv b op (nd h).2.2.1) (nd h).2.2.2 else b h
decreasing_by all_goals omega
def shl {M} [Zero M] (f : Nat → M) (z : Nat) : M := if z = 0 then 0 else f (z - 1)
def br {M} [Add M] [Zero M] (v u : Nat → Nat → M) (p z : Nat) : M × M × M :=
  if p < 120 ∨ 128 ≤ p then let e := adds.getD (2 * p + z / 32) (0, 0, 0); let k := fun z => v e.1 z + v e.2.1 z + v e.2.2 z
    (shl (fun z => v e.1 z + v e.2.2 z) (z % 32), shl (fun z => v e.1 z + v e.2.1 z) (z % 32), k (z % 32) + shl k (z % 32))
  else let s := (p - 120) / 4; let h := p % 4; let c := if z = 0 then (if h = 0 then 0 else u (407 + 4 * s + h) 63) else u (408 + 4 * s + h) (z - 1)
    (u (244 - 4 * s + h) z + c, u (240 + 8 * s + h) z + c, u (240 + 8 * s + h) z + u (408 + 4 * s + h) z)
class PA where
  n : Nat
  a : Nat → Nat → Nat → Po
  nv : (Nat → Nat → Po) → ((Nat → Po) → (Nat → Po) → Nat → Nat → Po) → Nat → Nat → Po
section
variable [PA]
abbrev atm (s i : Nat) (e : Nat := 1) : Po := PA.a s i e
def sL (l : List Po) : Po := List.flatten l
def sm (n : Nat) (f : Nat → Po) : Po := sL ((List.range n).map f)
def xk (c : U) : Po := sm 64 fun z => if tb c z then atm 0 0 z else 0
instance : Ops Po := ⟨(· + ·), fun a b c _ => sL (a.zipWith (· * ·) b) + c, id, (atm 0 1 * ·), id, fun c a => xk ⟨c⟩ * a, 0, 1, 0⟩
def e1 (i b : Nat) : Po := if b % 2 = 0 then 1 + atm 0 i else atm 0 i
def Up (w z : Nat) : Po := atm 1 (z % 8) * (atm 2 (z / 8 % 4) * (e1 11 (z / 32) * (e1 12 w * ((if 416 ≤ w ∧ w < 472 then atm 15 (w / 2 % 4) * e1 17 (w / 8) else e1 13 (w / 2) * atm 3 (w / 4 % 4)) * atm 12 (w / 16)))))
def Eqq (q : Nat) : Po := e1 8 q * ((if q < 256 then e1 9 (q / 2) * (atm 4 (q / 4 % 4) * atm 5 (q / 16 % 8)) else atm 13 (q / 2 % 4) * (atm 14 (q / 8 % 8) * e1 16 (q / 64))) * (e1 7 (q / 128) * e1 15 (q / 256)))
def Ez (z : Nat) : Po := atm 6 (z % 8) * (atm 7 (z / 8 % 4) * e1 10 (z / 32))
def vwP (e : Pd) : Po := xk (.ofNat e.co) * if e.vw = 0 then sm 64 fun z => (if tb (bm e.j) z then atm 0 0 z else 0) * Up e.w z else Up e.w e.j
def svP (s : Nat) (l : List Pd) : Po := sL (l.map fun e => if e.src = s then vwP e else 0)
def t3P (s t q : Nat) : Po := let f := fun j => sm 3 fun c => atm 0 1 c * svP s (pk8 t q (3 * j + c)); f 0 + atm 0 5 * f 1 + atm 0 6 * f 2
def hvP : Nat → Nat → Po := PA.nv (fun h z => if h = 0 ∨ 480 < h then 0 else Up (240 + (h - 1) / 2) (z + 32 * ((h - 1) % 2))) fun a b r z => a ((z + r) % 32) + b ((z + r) % 32)
def SP : Po := sm 16 (fun l => atm 11 l * sm 25 fun j => sm 64 fun z => atm 0 14 (j % 5 + 1) * atm 8 (j / 5) * (atm 9 (z % 8) * atm 10 (z / 8)) * KeccakPerm.linB (fun j z => (if j < 21 then inSrc l j else none).elim 0 (Up · z)) j z) +
  (sm 128 (fun q => Eqq q * (t3P 0 2 q + atm 0 3 * t3P 1 2 q + atm 0 4 * t3P 2 2 q + atm 0 2 * svP 0 (pk8 0 q 0) + atm 0 2 2 * t3P 0 1 q)) +
  sm 384 fun p => Eqq (128 + p) * sm 64 fun z => let y := br hvP Up p z; Ez z * (y.2.2 + atm 0 2 * y.1 + atm 0 2 2 * y.2.1))
def OP (S : CompiledCircuits.HiddenChildVerifier.Sh) : Po := omG S (atm 0 2) (atm 0 3) (atm 0 4) (atm 0 7) (atm 0 8) (atm 0 9) (atm 0 10) (atm 0 11) (atm 0 12) (atm 0 13) (atm 0 14) (atm 0 15) (atm 0 16) (atm 0 17) [1, atm 0 5, atm 0 6] (R 4 fun i => e1 8 i * e1 9 (i / 2)) (R 4 (atm 4)) (R 8 (atm 5)) (R 16 (atm 11))
  (R 8 (atm 1)) (R 4 (atm 2)) (R 2 (e1 11)) (R 4 fun i => e1 12 i * e1 13 (i / 2)) (R 4 (atm 3)) (R 32 (atm 12)) (R 8 (atm 6)) (R 4 (atm 7)) (R 5 (atm 8)) (R 8 (atm 9)) (R 8 (atm 10)) (R 4 (atm 13)) (R 8 (atm 14)) (R 4 (atm 15)) (R 4 fun i => e1 10 i * e1 8 (i / 2))
def paired : List Nat → Bool
  | a :: b :: l => if a = b then paired l else false
  | l => l.isEmpty
@[noinline, nospecialize] def omG' (S : CompiledCircuits.HiddenChildVerifier.Sh) : Bool := 512 ≤ PA.n && paired (List.mergeSort (OP S + SP : Po) Nat.ble)
end
def primes : List Nat := (List.range 4000).filter fun n => 2 ≤ n && (List.range n).all fun m => m < 2 || n % m ≠ 0
def prA : Array Nat := primes.toArray
def omOk (S : CompiledCircuits.HiddenChildVerifier.Sh) : Bool := @omG' ⟨primes.length, fun s i e => [prA.getD (32 * s + i) 0 ^ e], nv⟩ S
end CompiledCircuits.BinaryPolyTest

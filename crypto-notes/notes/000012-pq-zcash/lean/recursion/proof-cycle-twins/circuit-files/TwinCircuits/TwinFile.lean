import TwinCircuits.ProofCallGates
import LedgerRules.SpanNarrowBlocks
/-! What a twin file is: the fixed file with the gates' output words moved to extra words. Columns are counted from the zone's end, as in matC. -/
namespace TwinCircuits.FileTests
open CompiledCircuits TowerField RecursiveVerifier.NodeText LedgerRules.BackendDecider
def nc (b : ByteArray) : Nat := 2 ^ min (wd b 4) 13
def nr (b : ByteArray) (O : Array Nat) (q : Nat) : Nat := wd b O[q]! * nc b + wd b O[32 + q]!
/-- f holds for each row of each matrix, all copies -/
def allM (b : ByteArray) (f : Nat → Nat → Lc → Bool) : Bool := let O := offs b; let k := nc b
  (par (fun x => let q := x / 4; Nat.all ((nr b O q + 3) / 4) fun r _ => f q (4 * r + x % 4) (matC b O k q (4 * r + x % 4))) (.range 128)).all id
variable (ν : Nat → Nat) (b b' : ByteArray)
/-- same head and sizes; each row of b' is the row of b with its columns renamed -/
def isTwin : Bool := let O := offs b'; let k := nc b'
  (b.size = b'.size ∧ offs b = O ∧ (List.range 8).map (wd b) = (List.range 8).map (wd b') ∧ O.map (wd b) = O.map (wd b')) && allM b fun q r l => matC b' O k q r = l.map fun e => (ν e.1, e.2)
def vn : Tm → Nat | .app (.var v) _ => v + 1 | _ => 0
/-- r, u, key and message of each gate -/
def gts (s : S) : List (List Tm × List Tm × List Tm) := s.z.filterMap fun | .app (.ext c) a => let n := 4 + 4 * (c / 2 % 2); let x := args a; some (x.take n, (x.drop n).take n, x.drop (2 * n)) | _ => none
variable (xb : Nat → Bool) (cap : Nat) (s : S) (var : Nat → Kv)
/-- the column of a variable (0: none); a second half of a wide block as the file names it -/
def col (t : Tm) : Nat := match vn t, var (vn t - 1) with | _ + 1, [(c, 1)] => c | _, _ => 0
def raw (c : Nat) : Nat := if xb (c / 256) ∧ 180 ≤ c % 256 ∧ c % 256 < 184 then c + 10 else c
def mark (l : List Nat) : ByteArray := l.foldl (·.set! · 1) ⟨.replicate (256 * cap) 0⟩
def cnt (m : ByteArray) : Nat := m.foldl (· + ·.toNat) 0
/-- columns of r, as the file names them, and of u -/
def mvs : List (Nat × Nat) := (gts s).flatMap fun g => (g.1.zip g.2.1).map fun x => (raw xb (col var x.1), col var x.2)
/-- ν moves exactly the words r, one to one (μ back), onto the words u; these are aux words of committed blocks that no row of b and no bit row of k reads; w = 1 if wide -/
def freeOk (k : ByteArray) (w : Nat) : Bool := let l := mvs xb s var; let R := mark cap (l.map (·.1)); let M := Std.HashMap.ofList (l.map (·.swap)); let μ := fun c => M.getD c c; let O := ko k
  (l.all fun x => (180 ≤ x.1 % 256 ∧ x.1 % 256 < 188 + 6 * w ∧ 193 + w ≤ x.2 % 256 ∧ x.2 % 256 < 208 + 4 * w ∧ x.2 < 256 * cap) ∧ ν x.1 = x.2 ∧ μ x.2 = x.1) && (w ≤ 1 ∧ wd b 3 = 42 + 4 * w ∧ cnt R = l.length ∧ ∀ g ∈ gts s, g.1.length = g.2.1.length ∧ ∀ r ∈ g.1, col var r % 256 < 188) &&
    allM b (fun _ _ l => l.all fun e => if R.get! e.1 = 1 then true else ν e.1 = e.1 ∧ μ e.1 = e.1) && (List.range 3).all fun q => (List.range 16384).all fun r => (kl k O[q + 3 * w]! r).all (· % 256 < 193 + w)
def cols (r : RowChecker.Row) : List Nat := (r.c ++ r.ps.flatMap fun p => p.1 ++ p.2).map (·.1)
/-- the blocks of proof calls, with 'both halves'; the trapdoor call, and the key derivation unless kg, stay code -/
def gbl (kg : Bool) : List (Nat × Bool) := s.c.filterMap fun x => let B := match x.2.a.getLastD .nil with | .app (.cst c) _ => col var (FrameRows.v c.toNat) / 256 | _ => 0
  match x.2.o with | .call _ f hi => if x.1 = 98 ∨ f = 75 ∧ !kg then none else some (B, hi) | _ => some (B, false)
def outs (kg : Bool) : List Nat := (gbl s var kg).flatMap fun x => List.range' (256 * x.1 + if x.2 then 180 else 184) (if x.2 then 8 else 4)
def tab0 : Array RowChecker.Row := let n := nc b'; GenericNodeText.tabF b' xb fun m r => m ≤ r || r % n = 0
/-- J (advice) holds the output words of gate blocks and else only input words of gate blocks, alike in all copies; each row that touches J equates two words of J -/
def innerOk (kg : Bool) (J : ByteArray) : Bool := let n := nc b'; let o := outs s var kg; let I := mark cap o; let G := mark cap ((gbl s var kg).map (·.1)); let t := wd b' 5 - wd b' 1
  J.size = 256 * cap && o.all (J.get! · = 1) && Nat.all J.size (fun c _ => (J.get! c = 0 ∨ I.get! c = 1 ∨ G.get! (c / 256) = 1 ∧ 168 ≤ c % 256 ∧ c % 256 < 180) ∧ (c / 256 < t ∨ J.get! c = J.get! (c - 256 * ((c / 256 - t) % n)))) &&
    (tab0 b' xb).all fun r => (cols r).all (J.get! · = 0) || match r with | ⟨[], [x, y]⟩ => x.2 = y.2 ∧ J.get! x.1 = 1 ∧ J.get! y.1 = 1 | _ => false
/-- variables that a gate shows: as they are, or the two sides of sw -/
def sides : Tm → List Nat
  | .app .xor (.cons x (.cons (.app .gate (.cons (.app .xor (.cons _ (.cons y _))) _)) _)) => [vn x, vn y]
  | t => [vn t]
/-- all proof words are shown -/
def wholeOk : Bool := let A := ((gts s).foldl (fun (A : ByteArray) g => (g.2.1 ++ g.2.2).foldl (fun A t => (sides t).foldl (·.set! · 1) A) A) ⟨.replicate (s.nv + 1) 0⟩).set! 0 0
  s.ev.all fun | .p v => A.get! (v + 1) = 1 | _ => true
end TwinCircuits.FileTests

import Proof.Kem.Jobs
import Proof.Lanes.Use
import Proof.Math.KemLayers
/-! # The vector-arithmetic claim for a job -/
namespace PQ.Kem
open Lanes Spec.Kem

def Form.size (F : Form) : Nat := F.width * F.words / 8

def In.size (T : Target) : In → Nat
  | .form s => (T.form s).size
  | .bits n | .skip n => n

/-- A variable for each entry of a polynomial and for each bit. -/
def In.vars : In → Nat
  | .form _ => 256
  | .bits n => 8 * n
  | .skip _ => 0

def varAt (ins : List In) (j : Nat) : Nat := ((ins.take j).map In.vars).sum

def In.words (T : Target) : In → Words
  | .form s => let F := T.form s; ⟨F.size / 8, F.width, true, F.lo, F.hi⟩
  | .bits n => ⟨n / 8, 1, false, 0, 1⟩
  | .skip n => ⟨n / 8, 64, false, 0, 2 ^ 64 - 1⟩

def moved (base : Nat) (l : List (Int × Nat)) : Lin := ⟨0, l.map fun t => (t.1, base + t.2)⟩

def In.facts (T : Target) (w v : Nat) : In → List Fact
  | .form s => (List.range (T.form s).words).map fun l => .cong (piece w (T.form s).width l true) (moved v ((T.form s).terms l))
  | .bits n => (List.range (8 * n)).map fun i => .is (piece w 1 i) (v + i)
  | .skip _ => []

def lin (l : List (Int × Nat)) (exact cut := false) : Line := .lin ⟨0, l⟩ exact cut

def run (c : Int) (v n : Nat) : List (Int × Nat) := (List.range n).map fun t => (c, v + t)
def field (v d : Nat) : List (Int × Nat) := (List.range d).map fun t => (((2 ^ (1 * t) : Nat) : Int), v + t)

def fwdLines (src len : Nat) : List Line := block 256 fun i =>
  let z := power (bitRev7 (128 / len + i / (2 * len)))
  if i % (2 * len) < len then lin [(1, src + i), (z, src + (i + len))] else lin [(1, src + (i - len)), (-z, src + i)]

def bwdLines (src len : Nat) : List Line := block 256 fun i =>
  let z := power (bitRev7 (256 / len - 1 - i / (2 * len)))
  if i % (2 * len) < len then lin [(1, src + i), (1, src + (i + len))] else lin [(z, src + i), (-z, src + (i - len))]

def layers (mk : Nat → Nat → List Line) : List Nat → Nat → Nat → List Line
  | [], _, _ => []
  | len :: r, src, dst => mk src len ++ layers mk r dst (dst + 256)

/-- The four products of pair `m` in term `t` of a row. -/
def productAt (k m t c : Nat) : Nat := 4 * k * m + 4 * t + c

def rowTerms (n k i : Nat) : Nat → List (Int × Nat)
  | 0 => []
  | t + 1 => rowTerms n k i t ++
    if i % 2 = 0 then [(1, n + productAt k (i / 2) t 0), (root i, n + productAt k (i / 2) t 1)]
    else [(1, n + productAt k (i / 2) t 2), (1, n + productAt k (i / 2) t 3)]

/-- The lines from variable `n` on, and the first variable of the result. On x86-64 fields are read as signed. -/
def PE.lines (T : Target) (v : Nat → Nat) : PE → Nat → List Line × Nat
  | .held j, _ => ([], v j)
  | .cbd η j, n => (block 256 fun i => lin (run 1 (v j + 2 * i * η) η ++ run (-1) (v j + (2 * i * η + η)) η) true true, n)
  | .expand d j, n =>
    if d = 1 then (block 256 fun i => lin [(1665, v j + i)], n) else
    (block 256 (fun i => lin (if T.a64 then field (v j + d * i) d
        else field (v j + d * i) (d - 1) ++ [(-((2 ^ (d - 1) : Nat) : Int), v j + d * i + (d - 1))]) true true) ++
      block 256 fun i => .fn d [n + i], n + 256)
  | .decode12 j, n => (block 256 fun i => lin (field (v j + 12 * i) 12) true true, n)
  | .ntt e, n => let r := e.lines T v n
    (r.1 ++ layers fwdLines Math.Kem.lens r.2 (n + r.1.length), n + r.1.length + 1536)
  | .inv e, n => let r := e.lines T v n
    (r.1 ++ (layers bwdLines Math.Kem.lens.reverse r.2 (n + r.1.length) ++ block 256 fun i => lin [(3303, n + r.1.length + 1536 + i)]),
      n + r.1.length + 1792)
  | .add a b, n => let r := a.lines T v n; let s := b.lines T v (n + r.1.length)
    (r.1 ++ (s.1 ++ block 256 fun i => lin [(1, r.2 + i), (1, s.2 + i)]), n + r.1.length + s.1.length)
  | .sub a b, n => let r := a.lines T v n; let s := b.lines T v (n + r.1.length)
    (r.1 ++ (s.1 ++ block 256 fun i => lin [(1, r.2 + i), (-1, s.2 + i)]), n + r.1.length + s.1.length)
  | .dot k a b, n =>
    (block (512 * k) (fun u => let (m, t, c) := (u / (4 * k), u % (4 * k) / 4, u % 4)
        .mul (v (a + t) + (2 * m + c % 2)) (v (b + t) + (2 * m + (c + 1) / 2 % 2))) ++
      block 256 fun i => lin (rowTerms n k i k) false true, n + 512 * k)

/-- The code compresses `2^s x` modulo q. -/
def scale (T : Target) (d : Nat) : Nat := if d = 1 ∧ !T.a64 then 0 else d

def lift (T : Target) (_d : Nat) : Int := T.lift

def unpacker (d : Nat) : List Step := [.div ⟨2 ^ d, [(2 * 3329, 0)]⟩ (2 ^ (d + 1))]
def packer (s d : Nat) (c : Int) : List Step :=
  [.mod ⟨-(1665 ^ s % 3329 * c), [(1665 ^ s % 3329, 0)]⟩ 3329, .div ⟨3329, [(2 ^ (d + 1), 1)]⟩ 6658, .mod ⟨0, [(1, 2)]⟩ (2 ^ d)]
def small (T : Target) : List (List Step) := (List.range 12).map unpacker ++ (List.range 12).map fun d => packer (scale T d) d (lift T d)

def formFacts (F : Form) (base : Nat) : List Fact :=
  (List.range F.words).map (fun l => .range (piece 0 F.width l true) F.lo F.hi) ++
  (List.range F.words).map fun l => .cong (piece 0 F.width l true) (moved base (F.terms l))

def Out.expr : Out → PE
  | .form _ e | .pack12 e | .squeeze _ e => e
  | .unpack => .decode12 0

/-- Further lines from `n` on and the facts, for a result from variable `b` on. -/
def Out.ending (T : Target) (n b : Nat) : Out → List Line × List Fact
  | .form s _ => ([], formFacts (T.form s) b)
  | .pack12 _ => (block 256 fun i => .red (b + i), packed 0 12 n)
  | .squeeze d _ => (block 256 (fun i => .lin ⟨lift T d, [(2 ^ scale T d, b + i)]⟩ false false) ++ block 256 fun i => .fn (12 + d) [n + i], packed 0 d (n + 256))
  | .unpack => ([], formFacts (T.form (.plain 0 4095)) b ++ [.within ⟨64, 0, 64, false⟩ ((List.range 256).map fun i => (b + i, 0, 3328))])

def Job.claim (J : Job) (T : Target) : Claim :=
  let free := varAt J.ins J.ins.length
  let r := J.out.expr.lines T (varAt J.ins) free
  let e := J.out.ending T (free + r.1.length) r.2
  { q := 3329, free, small := small T, lines := r.1 ++ e.1, words := J.ins.map (In.words T), post := e.2
    pre := J.ins.zipIdx.flatMap fun x => x.1.facts T (start (J.ins.map (In.size T)) x.2) (varAt J.ins x.2) }

/-- Bytes are variables: key, other, and the two ciphertexts. -/
def selectClaim (n : Nat) : Claim where
  q := 3329
  free := 64 + 2 * n
  small := [[.ite ⟨0, [(1, 0)]⟩ ⟨0, [(1, 1)]⟩ ⟨0, [(1, 2)]⟩]]
  lines := block n (fun i => lin [(1, 64 + i), (-1, 64 + n + i)] true) ++
    (.any ((List.range n).map (64 + 2 * n + ·)) :: .lin ⟨1, [(-1, 64 + 3 * n)]⟩ true false ::
      block 32 fun i => .fn 0 [64 + 3 * n + 1, i, 32 + i])
  words := [⟨8 + n / 4, 8, false, 0, 255⟩]
  pre := (List.range (64 + 2 * n)).map fun i => .is (piece 0 8 i) i
  post := (List.range 32).map fun i => .is (piece 0 8 i) (64 + 3 * n + 2 + i)

end PQ.Kem

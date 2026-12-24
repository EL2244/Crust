import NistP.Kernel.For.ArmLift
import NistP.Arith.LanesPlan
import NistP.Arith.Hint.Text
import NistP.Cores.Common.Spec
/-!
# P-384 in NEON lanes: elements as halves of fourteen words

A record of fourteen words holds two elements in limbs of 28 bits, one in the low halves and one in the high halves.
An element `a` is held as `a R` with `R = 2 ^ 196`.
-/
namespace NistP.Cores.P384Neon
open Isa NistP.Arith NistP.Arith.Lanes NistP.Word Isa.Word

/-- The limbs of one element of the record at word `b`. -/
def lane (b : Nat) (p : Part) : List (Nat × Part) := (List.range 14).map fun i => (b + 2 * (i % 7) + i / 7, p)
def both (b n : Nat) : List (Nat × Part) := (List.range n).flatMap fun j => lane (b + 14 * j) .lo ++ lane (b + 14 * j) .hi

def R : Int := 2 ^ 196
def invR : Int := 0xafffffffbfffffffe00000000000000010000000100000000fffffffffffffff4fffffff9000000060000000cfffffff
def weight (i : Nat) : Int := invR * 2 ^ (28 * i) % params384.p

theorem R_invR : ((R : Int) : ZMod params384.p) * (invR : Int) = 1 := by
  have : ((R * invR - 1 : Int) : ZMod params384.p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by decide +kernel)
  push_cast at this; exact sub_eq_zero.1 this

/-- The range of the thirteen low limbs, and that of the top limb. -/
structure Bound where
  (low top : Rng)
  deriving DecidableEq

def Bound.at (r : Bound) (i : Nat) : Rng := if i < 13 then r.low else r.top
def exact : Bound := ⟨⟨0, 2 ^ 28 - 1⟩, ⟨0, 2 ^ 20 - 1⟩⟩
def tight : Bound := ⟨⟨-2 ^ 8, 2 ^ 28 - 1 + 2 ^ 8⟩, ⟨-2 ^ 25, 2 ^ 25⟩⟩
/-- Holds a tight element or its complement. -/
def turned : Bound := ⟨⟨-(2 ^ 28 - 1 + 2 ^ 9), 2 ^ 28 - 1 + 2 ^ 9⟩, ⟨-2 ^ 26, 2 ^ 26⟩⟩

def el (b : Nat) : Fe := (List.range 14).map fun i => (b + i, weight i)

/-- The side `d` about `n` words, then elements within the bounds `rs`. -/
def els (rs : List Bound) (n : Nat := 0) (d : Side := noSide) : Side :=
  { d with words := d.words ++ rs.zipIdx.flatMap fun e => (List.range 14).map fun i => (n + 14 * e.2 + i, e.1.at i)
           elems := d.elems ++ (List.range rs.length).map fun j => el (n + 14 * j) }

/-- `n` numbers in six words each. -/
def numbers (n : Nat) : Side := { noSide with elems := (List.range n).map fun j => limbs 64 (6 * j) 6 }

/-! What has been found (not trusted): functions, certificates, and the ranges of the parts. -/

structure Found where
  fns : Array (String × Option Fn)
  certs : Array Cert
  parts : Array Hint.Job

def Found.read (fns certs parts : String) : Found :=
  ⟨(parseTable fns).toOption.getD #[], ((certs.splitOn "\n").map Cert.ofText).toArray, (Hint.parseJobs parts).toOption.getD #[]⟩

def Found.fn (d : Found) (n : String) : Fn := ((d.fns.find? (·.1 == n)).bind (·.2)).getD default

/-- The parts: sums of limbs, and multiplications with their reductions and carries. -/
def Found.items (d : Found) : Plan :=
  d.parts.toList.zipIdx.map fun e => 
    ⟨d.fn e.1.fn, .pure (d.certs.getD e.2 default), [], wholeWords (d.fn e.1.fn).outs.length, e.1.spec.inp, e.1.spec.out⟩

/-- The certificates after those of the parts. -/
def Found.cert (d : Found) (k : Nat) (t : Chain) : Cert :=
  let c := d.certs.getD (d.parts.size + k) default
  { c with equiv := EquivFind.find params384.p c.prog t }

/-- The functions `r` have the numbers from `n` on. -/
def behind (n : Nat) (l r : Plan) : Plan := (List.range n).map (l.getD · { f := default }) ++ r

theorem behind_table {n l r i f} (h : r.table[i]? = some f) : (behind n l r).table[n + i]? = some f := by
  rw [behind, Plan.table, List.map_append, List.getElem?_append_right (by simp)]
  simpa [Plan.table] using h

def vars (b n : Nat) : List Expr := (List.range n).map fun i => .var (b + i)
def lins (b n : Nat) : List Net.Lin := (List.range n).map fun i => .var (b + i)

def leaveChain : Chain := ⟨1, [], [.smul R (.var 0)]⟩

def hasChain (p : Plan) (id : Nat) (t : Chain) : Bool := (p[id]?.bind (·.chain)) == some t

theorem rel_chain {m : Nat} {p : Plan} {S id t} (h : hasChain p id t = true) (a b : List (ZMod m)) : p.rel S id a b ↔ b = t.eval a := by
  simp only [hasChain, beq_iff_eq, Option.bind_eq_some_iff] at h
  obtain ⟨x, e, h⟩ := h
  unfold Plan.rel
  unfold Item.chain at h
  rw [e]
  split at h <;> simp_all

theorem rel_hand {m : Nat} {p : Plan} {S id y} (e : p[id]? = some y) (hy : (y.how matches .words) ∨ (y.how matches .given ..)) (a b : List (ZMod m))
    (k : p.rel S id a b) : S id a b := by
  unfold Plan.rel at k
  rw [e] at k
  cases eh : y.how <;> simp_all

end NistP.Cores.P384Neon

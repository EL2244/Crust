import NistP.Edge.Core
import NistP.Entries.Spec
/-!
# Statements about calls

One form for functions on buffers, with the signatures and specifications of the theorems on assembly: as a claim
about a function of a program (`Does`) and as what is taken of a function outside it (`Obeys`).
-/
namespace NistP.Edge
open Isa (Arg W)

/-- The bytes `l` may be read at `p`. -/
def Mem.Holds (m : Mem) (p : Ptr) (l : Bytes) : Prop := m.ok p l.length 1 = true ∧ m.read p l.length = l.map .byte

def Mem.writes (m : Mem) : List (Ptr × Bytes) → Mem
  | [] => m
  | x :: r => (m.write x.1 (x.2.map .byte)).writes r

/-- The places of the inputs or of the outputs, with their sizes. -/
def places (args : List Arg) (ps : List Ptr) (out : Bool) : List (Ptr × Nat) :=
  ((ps.zip args).filter (·.2.out == out)).map fun x => (x.1, x.2.size)

/-- `x` lists as many strings as there are places, each of the size of its place. -/
def Sized (l : List (Ptr × Nat)) (x : List Bytes) : Prop := x.map (·.length) = l.map (·.2)

/-- For pointers that are multiples of `al`, inputs that hold bytes, and outputs that may be written and don't overlap
one another (with `over` they may overlap inputs), the call ends, writes its outputs and nothing else, and meets `spec`;
the status is its value if it has one. -/
def Meets (call : List Val → Mem → Val → Mem → Prop) (ready : Mem → Prop) (args : List Arg) (al : Nat) (over value : Bool)
    (spec : Entries.Spec) : Prop :=
  ∀ (m : Mem) (ps : List Ptr) (ins : List Bytes), ready m → ps.length = args.length →
    Sized (places args ps false) ins →
    (∀ x ∈ (places args ps false).zip ins, m.Holds x.1.1 x.2 ∧ m.ok x.1.1 x.1.2 al = true) →
    (∀ x ∈ places args ps true, m.room x.1 x.2 al = true) →
    (places args ps true).Pairwise (fun x y => x.1.apart x.2 y.1 y.2 = true) →
    (over = false → ∀ x ∈ places args ps true, ∀ y ∈ places args ps false, x.1.apart x.2 y.1 y.2 = true) →
    ∃ (st : W) (outs : List Bytes), Sized (places args ps true) outs ∧
      call (ps.map .ptr) m (if value then .int st.toNat else .unset) (m.writes (((places args ps true).map (·.1)).zip outs)) ∧
      st.toNat < 2 ^ 31 ∧ spec (ins.map (·.map (·.toBitVec))) st (outs.map (·.map (·.toBitVec)))

def Does (P : Program) (X : Outside) (f : String) : List Arg → Nat → Bool → Bool → Entries.Spec → Prop :=
  Meets (fun a m v m' => ∃ seen, Runs P X f a m v m' seen) P.Loaded

def Obeys (X : Outside) (f : String) : List Arg → Nat → Bool → Bool → Entries.Spec → Prop :=
  Meets (fun a m v m' => X f a m = some (v, m')) fun _ => True

end NistP.Edge

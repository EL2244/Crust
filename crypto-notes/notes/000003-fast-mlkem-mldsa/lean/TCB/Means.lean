import TCB.Routine
import Spec.Keccak
import NistP.Edge.Core
/-!
# Contracts on byte strings, for assembly and for C

Inputs and results are listed as byte strings: one for each word, each span of a buffer and each pointer of a list, in the
order of the arguments, and last the return value. `Obeys` is the statement
for a function external to a C program, which the theorems about C assume.
-/
namespace PQ
open Isa (W bytesOf)
open NistP.Edge
open Spec.Keccak (permute absorb pad)

abbrev Bytes := List Spec.Byte

/-- Strings of the given sizes, each starting at a word boundary. -/
def cut : List Nat → List W → List Bytes
  | [], _ => []
  | n :: r, x => bytesOf x n :: cut r (x.drop ((n + 7) / 8))

def Sig.inSizes (g : Sig) : List Nat :=
  g.params.flatMap fun
    | .word _ => [8]
    | .const _ => []
    | .buffer _ _ l _ _ _ => l.map fun s => s.2 - s.1
    | .pointers _ _ l _ _ n s => (l.map fun s => s.2 - s.1) ++ List.replicate n (s.2 - s.1)

def Sig.outSizes (g : Sig) : List Nat :=
  (g.params.flatMap fun
    | .buffer _ _ _ l _ _ => l.map fun s => s.2 - s.1
    | _ => []) ++ if g.status then [8] else []

/-- Rate, suffix and string. -/
abbrev Hash := Nat × Spec.Byte × Bytes

/-- The states from which the sponge squeezes. -/
def Hash.states [Perm] (h : Hash) (n : Nat) : Spec.Keccak.State := Nat.repeat permute n (absorb h.1 (pad h.1 h.2.1 h.2.2))

/-- A contract: signature, precondition and postcondition. -/
structure Meaning where
  sig : Sig
  pre : List Bytes → Prop
  post : List Bytes → List Bytes → Prop
  /-- What a call may leak about inputs that are not public. -/
  shows : List Bytes → List Bytes := fun _ => []
  /-- When a C function may fail, returning 0 without results. -/
  fails : List Bytes → Prop := fun _ => False
  /-- The hashes of public strings that a C function may leak, as a function of its other leakage; `none` if it has no secret input. -/
  hashes : List Bytes → Option (List Hash) := fun _ => some []

/-- Which inputs are public. -/
def Sig.inPublic (g : Sig) : List Bool :=
  g.params.flatMap fun
    | .word pub => [pub]
    | .const _ => []
    | .buffer _ _ l _ _ pub => l.map fun _ => pub
    | .pointers _ _ l pub _ n _ => (l.map fun _ => pub) ++ List.replicate n false

/-- Everything that a call may leak about its inputs. -/
def Meaning.seen (μ : Meaning) (ins : List Bytes) : List Bytes :=
  ((ins.zip μ.sig.inPublic).filter (·.2)).map (·.1) ++ μ.shows ins

abbrev View := Perm ⊕ List (Nat → Spec.Keccak.State)

/-- What a call with the leakage `s` may leak about the round function. -/
def Meaning.view [π : Perm] (μ : Meaning) (s : List Bytes) : View := (μ.hashes s).elim (.inl π) fun l => .inr (l.map Hash.states)

/-! ## In the memory model of C -/

def plus (p : Ptr) (n : Nat) : Ptr := { p with off := p.off + n }

/-- Pointer `j` of the list at `p`. -/
def pointerAt (m : Mem) (p : Ptr) (j : Nat) : Ptr :=
  match decode (m.read (plus p (8 * j)) 8) with
  | some (.ptr q) => q
  | _ => ⟨m.size, 0, 0, 0⟩

/-- Memory that a call accesses: location, size, alignment, and whether it is written. -/
structure Area where
  at' : Ptr
  size : Nat
  align : Nat
  written : Bool

def Param.areas (m : Mem) : Param → Val → Option (List Area)
  | .word _, .int n => if n < 2 ^ 64 then some [] else none
  | .const v, .int n => if n = v then some [] else none
  | .buffer n a _ o j _, .ptr p => some [⟨p, n, a, !(o ++ j).isEmpty⟩]
  | .pointers size a _ _ first n s, .ptr p =>
    some (⟨p, size, a, false⟩ :: (List.range n).map fun j => ⟨plus (pointerAt m (plus p first) j) s.1, s.2 - s.1, 1, false⟩)
  | _, _ => none

/-- With `wide`, the pointer with the bounds of its whole block. -/
def widen (wide : Bool) (m : Mem) (p : Ptr) : Ptr :=
  if wide then { p with lo := 0, hi := (m[p.blk]?.map (·.cells.size)).getD 0 } else p

/-- The arguments fit the signature; the areas that are written are writable and overlap no other area. Accesses of assembly are
bounded by whole blocks (`wide`), those of C by the arrays inside them. -/
def Sig.Fits (g : Sig) (m : Mem) (args : List Val) (wide := false) : Prop :=
  args.length = g.params.length ∧ ∃ l, (g.params.zip args).mapM (fun x => x.1.areas m x.2) = some l ∧
    (∀ a ∈ l.flatten, m.ok (widen wide m a.at') a.size a.align = true ∧
      (a.written = true → m.room (widen wide m a.at') a.size a.align = true)) ∧
    l.flatten.Pairwise fun a b => (a.written || b.written) = true → a.at'.apart a.size b.at' b.size = true

def cells (b : Bytes) : List Cell := b.map fun x => .byte ⟨x⟩

def spanCells (m : Mem) (p : Ptr) (s : Span) : List Cell := m.read (plus p s.1) (s.2 - s.1)

def Sig.inCells (g : Sig) (m : Mem) (args : List Val) : List (List Cell) :=
  (g.params.zip args).flatMap fun
    | (.word _, v) => [(encode 8 v).getD []]
    | (.buffer _ _ l _ _ _, .ptr p) => l.map (spanCells m p)
    | (.pointers _ _ l _ first n s, .ptr p) =>
      l.map (spanCells m p) ++ (List.range n).map fun j => spanCells m (pointerAt m (plus p first) j) s
    | _ => []

def Sig.outCells (g : Sig) (m : Mem) (args : List Val) (v : Val) : List (List Cell) :=
  ((g.params.zip args).flatMap fun
    | (.buffer _ _ _ l _ _, .ptr p) => l.map (spanCells m p)
    | _ => []) ++ if g.status then [(encode 8 v).getD []] else []

/-- Byte `o` of block `b` lies in a span of results or of clobbered bytes. -/
def Sig.Writes (g : Sig) (args : List Val) (b o : Nat) : Prop :=
  ∃ n a i l j pub p s, (Param.buffer n a i l j pub, Val.ptr p) ∈ g.params.zip args ∧ s ∈ l ++ j ∧
    b = p.blk ∧ p.off + s.1 ≤ o ∧ o < p.off + s.2

/-- Uninitialised memory holds arbitrary bytes. -/
def Fill (c : List Cell) (b : Bytes) : Prop :=
  c.length = b.length ∧ ∀ i (h : i < b.length), c[i]? = some (.byte ⟨b[i]⟩) ∨ c[i]? = some .unset

def Fills (c : List (List Cell)) (b : List Bytes) : Prop :=
  c.length = b.length ∧ ∀ i (h : i < b.length), Fill (c.getD i []) b[i]

/-- All of a block but its cells and, if it is writable, the record of earlier calls. -/
def form (m : Mem) (b : Nat) := m[b]?.map fun x => (x.cells.size, x.writable, x.align, x.addr, if x.writable then 0 else x.past)

/-- A call with valid arguments, whose inputs satisfy the precondition for all contents of uninitialised memory, returns. It writes
its results, may clobber the spans `junk`, and changes nothing else. -/
def Obeys (X : Outside) (name : String) (μ : Meaning) : Prop :=
  ∀ m args, μ.sig.Fits m args true → (∃ ins, Fills (μ.sig.inCells m args) ins) →
    (∀ ins, Fills (μ.sig.inCells m args) ins → μ.pre ins) →
    ∃ ins outs v m', Fills (μ.sig.inCells m args) ins ∧ X name args m = some (v, m') ∧ μ.post ins outs ∧
      μ.sig.outCells m' args v = outs.map cells ∧
      (if μ.sig.status then ∃ n, n < 2 ^ 64 ∧ v = .int n else v = .unset) ∧
      m'.size = m.size ∧ (∀ b, form m' b = form m b) ∧
      ∀ b o, m'.cell b o = m.cell b o ∨ μ.sig.Writes args b o ∧ ∃ x, m'.cell b o = .byte x

end PQ

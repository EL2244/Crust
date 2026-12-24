import NistP.GoSmall.Seam.Bind
import NistP.GoSmall.Trace.Link.Fine
import NistP.GoSmall.Asm.Spec
import NistP.Edge.Wp
/-!
# Cells and data in memory (part of the statements)

The cells and the data of a call lie somewhere in a memory of bytes; the function runs there, as Go text or as machine code; the cells and the results are read back.
-/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link

/-- A block and a byte in it.  The processor has one block. -/
abbrev At := ℕ × ℕ
abbrev Bytes' := At → Option UInt8
def At.plus (a : At) (n : ℕ) : At := (a.1, a.2 + n)
def Apart (a : At) (n : ℕ) (b : At) (k : ℕ) : Prop := a.1 ≠ b.1 ∨ a.2 + n ≤ b.2 ∨ b.2 + k ≤ a.2

/-- Elements of u bytes, the lowest first; of a number, those that fit. -/
def Lies (μ : Bytes') (a : At) (u : ℕ) (l : List ℕ) : Prop := ∀ i x, l[i]? = some x → ∀ j < u, μ (a.plus (u * i + j)) = some (.ofNat (x >>> (8 * j)))
def peek (μ : Bytes') (a : At) : ℕ → ℕ
  | 0 => 0
  | u + 1 => ((μ a).getD 0).toNat + 256 * peek μ (a.plus 1) u

variable (env : ℕ → Data)
def Given.elements (g : Given) : List ℕ := match g.content with
  | .table h => (env h).asTable.map (·.toNat) | .number x => (nine (value env x).number).map (·.toNat)
  | .items l => l.map fun x => (value env x).number | .bytes x => (value env x).asBytes.map (·.toNat) | _ => []
def Given.bytes (g : Given) : ℕ := g.size.getD (g.unit * (g.elements env).length)
def Given.length (g : Given) : Option ℕ := g.slice.map (·.getD (g.elements env).length)
def Given.pointer (g : Given) : Bool := !g.content matches .word ..
def Given.runs (g : Given) : List (ℕ × ℕ × ℕ) := match g.content with | .cells l => l | _ => []
def Given.data (g : Given) : Bool := g.pointer && !g.content matches .cells _
def Given.word (g : Given) : ℕ := match g.content with | .word bits x => (match x with | .int i => (i % 2 ^ 64).toNat | x => (value env x).number) % 2 ^ bits | _ => 0

/-- The places of the first cells and of the objects; the bounds of pointers, or the capacities of slices. -/
structure Lay where
  count : ℕ
  cell : ℕ → At
  object : ℕ → At
  low : ℕ → ℕ
  high : ℕ → ℕ

variable {env}
/-- Cells have places of their own, and lie in the objects as these say.  Data lie apart from the cells of the call; what is written, apart from all cells and all other data,
but that it may be the object named by `on`. -/
structure Laid (mem : ℕ → W) (env : ℕ → Data) (gs : List Given) (μ : Bytes') (L : Lay) : Prop where
  cells : ∀ i < L.count, Lies μ (L.cell i) 8 [(mem i).toNat]
  spaced : ∀ i < L.count, ∀ j < L.count, i ≠ j → Apart (L.cell i) 8 (L.cell j) 8
  runs : ∀ i g, gs[i]? = some g → ∀ r ∈ g.runs, r.2.1 + r.2.2 ≤ L.count ∧ ∀ t < r.2.2, L.cell (r.2.1 + t) = (L.object i).plus (r.1 + 8 * t)
  data : ∀ i g, gs[i]? = some g → Lies μ (L.object i) g.unit (g.elements env)
  set : ∀ i g, gs[i]? = some g → g.pointer → ∀ o < g.bytes env, (μ ((L.object i).plus o)).isSome
  read : ∀ i g, gs[i]? = some g → g.data → ∀ g' ∈ gs, ∀ r ∈ g'.runs, ∀ t < r.2.2, Apart (L.object i) (g.bytes env) (L.cell (r.2.1 + t)) 8
  /-- Objects of Go do not overlap: the cells of the call lie in no field of a structure that has no cells. -/
  alone : ∀ i g, gs[i]? = some g → g.runs ≠ [] → ∀ g' ∈ gs, ∀ r ∈ g'.runs, ∀ t < r.2.2,
    (∃ q ∈ g.runs, q.2.1 ≤ r.2.1 + t ∧ r.2.1 + t < q.2.1 + q.2.2) ∨ Apart (L.object i) (g.bytes env) (L.cell (r.2.1 + t)) 8
  written : ∀ i g, gs[i]? = some g → g.data → g.back.isSome → (∀ c < L.count, Apart (L.object i) (g.bytes env) (L.cell c) 8) ∧
    ∀ j g', gs[j]? = some g' → g'.pointer → i ≠ j → g.on = some j ∧ L.object i = L.object j ∨ Apart (L.object i) (g.bytes env) (L.object j) (g'.bytes env)

def Given.results (env : ℕ → Data) (μ : Bytes') (a : At) (g : Given) : List (ℕ × Data) :=
  let l := (List.range (g.bytes env / g.unit)).map fun i => peek μ (a.plus (g.unit * i)) g.unit
  match g.back with
  | some (n, .number) => [(n, .num (val 64 (l.map (.ofNat 64))))]
  | some (n, .each) => l.zipIdx.map fun x => (n + x.2, .num x.1)
  | some (n, .table) => [(n, .table (l.map (.ofNat 64)))]
  | none => []

variable {F : Forms} {C : Curve} {h : Pair C F} {lanes : Bool}
/-- The state after the call. -/
def after (s : St (impl h lanes)) (gs : List Given) (μ : Bytes') (L : Lay) (value : List (ℕ × Data)) : St (impl h lanes) where
  mem i := if i < L.count then BitVec.ofNat 64 (peek μ (L.cell i) 8) else s.mem i
  env i := ((gs.zipIdx.flatMap (fun x => x.1.results s.env μ (L.object x.2)) ++ value).lookup i).getD (s.env i)

/-! ## On the processor -/

def seen (m : Isa.Core.Mem) : Bytes' := fun a => if a.1 = 0 ∧ a.2 < 2 ^ 64 then some ⟨m (.ofNat 64 a.2)⟩ else none

/-- The bytes below the stack pointer that a unit may use. -/
def room : ℕ := 64

/-- The entry under ABI0: arguments on the stack, Go's control bits in MXCSR, constants in place.  The model has no code where the call returns to.
`kept` lies apart from the stack, `changed` also from the constants. -/
structure Enter (arm : Bool) (e : Isa.Core.Env) (p : Isa.Core.Program) (name : String) (args : List W) (kept changed : At → ℕ → Prop) (s : Isa.Core.State) : Prop where
  loaded : Isa.Core.Loaded e p
  rip : ∃ entry, p.labels.lookup ("Lgo_" ++ name.toLower) = some entry ∧ s.rip = e.sym (.code entry)
  given : (List.range args.length).map (fun i => Asm.word s.mem (s.reg (if arm then A64.spLoc else 4)) (i + 1)) = args
  mxcsr : !arm → s.reg Isa.Core.Loc.mxcsr ||| 0x3f = 0x1fbf
  stops : e.code (if arm then s.reg (A64.xLoc 30) else Asm.word s.mem (s.reg 4) 0) = none
  stack : let sp := (s.reg (if arm then A64.spLoc else 4)).toNat
    room ≤ sp ∧ sp + 8 * (args.length + 1) ≤ 2 ^ 64 ∧ sp % (if arm then 16 else 8) = 0 ∧
    (∀ a n, kept a n ∨ changed a n → a.1 = 0 ∧ a.2 + n + 64 ≤ 2 ^ 64 ∧ Apart a n (0, sp - room) (room + 8 * (args.length + 1))) ∧
    Asm.Constants e p s.mem [(.ofNat 64 (sp - room), room)] ∧ ∀ a n, changed a n → Asm.Constants e p s.mem [(.ofNat 64 a.2, n)]

/-- An access with n words of arguments: to `stored` or the stack below; a load also of `loaded`, the arguments or the constants. -/
def Touch (arm : Bool) (e : Isa.Core.Env) (p : Isa.Core.Program) (n : ℕ) (stored loaded : At → ℕ → Prop) (s : Isa.Core.State) (x : Isa.Core.Event) : Prop :=
  x.size = 0 ∨ Asm.ReadsConstants e p x ∨
  Asm.Within (.ofNat 64 ((s.reg (if arm then A64.spLoc else 4)).toNat - room)) (if x.isStore then room - (if arm then 8 else 0) else room + 8 * (n + 1)) x ∨
  ∃ a k, (stored a k ∨ x.isStore = false ∧ loaded a k) ∧ Asm.Within (.ofNat 64 a.2) k x

/-- The run makes accesses that it `may`, comes to the return address with the registers that Go relies on, and has changed nothing but `own` and the stack below (on arm64, below the caller's frame pointer). -/
def Returns (arm : Bool) (e : Isa.Core.Env) (u : ℕ → Isa.Core.Loc → W) (own : At → Prop) (may : Isa.Core.Event → Prop) (s s' : Isa.Core.State) : Prop :=
  let sp := (s.reg (if arm then A64.spLoc else 4)).toNat
  (∃ n seen, Isa.Core.run e n u s = some (s', seen) ∧ ∀ x ∈ seen, may x) ∧
  (if arm then s'.rip = s.reg (A64.xLoc 30) ∧ ∀ l ∈ [A64.spLoc, A64.xLoc 18, A64.xLoc 28, A64.xLoc 29, A64.fpcrLoc, A64.ditLoc], s'.reg l = s.reg l
    else s'.rip = Asm.word s.mem (s.reg 4) 0 ∧ s'.reg 4 = s.reg 4 + 8 ∧ s'.reg 5 = s.reg 5 ∧ s'.reg Isa.Core.Loc.mxcsr ||| 0x3f = 0x1fbf ∧
      ∀ r l, r < 16 → 2 ≤ l → l < 8 → s'.reg (Isa.Core.Loc.v r l) = 0) ∧
  ∀ x, s'.mem x = s.mem x ∨ own (0, x.toNat) ∨ sp - room ≤ x.toNat ∧ x.toNat + (if arm then 8 else 0) < sp

/-- The bytes of the cells that the call names, and of what it writes. -/
def Own (env : ℕ → Data) (gs : List Given) (L : Lay) (a : At) : Prop := ∃ i g, gs[i]? = some g ∧
  ((∃ r ∈ g.runs, ∃ o < 8 * r.2.2, a = (L.object i).plus (r.1 + o)) ∨ g.back.isSome ∧ ∃ o < g.bytes env, a = (L.object i).plus o)

/-- Pointer, length and capacity of a slice. -/
def stacked (env : ℕ → Data) (gs : List Given) (L : Lay) : List W := gs.zipIdx.flatMap fun (g, i) =>
  if g.pointer then .ofNat 64 ((L.object i).2 + g.off) :: ((g.length env).map fun n => [.ofNat 64 n, .ofNat 64 (L.high i)]).getD [] else [.ofNat 64 (g.word env)]

/-- An architecture: its code, the trees of its Go text, and the words that a structure of planes has beside its cells. -/
structure Target where
  arm : Bool
  texts : List Isa.Core.Program
  packages : List Package
  fixed : List (ℕ × W) := []

def held (m : Edge.Mem) : Bytes' := fun a => match m.cell a.1 a.2 with | .byte b => some b | _ => none

end NistP.GoSmall.Seam

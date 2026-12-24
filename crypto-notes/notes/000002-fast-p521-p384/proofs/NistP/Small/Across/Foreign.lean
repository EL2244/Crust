import NistP.Small.Aeneas.Join.Extern
import NistP.Small.Overlap
import NistP.Small.Check.A64
import NistP.Edge.Sym.Rel
/-! # The one trusted step from C and from LLVM's IR to the assembly: the call outside the text is a run of the model (statement) -/
namespace NistP.Small.Across
open Isa Isa.Core Isa.X86 Isa.Sym Aeneas

/-- What a machine is given: its program, the words of memory and tables, and n0, n1 and n bytes, eight to a word. -/
structure Handed where
  prog : List ℕ
  (mem tables in0 in1 out : List W)
  (n0 n1 n : ℕ)

/-- The k bytes at v are those of l. -/
def Has (m : Edge.Mem) (v : Edge.Val) (k : ℕ) (l : List W) : Prop :=
  k = 0 ∨ ∃ q, v = .ptr q ∧ m.ok q k 1 ∧ ∀ o < k, m.cell q.blk (q.off + o) = .byte ⟨byteOf l o⟩
def Apart (v : Edge.Val) (k : ℕ) (v' : Edge.Val) (k' : ℕ) : Prop := k = 0 ∨ k' = 0 ∨ ∃ q q', v = .ptr q ∧ v' = .ptr q' ∧ q.apart k q' k'
def Open (m : Edge.Mem) (v : Edge.Val) (k : ℕ) : Prop := k = 0 ∨ ∃ q, v = .ptr q ∧ m.room q k 1
def Inside (v : Edge.Val) (k b o : ℕ) : Prop := ∃ q, v = .ptr q ∧ b = q.blk ∧ q.off ≤ o ∧ o < q.off + k

/-- The objects of the caller hold x; memory and output may be written; the memory lies apart from all else, the output from program and tables. -/
structure Handed.In (x : Handed) (m : Edge.Mem) (p w t a b o : Edge.Val) : Prop where
  sizes : x.mem.length = memoryWords ∧ x.prog.length ≤ most ∧ x.tables.length ≤ most ∧ x.n0 ≤ most ∧ x.n1 ≤ most ∧ x.n ≤ most
  words : Has m p (8 * x.prog.length) (x.prog.map (.ofNat 64)) ∧ Has m w (8 * memoryWords) x.mem ∧ Has m t (8 * x.tables.length) x.tables
  bytes : Has m a x.n0 x.in0 ∧ Has m b x.n1 x.in1 ∧ Has m o x.n x.out
  open' : Open m w (8 * memoryWords) ∧ Open m o x.n
  memory : ∀ e ∈ [(p, 8 * x.prog.length), (t, 8 * x.tables.length), (a, x.n0), (b, x.n1), (o, x.n)], Apart w (8 * memoryWords) e.1 e.2
  output : Apart o x.n p (8 * x.prog.length) ∧ Apart o x.n t (8 * x.tables.length)

/-- Where a call finds itself: the convention, the addresses (those of Check/Call), the return address and the registers that are to be kept. -/
structure Place where
  A : Abi
  β : ℕ → W
  back : W
  saved : List W

variable (env : Env) (p : Program) (entry stack : ℕ)

def Handed.call (x : Handed) : Call := { prog := x.prog, consts := [], tables := x.tables.length, in0 := x.n0, in1 := x.n1, out := x.n, entry, stack }
/-- Registers that the caller finds as they were, beside those that the convention saves: on AArch64 DIT, x18 and FPCR. -/
def still (A : Abi) : List Loc := A.fixed.map (·.1) ++ if A.link.isSome then [Isa.A64.xLoc 18, Isa.A64.fpcrLoc] else []

def Lies (μ : Mem) (β : ℕ → W) (b k : ℕ) (l : List W) : Prop := ∀ o < k, μ (addr β b o) = byteOf l o

/-- The state s at the entry of the code holds x.  What is written lies apart from all else, but that the output may lie on the inputs.  The model stops at the return address. -/
structure Entered (z : Place) (control : W) (x : Handed) (s : State) : Prop where
  layout : let g := x.call entry stack
    ∀ l ∈ [[p.data.length + 6], [p.data.length + 4, p.data.length + 5]], Layout env p ⟨entry, apartFrom l (g.regions z.A p.data.length), g.aligns z.A p.data.length, [], [], .any, []⟩ z.β
  rip : s.rip = env.sym (.code entry)
  stop : env.code z.back = none
  data : DataIn p z.β s.mem
  sp : s.reg z.A.sp = z.β p.data.length + .ofNat 64 stack
  args : ∀ e ∈ z.A.args.zipIdx, s.reg e.1 = z.β (p.data.length + 1 + e.2)
  fixed : ∀ e ∈ z.A.fixed, s.reg e.1 = e.2
  kept : returnAddress z.A s = z.back ∧ z.A.saved.map s.reg = z.saved ∧ ∀ l ∈ z.A.control, s.reg l = control
  words : Lies s.mem z.β (p.data.length + 1) (8 * x.prog.length) (x.prog.map (.ofNat 64)) ∧ Lies s.mem z.β (p.data.length + 2) (8 * memoryWords) x.mem ∧
    Lies s.mem z.β (p.data.length + 3) (8 * x.tables.length) x.tables
  bytes : Lies s.mem z.β (p.data.length + 4) x.n0 x.in0 ∧ Lies s.mem z.β (p.data.length + 5) x.n1 x.in1 ∧ Lies s.mem z.β (p.data.length + 6) x.n x.out

/-- Each call of symbol on objects that hold x starts the code at entry on x, with any return address and any saved registers.  If the code returns, having touched its stack, its data and
these objects only, the caller finds the status, the memory and the output that lie there, and all else as it was.  more are the arguments after the sixth.
Three assumptions lie in it: calls that are handed the same x have the same convention and addresses (place); all calls have the same control word; the memory lies on a cache line, which
the texts test apart (the seventh argument in C, the address in the IR), so that Y is free to be a fiction on calls that they do not make. -/
def Foreign (As : List Abi) (symbol : String) (more : List Edge.Val) (control : W) (place : Handed → Abi × (ℕ → W)) (Y : Edge.Outside) : Prop :=
  ∀ (x : Handed) m pr w t a b o, x.In m pr w t a b o → let A := (place x).1; let β := (place x).2
    A ∈ As ∧ ∃ back saved s u, Entered env p entry stack ⟨A, β, back, saved⟩ control x s ∧
    ∀ n s' e, Isa.Core.run env n u s = some (s', e) → Returned p A stack β s s' x.n → (∀ l ∈ still A, s'.reg l = s.reg l) →
      (∀ v ∈ e, Event.Safe β (dataRegions 0 p.data ++ (x.call entry stack).regions A p.data.length) v) →
      ∃ m' mem out, Y symbol ([pr, w, t, a, b, o] ++ more) m = some (.int ((s'.reg A.status).toNat % 2 ^ 32), m') ∧ m'.size = m.size ∧
        Edge.Sym.Frame m m' (fun k i => Inside w (8 * memoryWords) k i ∨ Inside o x.n k i) ∧ Has m' w (8 * memoryWords) mem ∧ Has m' o x.n out ∧
        Lies s'.mem β (p.data.length + 2) (8 * memoryWords) mem ∧ Lies s'.mem β (p.data.length + 6) x.n out

end NistP.Small.Across

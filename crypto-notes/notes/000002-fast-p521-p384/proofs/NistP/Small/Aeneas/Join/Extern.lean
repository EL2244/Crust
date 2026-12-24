import NistP.Small.Aeneas.Contract
import NistP.Small.Check.Call
/-! # The one trusted step to the assembly: the call outside the crate is a run of the model (statement) -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std fastp Isa Isa.Core Isa.X86

def WordsAt (μ : Mem) (β : ℕ → W) (b : ℕ) (l : List U64) : Prop := ∀ o < 8 * l.length, μ (addr β b o) = byteOf (wl l) o
def BytesAt (μ : Mem) (β : ℕ → W) (b : ℕ) (l : List U8) : Prop := ∀ o (h : o < l.length), μ (addr β b o) = l[o].bv

/-- Of longer slices only so many elements count. -/
def most : ℕ := 2 ^ 20

variable (env : Env) (p : Program) (A : Abi) (entry stack : ℕ)

/-- The state s at the entry of a call: the bases are those of Check/Call, and what is written lies apart from all else. -/
structure Called (β : ℕ → W) (s : State) (prog m t : List U64) (a b out : List U8) : Prop where
  layout : let g : Call := { prog := nl prog, consts := [], tables := t.length, in0 := a.length, in1 := b.length, out := out.length, entry, stack }
    Layout env p ⟨entry, g.regions A p.data.length, g.aligns A p.data.length, [], [], .any, []⟩ β
  rip : s.rip = env.sym (.code entry)
  data : DataIn p β s.mem
  sp : s.reg A.sp = β p.data.length + .ofNat 64 stack
  args : ∀ e ∈ A.args.zipIdx, s.reg e.1 = β (p.data.length + 1 + e.2)
  fixed : ∀ e ∈ A.fixed, s.reg e.1 = e.2
  words : WordsAt s.mem β (p.data.length + 1) prog ∧ WordsAt s.mem β (p.data.length + 2) m ∧ WordsAt s.mem β (p.data.length + 3) t
  bytes : BytesAt s.mem β (p.data.length + 4) a ∧ BytesAt s.mem β (p.data.length + 5) b ∧ BytesAt s.mem β (p.data.length + 6) out

def returnAddress (s : State) : W := match A.link with | some l => s.reg l | none => s.mem.word (s.reg A.sp) 8 0

/-- The code has returned as the convention demands, and has written to the stack, the memory and the output alone. -/
structure Returned (β : ℕ → W) (s s' : State) (out : ℕ) : Prop where
  rip : s'.rip = returnAddress A s
  sp : s'.reg A.sp = s.reg A.sp + .ofNat 64 (Call.above A)
  saved : ∀ l ∈ A.saved, s'.reg l = s.reg l
  control : ∀ l ∈ A.control, (s'.reg l).toNat % 2 ^ 16 = (s.reg l).toNat % 2 ^ 16
  rest : ∀ a, s'.mem a = s.mem a ∨ ∃ x ∈ [(0, stack), (2, 8 * memoryWords), (6, out)], ∃ o < x.2, a = addr β (p.data.length + x.1) o

/-- This call of run starts the code at entry on its arguments, somewhere in memory; when the code has returned, run gives what lies there. -/
def Calls (run : Mach) (prog : Slice U64) (m : machine.Memory) (t : Slice U64) (a b out : Slice U8) : Prop := out.length ≤ most →
  ∃ β s u, Called env p A entry stack β s (prog.val.take most) m.val (t.val.take most) (a.val.take most) (b.val.take most) out.val ∧
    ∀ n s' e, Isa.Core.run env n u s = some (s', e) → Returned p A stack β s s' out.length →
      ∃ y, run prog m t (a, b) out = .ok y ∧ y.1 = ((s'.reg A.status).toNat % 2 ^ 32 == 0) ∧
        WordsAt s'.mem β (p.data.length + 2) y.2.1.val ∧ BytesAt s'.mem β (p.data.length + 6) y.2.2.val ∧ y.2.2.length = out.length

/-- Each call does so, by one of the conventions As. -/
def Extern (As : List Abi) (entry stack : ℕ) (run : Mach) : Prop := ∀ prog m t a b out, ∃ A ∈ As, Calls env p A entry stack run prog m t a b out

end NistP.Small.Aeneas

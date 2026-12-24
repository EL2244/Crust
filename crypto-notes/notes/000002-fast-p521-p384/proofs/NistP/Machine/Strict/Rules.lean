import Isa.Layer
/-!
# Calls among signals, other threads, guard pages and shadow stacks

`Strict env p g spec` is `SysV` together with the rules that the model of `X86/Run.lean` does not see.  The call is run on
a second machine, `watched`, on which others write to memory between the steps and which stops where a rule is broken.
-/
namespace Isa
open Isa.Core X86

def redZone : Nat := 128
def pageSize : Nat := 4096

/-- What others write: byte `b` at address `x` before step `t`, if `a t x = some b`. -/
abbrev Writes := Nat → W → Option Byte

instance {x a : W} {n : Nat} : Decidable (Within x a n) := inferInstanceAs (Decidable (_ ∧ _))

def InData (env : Env) (p : Program) (x : W) : Prop := ∃ j d, p.data[j]? = some d ∧ Within x (env.sym (.data j)) d.size

/-- The number of input buffers (`out = false`) or output buffers (`out = true`) that hold the byte at `x`. -/
def Sig.holders (g : Sig) (reg : Loc → W) (out : Bool) (x : W) : Nat :=
  g.args.zipIdx.countP fun a => a.1.out == out && Within x (reg (argReg a.2)) a.1.size

/-- The bytes that others may write while the stack pointer is `sp`: all but the constant data, the stack from the red
zone up to the return address, and bytes that two inputs share.  Where outputs may not lie on inputs, the buffers are left alone. -/
def Sig.Open (env : Env) (p : Program) (g : Sig) (reg : Loc → W) (sp x : W) : Prop :=
  ¬ InData env p x ∧ (Within x (g.floor reg) (g.stack + 8) → x.toNat + redZone < sp.toNat) ∧
  g.holders reg false x ≤ 1 ∧ (g.alias = false → ∀ out, g.holders reg out x = 0)

def _root_.Isa.Core.Event.touches (e : Event) (x : W) : Bool := (x - e.addr).toNat < e.size

/-- The instruction names more than 128 bits of one of the vector registers 0 to 15. -/
def _root_.Isa.Core.Instr.wide (i : Instr) : Bool := i.ops.any fun | .v n bits => n < 16 && 128 < bits | _ => false

/-- `xor r, r`, which sets PF and is taken to clear AF. -/
def _root_.Isa.Core.Instr.zeroes (i : Instr) : Bool :=
  match i.mn, i.ops with
  | .s .xor, [.r a w, .r b v] => a == b && w == v
  | _, _ => false

/-- The instructions that can change PF or AF are among those that change ZF in the model. -/
def _root_.Isa.Core.Micro.flags (μ : Micro) : Bool := μ.sets.any (·.1 == Loc.zf) || μ.undef.contains Loc.zf

structure Watch where
  calls : List W       -- the shadow stack
  low : Nat            -- the lowest address of the stack that has been touched
  wide : Bool          -- an upper half has been named since the last vzeroupper
  flags : Bool         -- PF and AF may hold data
  theirs : W → Prop    -- the bytes that others have written last

def Watch.start (s : State) : Watch := ⟨[s.mem.word (s.reg rsp) 8 0], (s.reg rsp).toNat, false, false, fun _ => False⟩

/-- A return has to go to the instruction after its call. -/
def shadow (i : Instr) (nx to : W) (calls : List W) : Option (List W) :=
  if i.mn = .s .call then some (nx :: calls)
  else if i.mn = .s .ret then (if calls.head? = some to then some calls.tail else none)
  else some calls

open Classical in
/-- Others write `a` where they may; then one step.  The stack pointer has to lie in the function's stack, and neither it nor
an access to the stack, masked or not, may lie more than a page below what has been touched.  An access under a write mask
doesn't count as touched (the processor need not touch memory for it).  `reg`: the registers at the call. -/
noncomputable def Watch.step (env : Env) (p : Program) (g : Sig) (reg : Loc → W) (u : Loc → W) (a : W → Option Byte)
    (s : State) (w : Watch) : Option (State × Event × Watch) :=
  let hit x := g.Open env p reg (s.reg rsp) x ∧ a x ≠ none
  match env.code s.rip, Isa.Core.step env u { s with mem := fun x => if hit x then (a x).getD 0 else s.mem x } with
  | some (i, nx), some (s', e) =>
    let onStack := 0 < e.size ∧ Within e.addr (g.floor reg) g.stack
    let low := if onStack ∧ i.mask = 0 then min w.low e.addr.toNat else w.low
    match shadow i nx s'.rip w.calls with
    | some calls =>
      if Within (s.reg rsp) (g.floor reg) (g.stack + 1) ∧ w.low ≤ (s.reg rsp).toNat + pageSize ∧
          (onStack → w.low ≤ e.addr.toNat + pageSize) then
        some (s', e,
          { calls, low
            wide := i.mn ≠ .v .vzeroupper ∧ i.mn ≠ .v .vzeroall ∧ (w.wide ∨ i.wide)
            flags := !i.zeroes ∧ (w.flags ∨ (sem i).any (·.flags))
            theirs := fun x => (hit x ∨ w.theirs x) ∧ ¬ (e.isStore ∧ e.touches x) })
      else none
    | none => none
  | _, _ => none

noncomputable def watched (env : Env) (p : Program) (g : Sig) (reg : Loc → W) :
    Nat → (Nat → Loc → W) → Writes → State → Watch → Option (State × List Event × Watch)
  | 0, _, _, s, w => some (s, [], w)
  | n + 1, u, a, s, w =>
    match w.step env p g reg (u 0) (a 0) s with
    | none => none
    | some (s', e, w') =>
      match watched env p g reg n (fun t => u (t + 1)) (fun t => a (t + 1)) s' w' with
      | none => none
      | some (s'', es, w'') => some (s'', e :: es, w'')

/-- Outside stack and data, a byte is loaded by at most as many steps as there are inputs that hold it, and stored to by at
most as many as there are outputs (a step that loads and stores counts as a store). -/
def Sig.Once (env : Env) (p : Program) (g : Sig) (reg : Loc → W) (tr : List Event) : Prop :=
  ∀ x out, ¬ InData env p x → ¬ Within x (g.floor reg) (g.stack + 8) →
    tr.countP (fun e => e.isStore == out && e.touches x) ≤ g.holders reg out x

/-- What `SysV` says of the call from `s`. -/
def Sig.Ends (env : Env) (p : Program) (g : Sig) (spec : List (List Byte) → W → List (List Byte) → Prop)
    (trace : List W → List Event) (regs : (Loc → W) → List Byte → Loc → W) (stack : (Loc → W) → List Byte → List Byte)
    (s : State) (u : Nat → Loc → W) (n : Nat) (s' : State) : Prop :=
  run env n u s = some (s', trace (g.addrs s.reg)) ∧
    g.Post s s' ∧
    spec (g.bufs false s.reg s.mem) (s'.reg rax) (g.bufs true s.reg s'.mem) ∧
    (∀ e ∈ trace (g.addrs s.reg), g.Safe env p s.reg e) ∧
    (g.clears = true →
      (∀ l, l ≠ rax → s'.reg l = regs s.reg (s.mem.bytes (g.floor s.reg) (g.stack + 8)) l) ∧
      s'.mem.bytes (g.floor s.reg) g.stack = stack s.reg (s.mem.bytes (g.floor s.reg) (g.stack + 8)))

example {env p g spec} : SysV env p g spec ↔
    ∃ trace regs stack, ∀ s u, g.Pre env p s → ∃ n s', g.Ends env p spec trace regs stack s u n s' := Iff.rfl

/--
`SysV`, and, if the eight bytes at `rsp` that hold the return address do not lie in constant data, whatever others write (`a`)
before each step to free stack below the red zone and, outside constant data and the stack, to the bytes that `Open` names:

* there is a memory `m` that differs from the one at the call only in bytes of inputs, each holding a value that others wrote there,
  such that the plain call on `m` is as `SysV` says (`s'`);
* the watched call breaks no rule of `Watch.step` (each return goes to the instruction after its call; the stack pointer stays in the
  frame, at most a page below the lowest stack byte touched; no access to the stack lies more than a page below the lowest byte
  touched before it; the return address counts as touched, an access under a write mask does not), has the same trace, and ends
  (`h`) at the same address with the same registers and with the same bytes wherever others have not written last;
* no call is left open; if `clears`, the call does not itself leave an upper half of ymm or zmm 0-15 dirty (it names none of them
  after its last `vzeroupper` or `vzeroall`), and the last instruction that can change ZF (in the model, also PF and AF), if any,
  is `xor r, r`, which sets PF = 1 and, as the processors observed, AF = 0 (the manuals leave AF undefined);
* if `alias`, outside stack and data each byte is loaded and stored as `Once` says.

Not covered: a byte that two inputs share is never written by others, so a call such as f(out, a, a) is covered only as if nobody
wrote the shared buffer; with `alias = false` no buffer is written by others; the frame that the kernel writes for a signal (it
holds the registers and may lie more than a page below the lowest byte touched); a call whose target is the next instruction, which
a shadow stack of the processor does not record, and indirect branch tracking.
-/
def Strict (env : Env) (p : Program) (g : Sig) (spec : List (List Byte) → W → List (List Byte) → Prop) : Prop :=
  ∃ trace regs stack,
    (∀ s u, g.Pre env p s → ∃ n s', g.Ends env p spec trace regs stack s u n s') ∧
    ∀ s u (a : Writes), g.Pre env p s → (∀ x, Within x (s.reg rsp) 8 → ¬ InData env p x) →
      ∃ m n s' h w,
        (∀ x, m x = s.mem x ∨
          g.Open env p s.reg (s.reg rsp) x ∧ g.holders s.reg false x = 1 ∧ ∃ t, t < n ∧ a t x = some (m x)) ∧
        g.Ends env p spec trace regs stack { s with mem := m } u n s' ∧
        watched env p g s.reg n u a s (.start s) = some (h, trace (g.addrs s.reg), w) ∧
        h.rip = s'.rip ∧ h.reg = s'.reg ∧ (∀ x, ¬ w.theirs x → h.mem x = s'.mem x) ∧
        w.calls = [] ∧ (g.clears = true → w.wide = false ∧ w.flags = false) ∧
        (g.alias = true → g.Once env p s.reg (trace (g.addrs s.reg)))

/-- The function at the symbol `name` meets `Strict` under the convention of `Public` (buffers may overlap, all is cleared),
and is one of the functions for secrets. -/
def PublicStrict (env : Env) (p : Program) (name : String) (args : List Arg) (stack : Nat)
    (spec : List (List Byte) → W → List (List Byte) → Prop) : Prop :=
  ∃ entry, p.labels.lookup name = some entry ∧
    Strict env p { entry, args, stack, «alias» := true, clears := true } spec ∧ p.forSecrets entry = true

end Isa

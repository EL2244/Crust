import NistP.Machine.Strict.Rules
/-!
# The order of instructions: fences around MXCSR, and loaded words in addresses

Two rules on the sequence of instructions that a call executes (trusted: these are statements).  `isF` says which instruction
is a fence; the statements about the code take `lfence`.
-/
namespace Isa
open Isa.Core X86

/-- The instructions that a run executed, read at the addresses of its events. -/
def instrsOf (env : Env) (tr : List Event) : List Instr := tr.filterMap fun e => (env.code e.rip).map (·.1)

def _root_.Isa.Core.Src.gprs : Src → List Loc
  | .loc l => [l]
  | _ => []

def _root_.Isa.Core.Src.isLoaded : Src → Bool
  | .m _ => true
  | _ => false

/-- The registers (general, vector, mask, flags) that an expression reads, and whether it reads the loaded words. -/
def _root_.Isa.Core.E.gprs : E → List Loc
  | .src s => s.gprs
  | .sym _ => []
  | .next => []
  | .op _ a b c => a.gprs ++ b.gprs ++ c.gprs
  | .sel i alts => i.gprs ++ alts.flatMap Isa.Core.Src.gprs

def _root_.Isa.Core.E.readsLoaded : E → Bool
  | .src s => s.isLoaded
  | .sym _ => false
  | .next => false
  | .op _ a b c => a.readsLoaded || b.readsLoaded || c.readsLoaded
  | .sel i alts => i.readsLoaded || alts.any Isa.Core.Src.isLoaded

def _root_.Isa.Core.E.mentions (l : Loc) : E → Bool
  | .src (.loc l') => l == l'
  | .src _ => false
  | .sym _ => false
  | .next => false
  | .op _ a b c => a.mentions l || b.mentions l || c.mentions l
  | .sel i alts => i.mentions l || alts.any (· == .loc l)

/-- An instruction whose results do not depend on the values of its operands: xor or sub of a 32- or 64-bit general register
with itself, or of a vector register with itself (a zero idiom). -/
def _root_.Isa.Core.Instr.zeroIdiom (i : Instr) : Bool :=
  match i.mn, i.ops with
  | .s .xor, [.r a w, .r b v] | .s .sub, [.r a w, .r b v] => a == b && w == v && (w == 32 || w == 64)
  | .v .pxor, [.v a _, .v b _] => a == b
  | .v .vpxor, [_, .v a _, .v b _] | .v .vpxord, [_, .v a _, .v b _] | .v .vpxorq, [_, .v a _, .v b _]
  | .v .vxorps, [_, .v a _, .v b _] | .v .vxorpd, [_, .v a _, .v b _] | .v .vpsubq, [_, .v a _, .v b _]
  | .v .vpsubd, [_, .v a _, .v b _] => a == b && i.mask == 0
  | _, _ => false

/-- One step of the rule on loaded words.  A load into a general register, the flags or a mask register marks what it writes.  A
load into a vector register or MXCSR starts no mark, also if the word moves on to a general or mask register and an address
(vmovq was measured).  An instruction passes on the marks of the registers, lanes and flags that the model's expression of a
result reads; a zero idiom, a result that the model gives as a constant and a result that it leaves undefined carry none; a
fence clears all.  `none` if the base, the index or the write mask of a load or store is marked (rsp for push, pop, call and
ret, rbp for leave, rdi for rep stosq).  Not looked at: memory (a marked word that is stored and fetched again by a vector load
has no mark), branches and jumps (conditions, the count of rep stosq, return addresses), and prefetches.  All marks are clear at
the entry and none is asked about at the return: rsp, the pointer arguments and what the call leaves in registers are the
caller's to fence. -/
def loadStep (isF : Instr → Bool) (mk : Loc → Bool) (i : Instr) : Option (Loc → Bool) :=
  if isF i then some fun _ => false else
  match sem i with
  | none => some mk
  | some μ =>
    if (μ.acc.any fun x => 0 < x.size && (x.addr.gprs.any mk || i.mask != 0 && mk (24 + i.mask))) then none else
    let ld := μ.acc.any (·.load)
    let sets := μ.sets.foldl (fun m (l, e) => fun l' => if l' = l then !i.zeroIdiom && ((ld && e.readsLoaded && (l < 20 || (24 ≤ l && l < 32))) || e.gprs.any mk) else m l') mk
    some (μ.undef.foldl (fun m l => fun l' => if l' = l then false else m l') sets)

/-- No word loaded into a general register, the flags or a mask register reaches the address of a load or store through registers
and flags before a fence (`loadStep`). -/
def LoadsFenced (isF : Instr → Bool) (is : List Instr) : Prop := (is.foldlM (loadStep isF) fun _ => false).isSome

/-- One step of the rule on MXCSR: (a fence came after the last write of MXCSR, an instruction that depends on MXCSR ran since
the last fence); `none` if such an instruction runs before the fence, or a write of MXCSR follows it with no fence between. 
These are the integer vector multiplications, whose leak names MXCSR, and the floating-point instructions, which require a value
of it.  A write of MXCSR is an instruction whose micro-operations set or leave undefined `Loc.mxcsr`.  No fence is asked before
the first write or after the last. -/
def fenceStep (isF : Instr → Bool) (st : Bool × Bool) (i : Instr) : Option (Bool × Bool) :=
  let writes := (sem i).any fun μ => μ.sets.any (·.1 == Loc.mxcsr) || μ.undef.contains Loc.mxcsr
  let depends := (sem i).any fun μ => (μ.leaks ++ μ.require).any (Isa.Core.E.mentions Loc.mxcsr)
  if isF i then some (true, false)
  else if writes then (if st.2 || (depends && !st.1) then none else some (false, depends))
  else if depends then (if st.1 then some (true, true) else none)
  else some st

/-- The instructions that depend on MXCSR run after a fence that follows the last ldmxcsr, and a fence stands between
the last of them and a later ldmxcsr. -/
def FencesOrdered (isF : Instr → Bool) (is : List Instr) : Prop := (is.foldlM (fenceStep isF) (true, false)).isSome

/-- `SysV`, and the instructions of each call keep the order of fences around MXCSR and, if `loads`, the rule on loaded words
(`loadStep`, with its limits).  The rule on MXCSR starts as if a fence followed the caller's last write of MXCSR; with `mx =
none` (as for public functions) `SysV` lets no such instruction run on operands other than zero before the call has written
MXCSR. -/
def Ordered (isF : Instr → Bool) (env : Env) (p : Program) (g : Sig) (spec : List (List Byte) → W → List (List Byte) → Prop)
    (loads : Bool) : Prop :=
  ∃ trace regs stack,
    (∀ s u, g.Pre env p s → ∃ n s', g.Ends env p spec trace regs stack s u n s') ∧
    ∀ s, g.Pre env p s → (∀ x, Within x (s.reg rsp) 8 → ¬ InData env p x) →
      FencesOrdered isF (instrsOf env (trace (g.addrs s.reg))) ∧
      (loads = true → LoadsFenced isF (instrsOf env (trace (g.addrs s.reg))))

/-- lfence. -/
def _root_.Isa.Core.Instr.isLfence (i : Instr) : Bool := i.mn == .s .lfence

/-- The function at the symbol `name`, under the convention of `Public`, has an lfence after the write that sets MXCSR and
before the write that restores it and, if `loads`, lets no word loaded into a general register, the flags or a mask register
reach the address of a load or store through registers before an lfence; loads into vector registers are exempt, and `loadStep`
names the other limits.  It is one of the functions for secrets. -/
def PublicOrdered (env : Env) (p : Program) (name : String) (args : List Arg) (stack : Nat)
    (spec : List (List Byte) → W → List (List Byte) → Prop) (loads : Bool) : Prop :=
  ∃ entry, p.labels.lookup name = some entry ∧
    Ordered Isa.Core.Instr.isLfence env p { entry, args, stack, «alias» := true, clears := true } spec loads ∧ p.forSecrets entry = true

end Isa

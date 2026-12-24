import Machine.Step
import Lang.Sem
import Processor.Events
/-! A call of an entry of a binary under the C convention: start, steps, calls out to the calling program, end. -/
namespace Threshold.Processor
export Isa.Core (State)
export Machine (Target Rights inside load bytes val)
open Isa Isa.Core
open Lang (Store Head)

/-- What the calling program chooses from public data: the addresses of the binary, of the table of callbacks, of the workspace and of the six arrays, the words of
this table that are read (ctx, commit, reveal, reply), the return address, and the registers. -/
structure Place where
  (code io work : Nat)
  (arr caller : List Nat)
  back : Nat
  regs : Loc → W
/-- A call: place in the binary and bytes of workspace of the entry, its head, the lengths of the arrays; what calls out
leave in registers and memory, and instructions in flags that the model leaves open; whether the hash functions are oracles. -/
structure Call where
  (T : Target) (I : Image) (P : Place)
  (entry work : Nat) (head : Head) (lens : List Nat)
  junk : State → State
  ideal : Bool

variable (c : Call)
def Call.top : Nat := (c.P.regs c.T.sp).toNat
def Call.over : Nat := if c.T.link = none then 8 else 0
/-- The arguments: io, work, and each array with its length unless this is fixed. -/
def Call.args : List Nat :=
  c.P.io :: c.P.work :: ((c.head.params.zip (c.P.arr.zip c.lens)).flatMap fun (p, a, n) => if p.size.isSome then [a] else [a, n])
def Call.rights : Rights :=
  let a := c.P.arr.zip c.lens
  ⟨(c.P.code, c.I.bytes.length) :: (c.P.io, 32) :: (c.top + c.over, 8 * (c.args.length - c.T.args.length)) :: a.drop 2,
    (c.P.work, c.work) :: a.take 2, (c.top - c.I.stack, c.I.stack + c.over)⟩
/-- The state s is at the entry. Its memory holds the binary, the table of callbacks, the arguments and the inputs, and ranges that are written meet
no other. Flags and registers hold anything, but for arguments, the return address and the registers that a call gives back. -/
structure Call.Ready (s : State) (ins : List Bytes) : Prop where
  start : s.rip.toNat = c.P.code + c.entry
  lens : c.lens = ins.map (·.length) ∧ c.P.arr.length = 6 ∧ c.P.caller.length = 4
  image : bytes s.mem c.P.code c.I.bytes.length = c.I.bytes ∧ c.P.code % 16 = 0
  io : (List.range 4).map (fun k => load s.mem (c.P.io + 8 * k) 8) = c.P.caller
  arrays : (c.P.arr.zip c.lens).map (fun r => bytes s.mem r.1 r.2) = ins
  regs : c.T.args.map (val s) = c.args.take c.T.args.length ∧ ∀ r ∈ c.T.held ++ c.T.link.toList ++ c.T.args, s.reg r = c.P.regs r
  stack : c.I.stack ≤ c.top ∧ (c.top + c.over) % 16 = 0 ∧
    (List.range (c.args.length - c.T.args.length)).map (fun k => load s.mem (c.top + c.over + 8 * k) 8) = c.args.drop c.T.args.length
  back : c.T.link.elim (load s.mem c.top 8) (val s) = c.P.back
  ranges : (c.rights.stack :: c.rights.write).Pairwise apart ∧ (∀ r ∈ c.rights.stack :: c.rights.write, ∀ q ∈ c.rights.read, apart r q) ∧
    ∀ r ∈ c.rights.stack :: c.rights.read ++ c.rights.write, r.1 + r.2 + 2 ^ 33 ≤ 2 ^ 64
  outside : (c.P.back :: c.P.caller.drop 1).Nodup ∧ ∀ a ∈ c.P.back :: c.P.caller.drop 1, apart (a, 1) (c.P.code, c.I.bytes.length)

/-- The bytes of a range that may be read. -/
def Call.read (s : State) (a n : Nat) : Option Bytes :=
  if inside (c.rights.read ++ c.rights.write) a n then some (bytes s.mem a n) else none
/-- The bytes that lie in no range of the call. -/
def Call.foreign (a : Nat) : Bool := !inside (c.rights.stack :: c.rights.read ++ c.rights.write) a 1
/-- The return from a function outside the code: flags and registers but those in keep, the stack below sp and the memory in free hold
anything. -/
def Call.leave (s : State) (keep : List Loc) (free : Nat → Bool) : Option State :=
  let (j, sp) := (c.junk s, val s c.T.sp)
  let reg l := if l ∈ keep then s.reg l else j.reg l
  let mem (a : W) := if c.rights.stack.1 ≤ a.toNat ∧ a.toNat < sp ∨ free a.toNat then j.mem a else s.mem a
  match c.T.link with
  | some l => some ⟨reg, mem, s.reg l⟩
  | none => if inside [c.rights.stack] sp 8 then
      some ⟨fun l => if l = c.T.sp then s.reg l + 8 else reg l, mem, .ofNat 64 (load mem sp 8)⟩ else none
/-- Function k of the calling program (1 commit, 2 reveal, 3 reply), which may write outside the call. Flags and registers show. A fourth argument, which reveal ignores,
gives the size of the words that are revealed. A commit returns the int 1. -/
def Call.out (k : Nat) (s : State) : Option (List (Ev Store) × State) := do
  let x (j : Nat) := val s (c.T.args.getD j 0)
  guard (x 0 = c.P.caller.getD 0 0 ∧ (val s c.T.sp + c.over) % 16 = 0 ∧ (k = 2 → x 2 % x 3 = 0))
  let a ← c.read s (x 1) (x 2)
  let t ← c.leave s c.T.held c.foreign
  let shown := Ev.leak (s.rip.toNat :: c.T.seen.map (val s))
  if k = 2 then pure ([shown, .reveal ((List.range (x 2 / x 3)).map fun i => load s.mem (x 1 + x 3 * i) (x 3))], t) else
  let b ← c.read s (x 3) (x 4)
  if k = 3 then pure ([shown, .reply a b], t) else
  pure ([shown, .commit (a, b)], { t with reg := fun l => if l = c.T.res then t.reg l >>> 32 <<< 32 + 1 else t.reg l })
/-- One instruction. -/
def Call.step (s : State) : Option (List (Ev Store) × State) := do
  let (l, t) ← c.T.step c.rights (c.P.code, c.I.bytes.length) (c.junk s).reg s
  pure ([.leak l], t)
/-- The return to the caller: sp and the registers that are not free are as before. Flags, registers, the stack below sp and all
memory that may be written show. -/
def Call.last (s : State) : List (Ev Store) :=
  if val s c.T.sp = c.top + c.over ∧ ∀ r ∈ c.T.held.tail, s.reg r = c.P.regs r then
    [.leak (c.T.seen.map (val s) ++ ((c.top - c.I.stack, c.I.stack) :: c.rights.write).flatMap fun r => bytes s.mem r.1 r.2)] else [.fault]

/-- The hash function d on k parts under the oracle function O. The words from fp + 8 on are address and length of each part and of the
output. The workspace from fp on holds anything afterwards. -/
def Call.hash (O : XQ → Chunk) (d : Dom) (k : Nat) (s : State) : Option (List (Ev Store) × State) := do
  let fp := val s c.T.fp
  let x (j : Nat) := load s.mem (fp + 8 + 8 * j) 8
  let parts ← (List.range k).mapM fun j => c.read s (x (2 * j)) (x (2 * j + 1))
  guard (inside [(c.P.work, c.work)] fp (24 + 16 * k) ∧ inside c.rights.write (x (2 * k)) (x (2 * k + 1)))
  let t ← c.leave s (c.T.sp :: c.T.fp :: c.T.kept) fun a => fp ≤ a ∧ a < c.P.work + c.work
  pure ([.leak (s.rip.toNat :: t.rip.toNat :: fp :: val s c.T.sp :: load s.mem fp 8 :: (List.range (2 * k + 2)).map x), .hash d (parts.map (·.length)) (x (2 * k + 1))],
    { t with mem := Machine.splice t.mem (x (2 * k)) (xof (m := Id) O d parts.flatten (x (2 * k + 1))) })
/-- One move from s: a call out to the calling program, a call of a hash function or an instruction. -/
def Call.move (O : XQ → Chunk) (s : State) : Option (List (Ev Store) × State) :=
  match (c.P.caller.drop 1).idxOf? s.rip.toNat, c.I.hooks.lookup (s.rip.toNat - c.P.code) with
  | some k, _ => c.out (k + 1) s
  | none, some (d, k) => if c.ideal ∧ c.P.code ≤ s.rip.toNat then c.hash O d k s else c.step s
  | none, none => c.step s
/-- The run from s with these moves ends, by the return or where no move is defined, and has these events. A machine that never stops has no run. -/
inductive Call.Ends (move : State → Option (List (Ev Store) × State)) : State → List (Ev Store) → Prop
  | back {s} : s.rip.toNat = c.P.back → Ends move s (c.last s)
  | stuck {s} : s.rip.toNat ≠ c.P.back → move s = none → Ends move s [.fault]
  | step {s t l r} : s.rip.toNat ≠ c.P.back → move s = some (l, t) → Ends move t r → Ends move s (l ++ r)
open Classical in
/-- The events of the run from s; a fault if it never stops. -/
noncomputable def Call.result (move : State → Option (List (Ev Store) × State)) (s : State) : List (Ev Store) :=
  if h : ∃ l, c.Ends move s l then choose h else [.fault]

end Threshold.Processor

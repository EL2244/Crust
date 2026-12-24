import Small.Core
import Processor.Events
/-! A call on the small machine, as Processor/Call has it on the processor model. -/
namespace Small
open Threshold Threshold.Processor
open Lang (Store Head)

/-- What the calling program chooses from public data: the addresses of the binary, of the table of callbacks, of the workspace and of the six arrays, the words of
this table that are read (ctx, commit, reveal, reply), the return address, and the registers. -/
structure Place where
  (code io work : Nat)
  (arr caller : List Nat)
  back : Nat
  regs : Array Nat
/-- A call: place in the binary and bytes of workspace of the entry, its head, the lengths of the arrays; whether commit number k is
durable; what calls out leave in free registers and memory; whether the hash functions are oracles. -/
structure Call where
  (T : Target) (I : Image) (P : Place)
  (entry work : Nat) (head : Head) (lens : List Nat)
  durable : Nat → Bool
  junk : State → State
  ideal : Bool

def bytes (m : Array Nat) (a n : Nat) : Bytes := (List.range n).map fun k => rd m (a + k) % 256
variable (c : Call)
def Call.top : Nat := rd c.P.regs c.T.sp
def Call.over : Nat := if c.T.pushes then 8 else 0
/-- The arguments: io, work, and each array with its length unless this is fixed. -/
def Call.args : List Nat :=
  c.P.io :: c.P.work :: ((c.head.params.zip (c.P.arr.zip c.lens)).flatMap fun (p, a, n) => if p.size.isSome then [a] else [a, n])
def Call.rights : Rights :=
  let a := c.P.arr.zip c.lens
  ⟨(c.P.code, c.I.bytes.length) :: (c.P.io, 32) :: (c.top + c.over, 8 * (c.args.length - c.T.args.length)) :: a.drop 2,
    (c.P.work, c.work) :: a.take 2, (c.top - c.I.stack, c.I.stack + c.over)⟩
/-- The state s is at the entry. Its memory holds the binary, the table of callbacks, the arguments and the inputs, and ranges that are written meet
no other. Free registers without an argument hold anything. -/
structure Call.Ready (s : State) (ins : List Bytes) : Prop where
  start : s.ip = c.P.code + c.entry ∧ s.done = 0 ∧ s.flag = none
  lens : c.lens = ins.map (·.length) ∧ c.P.arr.length = 6 ∧ c.P.caller.length = 4
  image : bytes s.mem c.P.code c.I.bytes.length = c.I.bytes ∧ c.P.code % 16 = 0
  io : (List.range 4).map (fun k => load s.mem (c.P.io + 8 * k) 8) = c.P.caller
  arrays : (c.P.arr.zip c.lens).map (fun r => bytes s.mem r.1 r.2) = ins
  regs : s.r.size = 64 ∧ (∀ r, s.reg r < 2 ^ (if r < 32 then 64 else 128)) ∧ c.T.args.map s.reg = c.args.take c.T.args.length ∧
    ∀ r, r ∉ c.T.free ∨ r ∈ 30 :: c.T.args → s.reg r = rd c.P.regs r
  stack : c.I.stack ≤ c.top ∧ (c.top + c.over) % 16 = 0 ∧
    (List.range (c.args.length - c.T.args.length)).map (fun k => load s.mem (c.top + c.over + 8 * k) 8) = c.args.drop c.T.args.length
  back : (if c.T.pushes then load s.mem c.top 8 else s.reg 30) = c.P.back
  ranges : (c.rights.stack :: c.rights.write).Pairwise apart ∧ (∀ r ∈ c.rights.stack :: c.rights.write, ∀ q ∈ c.rights.read, apart r q) ∧
    ∀ r ∈ c.rights.stack :: c.rights.read ++ c.rights.write, r.1 + r.2 ≤ s.mem.size ∧ s.mem.size + 2 ^ 33 ≤ 2 ^ 64
  outside : (c.P.back :: c.P.caller.drop 1).Nodup ∧ ∀ a ∈ c.P.back :: c.P.caller.drop 1, apart (a, 1) (c.P.code, c.I.bytes.length)

/-- The bytes of a range that may be read. -/
def Call.read (s : State) (a n : Nat) : Option Bytes :=
  if inside (c.rights.read ++ c.rights.write) a n then some (bytes s.mem a n) else none
/-- The bytes that lie in no range of the call. -/
def Call.foreign (a : Nat) : Bool := !inside (c.rights.stack :: c.rights.read ++ c.rights.write) a 1
/-- The return from a function outside the code: the registers regs, the flags, the stack below sp and the memory in free hold
anything. -/
def Call.leave (s : State) (regs : List Nat) (free : Nat → Bool) : Option State := do
  let j := c.junk s
  let r := s.r.mapIdx fun i v => if i ∈ regs then rd j.r i % 2 ^ (if i < 32 then 64 else 128) else v
  let m := s.mem.mapIdx fun a v => if c.rights.stack.1 ≤ a ∧ a < s.reg c.T.sp ∨ free a then rd j.mem a else v
  let back := if c.T.pushes then Mop.ret (some c.T.sp) else .jump none (s.reg 30 + 2 ^ 64 - s.ip)
  pure (← back.run c.rights { s with r := r, mem := m, flag := j.flag, ghost := j.ghost } none).1
/-- Function k of the calling program (1 commit, 2 reveal, 3 reply). The flags and all registers show. A fourth argument, which reveal ignores,
gives the size of the words that are revealed. A commit returns the int 1 if it is durable, else any other. -/
def Call.out (k : Nat) (s : State) : Option (List (Ev Store) × State) := do
  let x (j : Nat) := s.reg (c.T.args.getD j 0)
  guard (x 0 = c.P.caller.getD 0 0 ∧ (s.reg c.T.sp + c.over) % 16 = 0 ∧ (k = 2 → x 2 % x 3 = 0))
  let a ← c.read s (x 1) (x 2)
  let t ← c.leave s c.T.free c.foreign
  let (u, v) ← s.flag
  let shown := Ev.leak (s.ip :: u :: v :: s.r.toList)
  if k = 2 then pure ([shown, .reveal ((List.range (x 2 / x 3)).map fun i => load s.mem (x 1 + x 3 * i) (x 3))], t) else
  let b ← c.read s (x 3) (x 4)
  if k = 3 then pure ([shown, .reply a b], t) else
  let (ok, y) := (c.durable s.done, t.reg 0)
  pure (if ok then [shown, .commit (a, b)] else [shown],
    { t.set 0 (if ok then y / 2 ^ 32 * 2 ^ 32 + 1 else if y % 2 ^ 32 = 1 then y - 1 else y) with done := s.done + 1 })
/-- One instruction. Its address shows. Only push and call lower sp, so that nothing below sp is ever read. -/
def Call.step (s : State) : Option (List (Ev Store) × State) := do
  let (m, n) ← c.T.decode (load s.mem s.ip c.T.span)
  guard (inside [(c.P.code, c.I.bytes.length)] s.ip c.T.span ∧ (c.T.pushes ∨ s.ip % 4 = 0))
  let (t, l) ← m.run c.rights { s with ip := s.ip + n } s.flag
  let (a, b) := (s.reg c.T.sp, t.reg c.T.sp)
  guard (a = b ∨ (m matches .push .. | .call ..) ∨ a < b ∧ b ≤ c.top + c.over)
  pure ([.leak (s.ip :: l)], t)
/-- The return to the caller: sp and the registers that are not free are as before. All registers, the flags, the stack below sp and all
memory that may be written show. -/
def Call.last (s : State) : List (Ev Store) :=
  if s.flag.isSome ∧ s.reg c.T.sp = c.top + c.over ∧ ∀ r < 64, r ∈ c.T.sp :: c.T.free ∨ s.reg r = rd c.P.regs r then
    [.leak (s.flag.elim [] (fun f => [f.1, f.2]) ++ s.r.toList ++ 
      ((c.top - c.I.stack, c.I.stack) :: c.rights.write).flatMap fun r => bytes s.mem r.1 r.2)] else [.fault]

universe u
variable {m : Type → Type u} [Monad m] (ask : XQ → m Chunk)
/-- The hash function d on k parts as an oracle. The words from fp + 8 on are address and length of each part and of the output. The
workspace from fp on holds anything afterwards. -/
def Call.hash (d : Dom) (k : Nat) (s : State) : OptionT m (List (Ev Store) × State) := do
  let fp := s.reg c.T.fp
  let x (j : Nat) := load s.mem (fp + 8 + 8 * j) 8
  let parts ← OptionT.mk (pure ((List.range k).mapM fun j => c.read s (x (2 * j)) (x (2 * j + 1))))
  guard (inside [(c.P.work, c.work)] fp (24 + 16 * k) ∧ inside c.rights.write (x (2 * k)) (x (2 * k + 1)))
  let y ← OptionT.lift (xof ask d parts.flatten (x (2 * k + 1)))
  let t ← OptionT.mk (pure (c.leave s (c.T.free ++ c.T.own) fun a => fp ≤ a ∧ a < c.P.work + c.work))
  pure ([.leak (s.ip :: t.ip :: fp :: s.reg c.T.sp :: load s.mem fp 8 :: (List.range (2 * k + 2)).map x), .hash d (parts.map (·.length)) (x (2 * k + 1))],
    { t with mem := Lang.splice t.mem (x (2 * k)) y.toArray })
/-- The events of at most n steps from s. -/
def Call.run : Nat → State → m (List (Ev Store))
  | 0, _ => pure [.fault]
  | n + 1, s => do
    if s.ip = c.P.back then return c.last s
    let next ← match (c.P.caller.drop 1).idxOf? s.ip, c.I.hooks.lookup (s.ip - c.P.code) with
      | some k, _ => pure (c.out (k + 1) s)
      | none, some (d, k) => if c.ideal ∧ c.P.code ≤ s.ip then (c.hash ask d k s).run else pure (c.step s)
      | none, none => pure (c.step s)
    match next with
    | some (l, t) => pure (l ++ (← Call.run n t))
    | none => pure [.fault]

end Small

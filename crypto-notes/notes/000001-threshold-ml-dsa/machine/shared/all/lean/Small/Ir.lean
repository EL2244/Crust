import Small.Core
import Lang.Trace
/-! The intermediate form: structured code on variables and a flat memory. Not trusted. -/
namespace Small.Ir
open Threshold Threshold.Processor
open Lang (rd wr bit Store Oracle Events stream splice)

inductive Opd | var (x : Nat) | lit (n : Nat)
  deriving DecidableEq, Repr, Inhabited
/-- base none: the frame pointer. -/
structure Ref where
  (base index : Option Nat)
  (shift disp : Nat)
  deriving DecidableEq, Repr, Inhabited
inductive Ins
  | mov (d : Nat) (a : Opd)
  | alu (op : Alu) (w d : Nat) (a b : Opd)
  | low (n d a : Nat)
  | set (c : Cond) (d : Nat) (a b : Opd)
  /-- a if c is not 0, else b -/
  | sel (d c : Nat) (a b : Opd)
  | lea (d : Nat) (r : Ref)
  /-- the address of byte off of the binary -/
  | tab (d off : Nat)
  | get (n d : Nat) (r : Ref)
  | put (n : Nat) (r : Ref) (a : Opd)
  /-- a literal b is the amount of a shift -/
  | vec (op : Alu) (w d a : Nat) (b : Opd)
  | dup (w d a : Nat)
  deriving DecidableEq, Repr
inductive Code
  | skip
  | seq (a b : Code)
  | ins (i : Ins)
  | ite (c : Cond) (a b : Opd) (x y : Code)
  /-- do body while i < hi; the number of rounds is fixed at the start -/
  | loop (i : Nat) (hi : Opd) (step : Nat) (body : Code)
  /-- len bytes of the frame from off on become zero and may be used -/
  | zero (off len : Nat)
  | call (f : Nat) (args : List Opd) (dst : Option Nat)
  | exit
  deriving Repr, Inhabited
/-- ps: the variables that take the arguments. The frame has gap bytes for the allocator, then arrays up to frame. -/
structure Fn where
  ps : List Nat
  body : Code
  res : Opd
  (gap frame : Nat)
  deriving Inhabited
/-- out k: function k of the calling program, as in Call.out. -/
inductive Callee | proc (q : Fn) | hook (d : Dom) (k : Nat) | out (k : Nat)

structure St where
  var : Nat → Nat
  mem : Array Nat
  (read write : List (Nat × Nat))
  done : Nat
/-- The oracle, the addresses of the binary and of the table of callbacks, the fate of commits, and the callees. -/
structure Env where
  O : Oracle
  (base io : Nat)
  durable : Nat → Bool
  P : Nat → Option Callee

def upd (f : Nat → Nat) (x v : Nat) : Nat → Nat := fun y => if y = x then v else f y
def St.set (s : St) (x v : Nat) : St := { s with var := upd s.var x v }
def St.setO (s : St) (x : Option Nat) (v : Nat) : St := match x with | some x => s.set x v | none => s
def Opd.val (s : St) : Opd → Nat | .var x => s.var x | .lit n => n
/-- No wrap: addresses of reads and writes lie in ranges. -/
def Ref.at (fp : Nat) (s : St) (r : Ref) : Nat := r.base.elim fp s.var + (r.index.elim 0 s.var) <<< r.shift + r.disp
def loud (w : Nat) : Alu → Bool | .shl | .shr | .rol | .div => true | .mul | .mulh => w == 64 | _ => false
/-- The instruction has an event. -/
def Ins.loud : Ins → Bool | .alu op w .. => Ir.loud w op | .get .. | .put .. => true | _ => false

/-- The new state and the words of the event. -/
def Ins.run (base fp : Nat) (s : St) : Ins → Option (St × List Nat)
  | .mov d a => some (s.set d (a.val s), [])
  | .alu op w d a b =>
    let (x, y) := (a.val s % 2 ^ w, b.val s % 2 ^ w)
    if op = .div ∧ y = 0 then none else some (s.set d (op.eval w x y), op.leak w x y)
  | .low n d a => some (s.set d (s.var a % 2 ^ (8 * n)), [])
  | .set c d a b => if a.val s < 2 ^ 64 ∧ b.val s < 2 ^ 64 then some (s.set d (bit (c.holds (a.val s) (b.val s))), []) else none
  | .sel d c a b => if s.var c < 2 ^ 64 ∧ a.val s < 2 ^ 64 ∧ b.val s < 2 ^ 64 then
      some (s.set d (if s.var c = 0 then b.val s else a.val s), []) else none
  | .lea d r => if r.at fp s < 2 ^ 64 then some (s.set d (r.at fp s), []) else none
  | .tab d off => some (s.set d (base + off), [])
  | .get n d r => if inside (s.read ++ s.write) (r.at fp s) n then some (s.set d (load s.mem (r.at fp s) n), [r.at fp s]) else none
  | .put n r a => if inside s.write (r.at fp s) n then some ({ s with mem := store s.mem (r.at fp s) (a.val s) n }, [r.at fp s]) else none
  | .vec op w d a (.lit k) => some (s.set d (lanes (fun x _ => op.eval w x k) w (128 / w) (s.var a) 0), [])
  | .vec op w d a (.var b) => some (s.set d (lanes (op.eval w) w (128 / w) (s.var a) (s.var b)), [])
  | .dup w d a => some (s.set d (splat w (s.var a % 2 ^ w) (128 / w)), [])

/-- Events, whether the code was left by exit, and the state. none: stuck. -/
abbrev Out := Option (Events × Bool × St)
def Out.andThen (x : Out) (k : St → Out) : Out :=
  match x with
  | some (t, false, s) => (k s).map fun r => (t ++ r.1, r.2)
  | x => x
def rounds (f : St → Out) (test : St → Bool) : Nat → St → Out
  | 0, _ => none
  | n + 1, s => (f s).andThen fun s => if test s then rounds f test n s else if n = 0 then some ([], false, s) else none
def bytesOf (s : St) (a n : Nat) : Option Bytes :=
  if inside (s.read ++ s.write) a n then some ((List.range n).map fun k => rd s.mem (a + k) % 256) else none
def zeroed (m : Array Nat) (a : Nat) : Nat → Array Nat
  | 0 => m
  | n + 1 => zeroed (wr m a 0) (a + 1) n
def bind (ps vs : List Nat) : Nat → Nat := fun x => ((ps.zip vs).lookup x).getD 0

/-- A call out; the arguments are io, then addresses and lengths in bytes (reveal: and the size of a word). A commit that fails
leaves the calling function. -/
def out (E : Env) (k : Nat) (vs : List Nat) (s : St) : Out := do
  let x (j : Nat) := vs.getD j 0
  guard (x 0 = E.io ∧ vs.length = (if k = 2 then 4 else 5) ∧ vs.all (· < 2 ^ 64) ∧ (k = 2 → x 2 % x 3 = 0))
  let a ← bytesOf s (x 1) (x 2)
  if k = 2 then pure ([.leak vs, .reveal ((List.range (x 2 / x 3)).map fun i => load s.mem (x 1 + x 3 * i) (x 3))], false, s) else
  let b ← bytesOf s (x 3) (x 4)
  if k = 3 then pure ([.leak vs, .reply a b], false, s)
  else if E.durable s.done then pure ([.leak vs, .commit (a, b)], false, { s with done := s.done + 1 })
  else pure ([.leak vs, .leak []], true, { s with done := s.done + 1 })
/-- The output lies apart from the parts of the input. -/
def hook (E : Env) (d : Dom) (k : Nat) (vs : List Nat) (s : St) : Out := do
  let x (j : Nat) := vs.getD (j + 1) 0
  guard (vs.length = 2 * k + 3 ∧ vs.all (· < 2 ^ 64) ∧ inside s.write (x (2 * k)) (x (2 * k + 1)) ∧ ∀ j < k, x (2 * j + 1) = 0 ∨
    x (2 * k + 1) = 0 ∨ x (2 * j) + x (2 * j + 1) ≤ x (2 * k) ∨ x (2 * k) + x (2 * k + 1) ≤ x (2 * j))
  let parts ← (List.range k).mapM fun j => bytesOf s (x (2 * j)) (x (2 * j + 1))
  pure ([.leak vs, .hash d (parts.map (·.length)) (x (2 * k + 1))], false,
    { s with mem := splice s.mem (x (2 * k)) (stream E.O d parts.flatten (x (2 * k + 1))).toArray })

/-- enter q fp s: the run of the body of q on the frame at fp. -/
def exec (E : Env) (enter : Fn → Nat → St → Out) (fp frame : Nat) : Code → St → Out
  | .skip, s => some ([], false, s)
  | .seq a b, s => (exec E enter fp frame a s).andThen (exec E enter fp frame b)
  | .ins i, s => (i.run E.base fp s).map fun r => (if i.loud then [.leak r.2] else [], false, r.1)
  | .ite c a b x y, s =>
    if a.val s < 2 ^ 64 ∧ b.val s < 2 ^ 64 then
      let v := c.holds (a.val s) (b.val s)
      (if v then exec E enter fp frame x s else exec E enter fp frame y s).map fun r => (.leak [bit v] :: r.1, r.2)
    else none
  | .loop i hi step body, s =>
    let n := (hi.val s - s.var i + step - 1) / step
    if n < 2 ^ 64 then
      (rounds (fun s => (exec E enter fp frame body s).andThen fun s =>
        if s.var i < 2 ^ 64 ∧ hi.val s < 2 ^ 64 then some ([], false, s) else none)
        (fun s => s.var i < hi.val s) n s).map fun r => (.leak [n] :: r.1, r.2)
    else none
  | .zero off len, s => some ([], false, { s with mem := zeroed s.mem (fp + off) len, write := (fp + off, len) :: s.write })
  | .call f args dst, s =>
    let vs := args.map (·.val s)
    match E.P f with
    | some (.proc q) =>
      if vs.length = q.ps.length ∧ vs.all (· < 2 ^ 64) then
        match enter q (fp + frame) { s with var := bind q.ps vs } with
        | some (t, false, u) => some (t, false, St.setO { s with mem := u.mem, done := u.done } dst (q.res.val u))
        | _ => none
      else none
    | some (.hook d k) => if dst = none then hook E d k vs s else none
    | some (.out k) => if dst = none then out E k vs s else none
    | none => none
  | .exit, s => some ([], true, s)
/-- Calls nest at most d deep. -/
def run (E : Env) : Nat → Fn → Nat → St → Out
  | 0, _, _, _ => none
  | d + 1, q, fp, s => exec E (run E d) fp q.frame q.body s

end Small.Ir

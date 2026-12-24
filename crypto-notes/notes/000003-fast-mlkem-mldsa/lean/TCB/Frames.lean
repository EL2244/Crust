import TCB.Big
import TCB.Standins
/-! # The stack of the C code -/
namespace PQ.Frames
open NistP.Edge

/-- The bytes of local objects, with room for alignment, that are live at once in `c`, if a call of `f` takes `d f` bytes. Not defined for code
with objects of computed size, or with functions that are named otherwise than in a call. -/
def need (d : String → Nat) : Code → Option Nat
  | .scope _ (.num n) align b => (need d b).map (n + align + ·)
  | .call (.fn f) a => (need d a).map (max (d f))
  | .call (.ite c (.fn f) (.fn g)) a => (most (need d c) (need d a)).map (max (max (d f) (d g)))
  | .alloca _ | .scope .. | .call .. | .fn _ => none
  | .set _ a | .cast _ _ a | .load _ a | .ret a => need d a
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .store _ a b | .seq a b | .loop a b | .arg a b => most (need d a) (need d b)
  | .copy _ a b c | .fill a b c | .ite a b c => most (need d a) (most (need d b) (need d c))
  | .apart a b c e => most (most (need d a) (need d b)) (most (need d c) (need d e))
  | .unset | .num _ | .glob _ | .get _ | .brk | .cont | .nil | .stop => some 0
where most (a b : Option Nat) := a.bind fun x => b.map (max x)

/-- A call of `f` takes at most `d f` bytes: 16 for the call, 8 for each variable, and what the body needs. No chain of calls can then
return to a function. A function that the file does not define is taken to need `outside f`. -/
def Fits (P : Program) (outside d : String → Nat) : Prop :=
  (∀ f, outside f ≤ d f) ∧ ∀ e ∈ P.funcs, ∃ n, need d e.2.body = some n ∧ 16 + 8 * e.2.vars + n ≤ d e.1

/-- The functions `fastpq_name_target` are defined and take no more than the KiB listed. -/
def Below (P : Program) (outside : String → Nat) (target : String) (limits : List (String × Nat)) : Prop :=
  ∃ d, Fits P outside d ∧ ∀ e ∈ limits, let f := "fastpq_" ++ e.1 ++ "_" ++ target
    (P.funcs.lookup f).isSome ∧ d f ≤ 1024 * e.2

/-- 33 KiB for SHA-3 and ML-KEM, and 144 KiB for ML-DSA. -/
def promised (e : String × Nat) : String × Nat := (e.1, if e.1.toList.take 5 = "mldsa".toList then 144 else 33)

def sizes (m : Mem) : List Nat := m.toList.map (·.cells.size)

/-- `X`, where a call of `f` is defined only if the objects in memory and `outside f` more bytes stay within `n`. -/
def capped (X : Outside) (outside : String → Nat) (n : Nat) : Outside := fun f a m => if (sizes m).sum + outside f ≤ n then X f a m else none

/-- `c` with a call of `g` after the birth of each local object. -/
def probe (g : String) : Code → Code
  | .scope x n al b => .scope x (probe g n) al (.seq (.call (.fn g) .nil) (probe g b))
  | .set x a => .set x (probe g a)
  | .cast s t a => .cast s t (probe g a)
  | .load n a => .load n (probe g a)
  | .alloca a => .alloca (probe g a)
  | .ret a => .ret (probe g a)
  | .bin o t a b => .bin o t (probe g a) (probe g b)
  | .step n t a b => .step n t (probe g a) (probe g b)
  | .narrow a b => .narrow (probe g a) (probe g b)
  | .store n a b => .store n (probe g a) (probe g b)
  | .seq a b => .seq (probe g a) (probe g b)
  | .loop a b => .loop (probe g a) (probe g b)
  | .call a b => .call (probe g a) (probe g b)
  | .arg a b => .arg (probe g a) (probe g b)
  | .copy o a b c => .copy o (probe g a) (probe g b) (probe g c)
  | .fill a b c => .fill (probe g a) (probe g b) (probe g c)
  | .ite a b c => .ite (probe g a) (probe g b) (probe g c)
  | .apart a b c e => .apart (probe g a) (probe g b) (probe g c) (probe g e)
  | c => c

def probed (g : String) (P : Program) : Program := { P with funcs := P.funcs.map fun e => (e.1, { e.2 with body := probe g e.2.body }) }

/-- `capped`, where `g` is a function that does nothing and needs no room. -/
def gauged (g : String) (X : Outside) (outside : String → Nat) : Nat → Outside :=
  capped (fun f a m => if f = g then some (.unset, m) else X f a m) fun f => if f = g then 0 else outside f

/-- The program neither defines nor names `g`. -/
def Unused (g : String) (P : Program) : Prop := ∀ e ∈ P.funcs, e.1 ≠ g ∧ Top.names g e.2.body = false

end PQ.Frames

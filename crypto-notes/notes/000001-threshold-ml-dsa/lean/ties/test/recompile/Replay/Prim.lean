import Aeneas
/-! The trusted part of the compiled run. Each function here has a plain definition, which the proofs read, and another
form in which it runs: C in replay.h, or an unsafe twin. A list of known length runs as an array or as a window on one, and
a result runs as a value of R. -/
open Aeneas Aeneas.Std Aeneas.Data.ListN
universe u v
namespace Replay

/-- Stops the program. It stands for a declaration that has no code. -/
@[extern "wr_stop"] unsafe def stop (α : Type) (msg : @& String) : α := unsafeCast ()

/-! ## Results -/
inductive R (α : Type u) where
  | ok (a : α) | fail (e : Error) | div (n : Nat)

@[always_inline, inline] unsafe def okImpl {α : Type u} (a : α) : Result α := unsafeCast (R.ok a)
@[always_inline, inline] unsafe def failImpl {α : Type u} (e : Error) : Result α := unsafeCast (R.fail e : R α)
@[always_inline, inline] unsafe def divImpl {α : Type u} : Result α := unsafeCast (R.div 0 : R α)
@[always_inline, inline] unsafe def visImpl {α : Type u} (eff : RustEffect.Input) (_ : RustEffect.Output eff → Result α) : Result α :=
  match eff with | .fail e => unsafeCast (R.fail e : R α)
@[always_inline, inline] unsafe def bindImpl {α : Type u} {β : Type v} (x : Result α) (f : α → Result β) : Result β :=
  match (unsafeCast x : R α) with
  | .ok a => f a
  | .fail e => unsafeCast (R.fail e : R β)
  | .div n => unsafeCast (R.div n : R β)
@[always_inline, inline] unsafe def matchImpl {α : Type u} (r : Result α) : MatchResult α :=
  match (unsafeCast r : R α) with
  | .ok a => .ok a
  | .fail e => .vis (.fail e) PEmpty.elim
  | .div _ => .div
@[extern "wr_never"] opaque neverError (u : Unit) : Error := .panic
@[always_inline, inline] unsafe def neverNow {α : Type u} : Result α := unsafeCast (R.fail (neverError ()) : R α)
@[always_inline, inline] unsafe def neverImpl {α : Type u} (_ : Unit → Result α) : Result α := neverNow

@[implemented_by okImpl] def ok' {α : Type u} (a : α) : Result α := .ok a
@[implemented_by failImpl] def fail' {α : Type u} (e : Error) : Result α := .fail e
@[implemented_by divImpl] def div' {α : Type u} : Result α := .div
@[implemented_by visImpl] def vis' {α : Type u} (eff : RustEffect.Input) (k : RustEffect.Output eff → Result α) : Result α := .vis eff k
@[implemented_by bindImpl] def bind' {α : Type u} {β : Type v} (x : Result α) (f : α → Result β) : Result β := Std.bind x f
@[implemented_by matchImpl] def match' {α : Type u} (r : Result α) : MatchResult α := r.match
/-- A case that the run must not reach: the program stops there. -/
@[implemented_by neverImpl] def never {α : Type u} (x : Unit → Result α) : Result α := x ()
@[csimp] theorem ok_eq : @Result.ok = @ok' := rfl
@[csimp] theorem fail_eq : @Result.fail = @fail' := rfl
@[csimp] theorem div_eq : @Result.div = @div' := rfl
@[csimp] theorem vis_eq : @Result.vis = @vis' := rfl
@[csimp] theorem bind_eq : @Std.bind = @bind' := rfl
@[csimp] theorem match_eq : @Result.match = @match' := rfl

/-! The library's loop under another name, marked so that it is specialized to its body. -/
--#cut aeneas/Aeneas/Std/Primitives 418 418 def loop => @[specialize] def loop'
--#cut aeneas/Aeneas/Std/Primitives 419 419 bind => Std.bind
--#cut aeneas/Aeneas/Std/Primitives 420 420
--#cut aeneas/Aeneas/Std/Primitives 421 421 loop => loop'
--#cut aeneas/Aeneas/Std/Primitives 422 422 ok => .ok
--#cut aeneas/Aeneas/Std/Primitives 423 423
@[csimp] theorem loop_eq : @loop = @loop' := by
  funext α β body; delta loop loop'; rfl

/-! ## Words -/
@[extern "wr_lo"] def lo (n : @& Nat) : UInt64 := UInt64.ofNat n
@[extern "wr_hi"] def hi (n : @& Nat) : UInt64 := UInt64.ofNat (n >>> 64)
@[extern "wr_up"] def up (x : UInt64) : Nat := x.toNat
@[extern "wr_up2"] def up2 (h l : UInt64) : Nat := h.toNat * 2 ^ 64 + l.toNat
/-- The high word of a product. -/
@[extern "wr_mulhi"] def mulhi (a b : UInt64) : UInt64 := UInt64.ofNat ((a.toNat * b.toNat) >>> 64)

/-! ## Lists of known length -/
variable {α : Type u}
@[extern "wr_to_list"] def toList {α : Type u} {n : @& Nat} (l : @& ListN α n) : List α := l.toList
@[extern "wr_from_list"] def fromList {α : Type u} (l : @& List α) : ListN α l.length := .fromList l
@[csimp] theorem toList_eq : @ListN.toList = @toList := rfl
@[csimp] theorem fromList_eq : @ListN.fromList = @fromList := rfl
def ofList {n : Nat} (l : List α) (h : l.length = n) : ListN α n := cast (congrArg (ListN α) h) (.fromList l)
theorem toList_ofList {n : Nat} (l : List α) (h : l.length = n) : (ofList l h).toList = l := by
  subst h; exact ListN.from_to_inverse
@[extern "wr_get"] def get {α : Type u} {n : @& Nat} (l : @& ListN α n) (i : UInt64) (h : i.toNat < n) : α :=
  l.toList[i.toNat]'(by rw [ListN_length]; exact h)
@[extern "wr_set"] def set {α : Type u} {n : @& Nat} (l : ListN α n) (i : UInt64) (_ : i.toNat < n) (x : α) : ListN α n :=
  ofList (l.toList.set i.toNat x) (by simp [ListN_length])
/-- The value at i, and the list, in which the place i is set again before anything reads it. -/
@[extern "wr_lend"] def lend {α : Type u} {n : @& Nat} (l : ListN α n) (i : UInt64) (h : i.toNat < n) : α × ListN α n := (get l i h, l)
@[extern "wr_push"] def push {α : Type u} {n : @& Nat} (l : ListN α n) (x : α) : ListN α (n + 1) :=
  ofList (l.toList ++ [x]) (by simp [ListN_length])
@[extern "wr_append"] def append {α : Type u} {n m : @& Nat} (l : ListN α n) (r : @& ListN α m) : ListN α (n + m) :=
  ofList (l.toList ++ r.toList) (by simp [ListN_length])
/-- The k values from a on, as a window. -/
@[extern "wr_window"] def window {α : Type u} {n : @& Nat} (l : @& ListN α n) (a : @& Nat) (k : @& Nat) (h : a + k ≤ n) : ListN α k :=
  ofList ((l.toList.drop a).take k) (by simp [ListN_length]; omega)
/-- The same as an array of its own. -/
@[extern "wr_copy"] def copy {α : Type u} {n : @& Nat} (l : @& ListN α n) (a : @& Nat) (k : @& Nat) (h : a + k ≤ n) : ListN α k :=
  ofList ((l.toList.drop a).take k) (by simp [ListN_length]; omega)
/-- The first k values, in place. -/
@[extern "wr_shrink"] def shrink {α : Type u} {n : @& Nat} (l : ListN α n) (k : @& Nat) (h : k ≤ n) : ListN α k :=
  ofList (l.toList.take k) (by simp [ListN_length]; omega)
/-- The list with r written from a on. -/
@[extern "wr_blit"] def blit {α : Type u} {n k : @& Nat} (l : ListN α n) (a : @& Nat) (r : @& ListN α k) (h : a + k ≤ n) : ListN α n :=
  ofList (l.toList.take a ++ r.toList ++ l.toList.drop (a + k)) (by simp [ListN_length]; omega)
/-- The same list, no longer a window. -/
@[extern "wr_settle"] def settle {α : Type u} {n : @& Nat} (l : ListN α n) : ListN α n := l
@[extern "wr_replicate"] def replicate {α : Type u} (n : @& Nat) (x : α) : ListN α n := ofList (List.replicate n x) (by simp)

def sealed : List String := ["Aeneas.Data.ListN.ListN", "Aeneas.Data.Coinductive.CoInd"]
def trusted : List String := []
/-- Functions that the compiler puts in place of their calls, whatever their size. -/
def inlined : List String := ["Aeneas.Std.core.iter.range.IteratorRange.next"]
end Replay

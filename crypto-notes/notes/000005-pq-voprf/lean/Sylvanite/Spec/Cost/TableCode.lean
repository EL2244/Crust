import Sylvanite.Spec.Cost.Table
import Sylvanite.Spec.Cost.Code
import Sylvanite.Spec.Protocol
import Sylvanite.TCB.Traces.Reduce
/-! The table operations, answered by code/reduce/src/table.rs. -/
open Aeneas Aeneas.Std sylvanite_reduce

namespace Sylvanite.Cost
open Final Leak Impl
variable {X α : Type} {RX : X → Type}

def u8s (b : Bytes) : List U8 := b.map (⟨·⟩)
def u64s (w : List Word) : List U64 := w.map (⟨·⟩)

/-- A string as a slice. Strings of 2^31 bytes or more are refused. -/
def toSlice (b : Bytes) : Option (Slice U8) :=
  if h : b.length < 2 ^ 31 then some (.from (u8s b) (by simp [u8s]; scalar_tac)) else none

def toBlock (v : Block) : Array U64 17#usize := arrayOf _ fun i => ⟨v i⟩

namespace Machine
def op (q : Op) : Machine X RX q.Ans := Comp.ask (Q := Op ⊕ X) (R := SumR Op.Ans RX) (.inl q)

/-- The call `m`, which has the trace `t` and does not hash; `none` if it panics. -/
def exec (m : Result α) (t : Trace) : Machine X RX (Option α) :=
  (fun _ => Option.ofResult m) <$> op (.tick t.length)

/-- A call that gets 17 fresh words and returns a hash value. -/
def answer (b : Bytes)
    (f : Slice U8 → Array U64 17#usize → Result (table.Table × Array U64 17#usize))
    (t : Slice U8 → Array U64 17#usize → Trace) : Machine X RX (Block × Option table.Table) :=
  match toSlice b with
  | none => pure (0, none)
  | some s => do
    let v := toBlock (← Suite.forFin fun _ => op .word)
    (fun o => (o.elim 0 (blockV ·.2), o.map (·.1))) <$> exec (f s v) (t s v)
end Machine
open Machine

/-- After a panic or a string that is too long the state is `none`. -/
noncomputable def tableCode : ∀ q : TOp, Option table.Table → Machine X RX (q.Ans × Option table.Table)
  | .tick n, T => (·, T) <$> op (.tick n)
  | .word, T => (·, T) <$> op .word
  | .hash b, some T => answer b (table.hash T) (Of.sylvanite_reduce.table.hash.tr T)
  | .priv b, some T => answer b (table.private T) (Of.sylvanite_reduce.table.private.tr T)
  | .put b v, some T => match toSlice b with
    | none => pure ((), none)
    | some s => ((), ·) <$> exec (table.put T s (toBlock v)) (Of.sylvanite_reduce.table.put.tr T s (toBlock v))
  | .mark, some T => ((), ·) <$> exec (table.mark T) (Of.sylvanite_reduce.table.mark.tr T)
  | .undo, some T => ((), ·) <$> exec (table.undo T) (Of.sylvanite_reduce.table.undo.tr T)
  | .hash _, none | .priv _, none => pure (0, none)
  | .put .., none | .mark, none | .undo, none => pure ((), none)

/-- The program run on the table code, from the value of `table::empty`. -/
noncomputable def Upper.compile (U : Upper X RX (Option α)) : Machine X RX (Option α) :=
  (fun o => o.2.bind fun _ => o.1) <$> U.machine tableCode (some ⟨.Empty, .Empty, 1#u64, 0#u64⟩)

end Sylvanite.Cost

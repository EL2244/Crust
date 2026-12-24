import Lang.Sem
import Processor.Feed
/-! Transducers: composition, and trees in continuation style. -/
namespace Threshold.Processor

abbrev Seen := List (Ev Bytes)
/-- First a, then b on what a shows. -/
def Tr.comp : Tr → Tr → Tr
  | .done, b => rest b
  | .put l k, b => push b fun g => comp k (g (some l))
  | .get k, b => push b fun g => .get fun x => match x with
    | some l => comp (k (some l)) (.get g)
    | none => comp (k none) (g none)
where
  /-- what b shows before it waits -/
  push : Tr → ((Option (List Nat) → Tr) → Tr) → Tr
    | .done, _ => .done
    | .put l k, f => .put l (push k f)
    | .get g, f => f g
  rest : Tr → Tr
    | .put l k => .put l (rest k)
    | _ => .done

/-- Trees in continuation style. -/
def K (α : Type) := (α → Tr) → Tr
instance : Monad K where
  pure a := fun k => k a
  bind x f := fun k => x fun a => f a k
def K.put (l : List Nat) : K Unit := fun k => .put l (k ())
/-- The words of the next event, if it is leakage. -/
def K.get : K (List Nat) := fun k => .get fun x => k (x.getD [])
def K.rep (f : Nat → K Unit) : Nat → Nat → K Unit
  | 0, _ => pure ()
  | n + 1, j => do f j; K.rep f n (j + 1)

end Threshold.Processor

import Lang.Base
/-! Transducers: they read the words of leakage of a run, one event after the other, and put other leakage in their place. -/
namespace Threshold.Processor

/-- get: the words of the next event if it is leakage, else none. -/
inductive Tr
  | done
  | put (l : List Nat) (k : Tr)
  | get (k : Option (List Nat) → Tr)
/-- Words of leakage are dropped, all other events pass unread. The result: what is seen, and the rest of the tree. -/
def Tr.feed {σ : Type} : Tr → List (Ev σ) → List (Ev σ) × Tr
  | .done, _ => ([], .done)
  | .put l k, t => let r := k.feed t; (.leak l :: r.1, r.2)
  | .get k, [] => ([], .get k)
  | .get k, .leak l :: t => (k (some l)).feed t
  | .get k, x :: t => let r := (k none).feed t; (x :: r.1, r.2)

end Threshold.Processor

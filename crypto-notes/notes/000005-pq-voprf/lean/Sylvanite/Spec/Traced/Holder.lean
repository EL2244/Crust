import Sylvanite.TCB.Traces.Holder
/-!
The client of code/bridge/src/holder.rs. Of inputs, outputs and requests only the lengths are public, and of keys
and sessions what the schemes' views show. The record, references, tags and job numbers are public.
-/
open sylvanite_bridge sylvanite_core sylvanite_core.Shipped Aeneas.Std
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sylvanite.Leak.Plain.Holder
abbrev H := holder.Holder Key State
def reply (r : holder.Reply) := match r with
  | .Key s => (.inl s : _ ⊕ _ ⊕ _ ⊕ Unit ⊕ _)
  | .Request q => .inr (.inl (lenV q))
  | .Outputs y => .inr (.inr (.inl (lenV y)))
  | .Done => .inr (.inr (.inr (.inl ())))
  | .Fail e => .inr (.inr (.inr (.inr e)))
def turn (s : holder.Turn) := match s with
  | .Save b => (.inl b : _ ⊕ _)
  | .End r => .inr (reply r)
def wait (w : holder.Wait) := match w with
  | .Nothing => (.inl () : Unit ⊕ _ ⊕ _)
  | .Check n r b => .inr (.inl (n, r, b))
  | .Refund y => .inr (.inr (lenV y))
def job (j : holder.Job State) := (j.number, state j.state)
def held (h : H) := (h.code, h.shape, h.limit, h.burst, h.period, h.trusted, h.key_ref,
  Option.map key h.key, h.era, h.spent, mapV (Option.map job) h.jobs, wait h.wait)
def call (c : holder.Call) := match c with
  | .Validate a => (.inl a : _ ⊕ _ ⊕ _ ⊕ _ ⊕ _)
  | .Load a => .inr (.inl a)
  | .Blind n t xs now => .inr (.inr (.inl (n, t, lens xs, now)))
  | .Finalize n r now => .inr (.inr (.inr (.inl (n, r, now))))
  | .Cancel n => .inr (.inr (.inr (.inr n)))

end Sylvanite.Leak.Plain.Holder

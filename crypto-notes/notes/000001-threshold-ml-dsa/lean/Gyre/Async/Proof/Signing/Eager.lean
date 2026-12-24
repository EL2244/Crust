import Gyre.Async.Proof.Signing.EagerTape
open Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
open scoped ENNReal

namespace Eager

def lazy (z : ISt) : St := ⟨fun i => (z.attempts i).1, z.msgs, fun _ => none⟩
def moved (z : ISt) (i : ℕ) (ms : List Bytes) (r : Attempt × ℕ) : ISt := ⟨Function.update z.attempts i r, ms⟩

theorem step_eq (s : St) (z : ISt) (i : ℕ) (c : Attempt) (ms : List Bytes) (hs : s.set = fun _ => none) (hm : s.msgs = ms)
    (hc : s.attempts i = c) (ht : ∀ j, j ≠ i → s.attempts j = (z.attempts j).1) :
    s.step i = nextAt c (z.attempts i).2 >>= fun r => pure (r.1, lazy (moved z i ms r.2)) := by
  obtain ⟨atts, msgs, set⟩ := s
  simp only at hs hm hc ht
  subst hs hm hc
  have e : St.hash ⟨atts, msgs, fun _ => none⟩ = Coin.call := rfl
  rw [St.step, e, next_eq _ (z.attempts i).2, map_def, bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  simp only [pure_def, ret_bind, lazy, moved]
  congr 3
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Function.update_of_ne hj, ht j hj]

end Eager

end Gyre.Async.Base

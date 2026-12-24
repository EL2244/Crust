import Refine.Aggregate.Proof.Check.MathOpen
import Refine.Aggregate.Proof.Load.Params

namespace Refine.Aggregate.Load.Sys
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.KeyLists Aggregate.Iop.Fidelity aggregate_verify Refine.Aggregate.Load Refine.Aggregate.Packed
open Aggregate.Iop.Fields (K E2 E4)

theorem getD_val (l : List U64) (i : ℕ) : (l.map (·.val)).getD i 0 = l[i]!.val := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem!_eq_getElem?_getD]
  cases l[i]? <;> rfl

theorem words_len {v : List U64} {b : Slice U8} (h : wds v = Aggregate.Reader.wordsOf (bytes b.val)) : 8 * v.length ≤ Usize.max + 7 := by
  have := congrArg List.length h
  rw [wds_length, Math.Check.length_wordsOf, bytes_length] at this
  have := b.property
  omega

theorem Parts.same {S T : Sys K E2 E4} {cols : ℕ} {s : systems.system.System 4#usize} {t u : table.terms.Terms 4#usize}
    (hS : Lists S t) (hT : Lists T u) (e : Chk.printed t = Chk.printed u) (h : Parts S cols s) : Parts T cols s := by
  have a : S.MU = T.MU := hS.mu.symm.trans ((congrArg RList.mu e).trans hT.mu)
  have b : S.M = T.M := hS.m.symm.trans ((congrArg RList.m e).trans hT.m)
  have c : S.lty = T.lty := hS.lty.symm.trans ((congrArg RList.lty e).trans hT.lty)
  have d : S.tab = T.tab := funext fun P => by
    rw [← hS.value, ← hT.value, value, value, ← Chk.toLst_printed, e, Chk.toLst_printed]
  unfold Parts OwnOk AccumulatorOk StackOk TypeZero at h ⊢
  rw [← a, ← b, ← c, ← d]
  exact h

def colsOf (p : pins.SystemPin) : ℕ := if 10 < p.pin.ln.val then p.pin.ln.val + 9 else 19

end Refine.Aggregate.Load.Sys

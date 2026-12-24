import Aggregate.Circuit.Proof.Fidelity.TieTab
import Refine.Aggregate.Proof.Load.ChkSys
open aggregate_verify.table

namespace Refine.Aggregate.Load
open Aeneas Aeneas.Std Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.KeyLists Aggregate.Iop.Fidelity Refine.Aggregate.Packed aggregate_verify
open Aggregate.Iop.Fields (K E2 E4)

structure Lists (S : Sys K E2 E4) (t : terms.Terms 4#usize) : Prop where
  mu : t.mu_max.val = S.MU
  m : t.m_max.val = S.M
  lty : t.lty.val = S.lty
  value : ∀ P, value t P = S.tab P

theorem lists_of {S : Sys K E2 E4} {bs : List UInt8} {L : Tie.Terms} {t : terms.Terms 4#usize}
    (hL : Tie.read bs = some L) (hM : S.Ms = Tie.mats L) (ht : Chk.printed t = ofPlain L)
    (h1 : t.mu_max.val = S.MU) (h2 : t.m_max.val = S.M) (h3 : t.lty.val = S.lty) : Lists S t := by
  refine ⟨h1, h2, h3, fun P => ?_⟩
  have a : L.stack.1 = S.MU := (congrArg RList.mu ht).symm.trans h1
  have b : L.stack.2.1 = S.M := (congrArg RList.m ht).symm.trans h2
  have c : L.stack.2.2 = S.lty := (congrArg RList.lty ht).symm.trans h3
  rw [value, ← Chk.toLst_printed, ht, value_toLst_ofTie,
    Tie.listing_eq bs L S P hL hM (by rw [← a, ← b, ← c])]

end Refine.Aggregate.Load

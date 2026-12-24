import RecursiveGate.HashedVerifiers
import RecursiveGate.CompiledCheck
import RecursiveGate.WideRootCheck
/-! Every listed id has its verifier; so vf_ok holds for all ids of a registry that passes okR. -/
namespace RecursiveGate.RootCheck
open RecursiveVerifier LedgerRules.ChainCircuits
theorem fineA {key k S kids} (t : okR key k S kids = true) {s} (m : s ∈ S) (rk) : (vrA key k S s.id rk).Ok (rgOf key k S kids) s.id := by
  obtain ⟨a, -⟩ := okB_id (okR_b t) m; have b := okB_sp (okR_b t)
  rw [vrA, show rowOf S s.id = s from spec_mem (regOk_sp b.1).2.2.2 m]; split; swap; exact (fine t m).2 (Bool.eq_false_iff.2 ‹_›) rk
  obtain ⟨w, q⟩ := Sum.isRight_iff.1 (a.2.2.2.2.1.trans ‹_›); have u := a.2.1.symm.trans q; have e := (shOf_s s.e).2; have o := (shB_ok a.2.2.2.2.2).2.1; rw [u] at e o
  have := wide_ok q o ⟨okB_k (okR_b t), b.2.2.1⟩ (kf2 (keys (encW key) (spOf s.e).dm rk)) (s.e[6]! / 2 ^ 32)
  rwa [show NodeText.sp w.s _ = _ from e.1, show w.s.nb = _ from e.2.1, (shOf_w u).1, (shOf_w u).2] at this
#print axioms fineA
end RecursiveGate.RootCheck

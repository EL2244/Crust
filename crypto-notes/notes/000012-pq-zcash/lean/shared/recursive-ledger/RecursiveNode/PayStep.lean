import RecursiveNode.HashSignerRegistry
import LedgerRules.HistoryBehindPort
/-! pay in the form that bytes_H reads: the step at outQuad, and Kid from the rows that stepQ decodes (DownQ's last part). -/
set_option autoImplicit false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.PrunedWindows CompiledCircuits CompiledCircuits.FrameRows List
theorem pay_app2 {Lg : Leaf.Calls} {I : Inst} {P : Par} {sg lk rr : W4 → W4 → Bool} {d : Nat} {alg : U} {x : Ob} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) (s : x.Sat Lg) {ns e m R Gs j p L gs} (k : Frm x ns) (vt : P.vt.Nat)
    (c : (cutQuad P false true e m R).R.checkCL I.cv Gs x.1.b x.1.cap j false p L gs = true) (f : (p.port.map (·.2)).take 4 = x.1.F.take 4) : let u := cutQuad P false true e m R; let v := wit L decW x.2; let i := u.inp v
    App2 I P (CachedHistory.outQuad P true e m) sg lk rr d alg x [.baseStep (.v i.1 i.2)] ∧ ∀ D rs, u.inn I.o (u.R.port (val I.o) v) rs → rowsC I.o e rs ⊆ D → CachedHistory.Kid I.o P true e D i.2.hr (i.2.hist.take m) false := by
  intro u v i
  obtain ⟨_, _, ⟨a, rfl, rfl⟩, w, -⟩ := leaf_rows hL I.real s.1 s.2.1 s.2.2 (cutQuad_ok (o := I.o) vt).natural c
  rw [← take_append_drop 4 (p.port.map _), f, map_append, map_take, k.2.2] at w
  have sh : i.shape P u.out = true := (VIn.shape_iff P _ _).2 (Tr.vin.unit_ofVars _ _)
  refine ⟨one (cons.inj w).1 fun _ _ => Option.isSome_iff_exists.2 ⟨_, (R_v P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨sh, (live_ok P).1 a⟩))⟩, fun D rs n z => ⟨rs, n.2 _ _ ?_ rfl, z⟩⟩
  simp only [VIn.shape, VWit.shape, u, cutQuad, hQuad, Bool.and_eq_true, beq_iff_eq, replicate_zero, append_nil] at sh
  have l : i.2.hist.length = m + P.C := by simpa using congrArg length sh.2.2
  rw [length_take]; omega
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.pay_app2

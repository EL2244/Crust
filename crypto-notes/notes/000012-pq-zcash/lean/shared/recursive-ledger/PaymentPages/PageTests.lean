import PaymentPages.PageLaw
import LedgerRules.RejectKeyGuard
/-! PgOk from tests on the table and the names of the lane's functions. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe
variable {S : Setup}
theorem pgOk_of {H kinds Ka Kb} (ok : S.T.ok = true) (b0 : S.b0 ∈ S.T.rows) (n : S.rowFrom.length + 1 = S.T.rows.length) (u : S.rowFrom.Pairwise (· < ·)) (z : 0 ∉ S.rowFrom) (num : S.o.num = numW)
    (vs : DefaultFormat.all S.T.tab ⊆ [vsDf Ka, vsDv Kb, vsLT Ka, vsWG Ka]) (k : LaneTies S.c S.net.H) (dc : S.c.dec = decB H kinds) : PgOk S := by
  have L : PS.Law (opsQuadK 0 .z .z fun _ => .z) (vsDf Ka).s := DefaultFormat.laws Ka Kb _ (.head _)
  have p := DefaultFormat.parsMemos (net := 0) (chid := .z) (pk := .z) (Kp := fun _ => .z) Ka Kb
  have e (V : Vs W4) : V.s.par S.o = V.s.par (opsQuadK 0 .z .z fun _ => .z) := by unfold PS.par; rw [num]; rfl
  refine ⟨b0, num, ⟨ok, fun V m => ?_, fun V m Z w g => ?_⟩, ⟨k, S.b0.on, wide_dec dc⟩, len_of fun V m => ?_, reach_of n u z⟩
  · have := vs m; simp only [mem_cons, not_mem_nil, or_false] at this
    rw [num]; rcases this with rfl | rfl | rfl | rfl <;> exact ⟨L.xor, L.un⟩
  · rw [e, e] at g
    have q := (pairwise_append.1 (pairwise_map.1 p : Pairwise _ ([_, _, _, _] ++ [_]))).1
    exact Pairwise.forall_of_forall_of_flip (R := fun a b : Vs W4 => a.s.par _ = b.s.par _ → a = b) (fun _ _ _ => rfl) (q.imp fun u v => (u v).elim) (q.imp fun u v => (u v.symm).elim) (vs m) (vs w) g
  · have := vs m; simp only [mem_cons, not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl <;> exact (by decide : 0 < 49)
end LedgerRules.HushGames.OnceLinks
#print axioms LedgerRules.HushGames.OnceLinks.pgOk_of

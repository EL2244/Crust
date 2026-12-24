import LedgerRules.StaticMemoCredit
/-! The static memo's Check keeps only at indices that the device read: the one in its own record, or a payee's marked own. -/
namespace LedgerRules.ChainCircuits.PS
open List Safe
theorem keepsBy {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {X : PS W} {ys : List (Payee W)} (on : ∀ c, P.off c = false) :
    KeepsBy o P (X.chk o P ys) fun au vr q => (X.mine o P au vr q.hd).toList.map (·.1) ++ ys.map (·.a.j) := fun au vr q ls h y m k => by
  obtain ⟨_, l, _, _, a, b, c, rfl⟩ := (chk_iff on).1 h
  have i := fun u (t : X.mine o P au vr q.hd = some u) => mem_append_left (ys.map (·.a.j)) (mem_map_of_mem (f := (·.1)) (Option.mem_toList.2 t))
  rw [SReq.paid, ← outsAt_fst (P := P), zip_append (by simp [b]), zip_map_left] at m
  rcases mem_append.1 m with m | m
  · obtain ⟨x, mx, rfl⟩ := mem_map.1 m
    have := c x mx; split at this
    · next t => obtain ⟨u, t, e⟩ := (Option.any_eq_true ..).1 t
                exact ⟨u.1, i u t, (congrArg Note.pk (beq_iff_eq.1 e)).symm.trans (((mine_some t).2.2 _).1.trans (mine_some t).1)⟩
    · obtain ⟨u, f, t, e⟩ := (line_iff on).1 this
      exact ⟨u.a.j, mem_append_right _ (mem_map_of_mem (mem_of_find?_eq_some f)), (congrArg Note.pk t.nt).trans (t.own (by simpa [e, face] using k))⟩
  · obtain ⟨u, t, e⟩ := a _ (Option.mem_toList.1 (of_mem_zip m).1); exact ⟨u.1, i u t, e ▸ (mine_some t).1⟩
end LedgerRules.ChainCircuits.PS
#print axioms LedgerRules.ChainCircuits.PS.keepsBy

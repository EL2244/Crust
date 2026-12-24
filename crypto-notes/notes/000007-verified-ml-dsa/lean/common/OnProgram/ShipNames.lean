import OnProgram.ShipNamesA
/-! The names in the C text of the printed program. -/
namespace MlDsa.OnProgram
open MlDsa.Lang MlDsa.Lang.Kit
theorem cSites : (sites shipped).map (fun q => (known shipped).lookup (key q.head.name)) = (sites shipped).map some := by
  kernel_rfl
theorem cUses : (uses shipped).map (fun t => (tabs shipped).lookup (key t.name)) = (uses shipped).map some := by
  kernel_rfl
theorem cGlobals : ((globals shipped).map key).Nodup := by decide +kernel
theorem cGood2 : (share (procs shipped ++ shipped) 2).all (C.good cKeys) = true := by decide +kernel
theorem cUniq : C.uniq 65521 cKeys = true := by decide +kernel
theorem c_names {P : Program} (h : Program.check shipped = .ok P) : C.Names P :=
  C.names_ok h (fun p hp q hq => found cSites q (List.mem_flatMap.2 ⟨p, hp, hq⟩))
    (fun p hp t ht => found cUses t (List.mem_flatMap.2 ⟨p, hp, ht⟩)) (nodup_of_key cGlobals) cUniq (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (all_shares fun k hk => match k, hk with | 0, _ => cGood0 | 1, _ => cGood1 | 2, _ => cGood2)
end MlDsa.OnProgram

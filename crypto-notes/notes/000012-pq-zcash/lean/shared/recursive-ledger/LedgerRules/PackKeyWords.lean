import LedgerRules.PaymentKeyOrigin
import LedgerRules.SlotNaturality
import LedgerRules.PaymentKeyStatements
/-! Two lemmas over any history slot (PI.proveH, fl_K), for the proof of PkO in PaymentKeyOrder. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion.PlanWorlds.PackKeyWords
open LedgerRules.PassiveSlot LedgerRules.Criterion.PaymentKeys
open LedgerRules.ChainCircuits LedgerRules.Criterion.AccountWord
variable {O A : Term → Prop}
variable {lt : Term → Term → Bool} {P : Par}
variable {Hs : Hist} {Ok : OrdC}
theorem _root_.LedgerRules.Criterion.PaymentKeys.PI.proveH (hv : P.vt.on = false) {au X} {p : Plan Term} (a : PI au p) {ar : Arch Term X} {nk sig fee n z}
    (e : prove (symOps lt) P (nrm P Hs) ar nk p sig fee n = some z) : (dPack z.1).Cl Inert := by
  obtain ⟨an, -, e⟩ := Option.bind_eq_some_iff.1 e
  iterate 3 (replace e := bind_some e; obtain ⟨_, -, e⟩ := e)
  cases e
  refine cl_pack.2 (all_one ⟨cl_body.2 ⟨a.hd, q_opt (fun y e => ?_) trivial, fun g hg => ?_⟩, ih⟩)
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; exact ih
  · obtain ⟨w, mw, m⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hg)
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
    cases s : y.sp <;> simp only [Pos.g0, Pos.g1, Pos.key, Pos.isV, Pos.y, hv, val, s, Bool.false_eq_true, ite_false, Bool.false_and, Bool.or_false, ite_true] <;>
      exact ⟨ih, ih⟩
theorem fl_K : Fl (designH P Hs Term (symOps lt)) := by
  have nt : ∀ x, flat (dNote x : Doc Term) := fun x => by simp [dNote, Doc.ws, flat_list, flat, dn]
  have rw : ∀ x, flat (dRow x : Doc Term) := fun x => by
    simp only [dRow, dPath, dl, Doc.ws, flat_list, flat, dn, db, List.forall_mem_map, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_self]
  have lk : ∀ x, flat (dLink x : Doc Term) := fun x => by simp [dLink, dl, Doc.ws, flat_list, flat, dn, db]
  have hd : ∀ x, flat (dHd x : Doc Term) := fun x => by simp [dHd, dl, Doc.ws, flat_list, flat, dn]
  have ac : ∀ x, flat (dAct x : Doc Term) := fun x => by simp [dAct, dl, flat_list, flat, db, nt, rw]
  have sr : ∀ x, flat (dSReq x : Doc Term) := fun x => by
    simp only [dSReq, dCell, dl, Doc.ws, flat_list, flat, dn, db, nt, lk, hd, ac, List.forall_mem_map, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_self]
  refine ⟨rfl, ⟨sr, fun x => ?_, fun _ => flat_list.2 (List.forall_mem_map.2 fun _ _ => trivial), fun _ => flat_list.2 (List.forall_mem_map.2 fun _ _ => trivial),
    fun _ => flat_list.2 (List.forall_mem_map.2 fun _ _ => trivial), nt⟩, fun _ _ _ _ _ _ => ⟨flat_list.2 (List.forall_mem_map.2 fun s _ => ?_), rfl⟩,
    fun _ ks => cl_map.2 fun k m x q => ⟨k, List.mem_mergeSort.1 m, q⟩⟩
  · show flat (dPlan x)
    simp only [dPlan, dDraft, dHX, dl, Doc.ws, flat_list, flat, dn, db, lk, hd, ac, sr, List.forall_mem_map, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_self]
  · split
    · simp only [dJob, dFact, dVW, dPos, dPath, Doc.tup, dl, Doc.ws, flat_list, flat, dn, db, lk, rw, List.forall_mem_map, List.forall_mem_cons, List.not_mem_nil,
        false_imp_iff, implies_true, and_self]
    · trivial
end LedgerRules.Criterion.PlanWorlds.PackKeyWords

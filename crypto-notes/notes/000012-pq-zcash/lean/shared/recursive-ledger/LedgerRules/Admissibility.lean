import LedgerRules.AdmissibilityClause
import LedgerRules.SlotNaturality
import LedgerRules.WorldTransfer
/-! The second clause of PrivOn (admissibility), whatever the leak. -/
namespace LedgerRules.Criterion.PlanWorlds
open LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits LedgerRules.Priv
variable {P : Par} {Hs : Hist} [HL P Hs] {accts : List Acct} {roles : List Role} {lt lt' : Term → Term → Bool} {S : Term → Term → Prop}
  {w : World (KC P Hs lt)} {w' : World (KC P Hs lt')}
theorem tag_eq (m : Move (KC P Hs lt)) : ((tagD m.input).getD 0).toNat = mtag m := by
  cases m with
  | plan => rw [tag_plan]; rfl
  | join _ _ hos => cases hos <;> rfl
  | _ => rfl
theorem _root_.LedgerRules.Criterion.PR.mtagH {Q} {m : Move (KC P Hs lt)} {m' : Move (KC P Hs lt')} (h : PR Q m.input m'.input) : Criterion.mtag m = Criterion.mtag m' := by
  rw [← tag_eq, h.tag, tag_eq]
theorem Tw.admit (t : Tw accts roles S w w') (hv : P.vt = .empty) {m m' v} (h : PR (C2 S) m.input m'.input)
    (f : m'.formed (symEnv accts roles lt') w' = true) (e : step (symEnv accts roles lt) w m = some v) :
    (step (symEnv accts roles lt') w' m').isSome = true := by
  have k := t.can h (input_can e)
  cases m' with
  | plan => exact plan_runs f k
  | join =>
    simp only [Move.formed, Bool.and_eq_true] at f
    exact some_bind () (guard_some.2 (by
      simp only [Bool.and_eq_true]; exact ⟨⟨f.1, List.all_eq_true.2 fun a m => rfl⟩, f.2⟩)) rfl
  | pressX =>
    refine some_bind () (guard_some.2 (Bool.and_eq_true_iff.2 ⟨can_cl.2 (cl_tup.1 (can_cl.1 k) _ (.tail _ (.head _))), f⟩)) ?_
    split <;> rfl
  | deliver =>
    have f := Bool.and_eq_true_iff.1 f
    exact some_bind () (guard_some.2 (by
      simp only [Bool.and_eq_true]; exact ⟨⟨can_cl.2 (cl_tup.1 (can_cl.1 k) _ (.tail _ (.head _))), f.1⟩, f.2⟩)) rfl
  | forge =>
    cases m with
    | forge =>
      replace e := bind_some e; obtain ⟨_, -, e⟩ := e
      obtain ⟨_, e, -⟩ := bind_some e
      have .cons _ (.cons _ (.cons _ (.cons s _))) := h
      obtain ⟨tb, a, -⟩ := t.steps hv s t.kf t.b.good e
      exact some_bind () (guard_some.2 (can_cl.2 (cl_tup.1 (can_cl.1 k) _ (.tail _ (.head _))))) (some_bind _ a rfl)
    | _ => cases h.mtagH
  | offer =>
    cases m with
    | offer =>
      replace e := bind_some e; obtain ⟨_, -, e⟩ := e
      obtain ⟨_, e, -⟩ := bind_some e
      obtain ⟨_, e, re⟩ := Option.bind_eq_some_iff.1 e
      have .cons _ (.cons p (.cons s _)) := h
      obtain ⟨tb, a, r⟩ := t.steps hv s t.kf t.b.good e
      obtain ⟨y, rfl, rfl⟩ := lift_pack t.u p
      obtain ⟨cl, b⟩ := r.restrictH ((congrArg (restrict _) (pfacts_nat (oh_l t.u lt) y)).symm.trans re)
      exact some_bind () (guard_some.2 (Bool.and_eq_true_iff.2 ⟨can_cl.2 (cl_tup.1 (can_cl.1 k) _ (.head _)), rfl⟩))
        (some_bind cl (Option.bind_eq_some_iff.2 ⟨_, a, (congrArg (restrict _) (pfacts_nat (oh_r t.u t.o) y)).trans b⟩) rfl)
    | _ => cases h.mtagH
  | answer =>
    cases m with
    | answer =>
      replace e := bind_some e; obtain ⟨_, -, e⟩ := e
      replace e := bind_some e; obtain ⟨_, -, e⟩ := e
      replace e := bind_some e; obtain ⟨⟨_, _⟩, -, e⟩ := e
      replace e := bind_some e; obtain ⟨_, -, e⟩ := e
      obtain ⟨_, e, -⟩ := bind_some e
      obtain ⟨_, e, re⟩ := Option.bind_eq_some_iff.1 e
      have .cons _ (.cons _ (.cons s (.cons p _))) := h
      obtain ⟨tb, a, r⟩ := t.steps hv s t.kf t.b.good e
      have k := cl_map.1 (cl_tup.1 (can_cl.1 k) _ (.tail _ (.tail _ (.head _))))
      obtain ⟨y, rfl, rfl⟩ := lift_facts t.u p
      obtain ⟨cl, b⟩ := r.restrictH re
      obtain ⟨f1, f2⟩ := Bool.and_eq_true_iff.1 f
      obtain ⟨s, f1⟩ := Option.isSome_iff_exists.1 f1
      obtain ⟨_, _, q, -⟩ := List.lookup_eq_some_iff.1 f1
      exact some_bind s f1 (some_bind () (guard_some.2 (List.all_eq_true.2 fun f m => can_cl.2 (k f m)))
        (some_bind _ (List.getElem?_eq_getElem (t.b.read.heard (_, s) (q ▸ List.mem_append_right _ (.head _))))
          (some_bind _ (List.getElem?_eq_getElem (of_decide_eq_true f2)) (some_bind cl (Option.bind_eq_some_iff.2 ⟨_, a, b⟩) rfl))))
    | _ => cases h.mtagH
  | _ => exact f
theorem tw_of (a : Sane accts roles w) (b : Sane accts roles w') (u : BiU S) (o : OrdPair lt lt' (C2 S))
    (h : PR (C2 S) (.list (w.view.map (·.wire lt))) (.list (w'.view.map (·.wire lt')))) : Tw accts roles S w w' := by
  rw [← wire_list, ← wire_list] at h
  have x := (unwire h).mem; have y := (unwire (h.flip.mono fun _ _ _ _ => Cl.flip)).mem
  rw [toList_list, toList_list] at x y
  exact ⟨a, b, u, o, x, y⟩
/-- equal recipes are admissible in both plays or in neither -/
theorem admit_K (hv : P.vt = .empty) : Admit (designH P Hs) := by
  intro accts roles p q np nq m0 m1 _ f0 f1 e
  obtain ⟨_, u, o⟩ := oeq_iff.1 e
  have .cons i h := (oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base
  have t := tw_of (sane (hv ▸ rfl) p.ok np) (sane (hv ▸ rfl) q.ok nq) u o h
  refine Bool.eq_iff_iff.2 ⟨fun s => ?_, fun s => ?_⟩ <;> obtain ⟨v, s⟩ := Option.isSome_iff_exists.1 s
  · exact t.admit hv i.last f1 s
  · exact t.symm.admit hv (i.last.flip.mono fun _ _ _ _ => Cl.flip) f0 s
end LedgerRules.Criterion.PlanWorlds

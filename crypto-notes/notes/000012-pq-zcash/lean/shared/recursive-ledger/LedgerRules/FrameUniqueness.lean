import LedgerRules.PlainRunRigidity
import LedgerRules.PlainRunFormsLemmas
import LedgerRules.DistinctNameTable
/-! On plain runs the requests and the look fix the frame. -/
namespace LedgerRules.Criterion.PlanWorlds.ReadBack.RigidRuns
open LedgerRules.Own
open LedgerRules.PassiveSlot LedgerRules.Criterion.PlanWorlds.RigidPlain
open LedgerRules.Criterion.RigidEntries (Fix fix_eq fix_der)
open LedgerRules.ChainCircuits List
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role} {p r : KP P Hs accts roles} {Q : Term → Term → Prop}
theorem unique_K (hP : P.Ok) (hv : P.vt = .empty) (hl : PLaw P Hs Ok) {mde ok} (rr : RerunO (designH P Hs) ok)
    (p r : KP P Hs accts roles) (kp : ok p.lt) (kr : ok r.lt) (g : p.good mde inPlain = true) (rg : rigid roles p.w.ev = true) (ac : r.act = p.act)
    (e : OEq p.lt r.lt (p.seen 0) (r.seen 0)) : r.seen 0 = p.seen 0 := by
  have G := (Bool.and_eq_true_iff.1 g).2
  obtain ⟨F, S, M⟩ := forms_K hP g
  have T := table_design G rg hP (by rw [hv]; rfl) hl F S M
  obtain ⟨_, u, od⟩ := oeq_iff.1 e
  generalize hz : Z (p.seen 0) (r.seen 0) = Z0 at u od
  obtain ⟨n, z⟩ := seen_iff.1 ((hz ▸ oeq_pr e).mono (R' := C2 Z0) fun _ _ _ _ => .base)
  have H : ∀ k ≤ p.ms.length, ∀ j < k, (inp p j).Cl (Fix Z0) ∧ PR (C2 Z0) ((ent p j).wire p.lt) ((ent p j).wire r.lt) ∧ (ent p j).Cl (Fix Z0) := by
    intro k; induction k with
    | zero => exact fun _ => nofun
    | succ k ih =>
      intro l
      have ih := ih (by omega)
      obtain ⟨x, m, v, ev, a⟩ := at_of (p := p) (k := k) l; obtain ⟨x', m', v', ev', a'⟩ := at_of (p := r) (k := k) (n ▸ l)
      have i : ∀ j ≤ k, (inp p j).Cl (Fix Z0) := fun j h => (Nat.lt_or_eq_of_le h).elim (fun h => (ih j h).1) fun h y my =>
        fix_der (fun b mb => let ⟨j, h, q⟩ := upto_K a.pre mb; (ih j h).2.2 b q) (der_of_known (input_known a.step y (inp_at a.mv ▸ h ▸ my)))
      have d := det (fun _ => core_wire _ P _ _ _ hl.doc) rr ⟨p.lt, p.ord, _, v, a.post⟩ ⟨r.lt, r.ord, _, v', a'.post⟩ kp kr
        (all_eq_true.2 fun y my => all_eq_true.1 (plain_disk G) y (mem_of_mem_take (take_x a ▸ (show y ∈ v.ev.reverse from my))))
        (by simp only [Play.act, Play.x, take_x a, take_x a', map_take]
            exact Prod.ext (congrArg (take (k + 1) ·.1) ac.symm) (congrArg (take (k + 1) ·.2) ac.symm))
        (by simp only [map_take]
            refine List.ext_getElem? fun j => ?_
            rw [getElem?_take, getElem?_take]; split
            · rw [inp_get (by omega), inp_get (by omega), (fix_eq u (z j (by omega)).1 (i j (by omega))).eq]
            · rfl)
        fun b c s t => by
          have : ∀ y ∈ (Play.seen (⟨p.lt, p.ord, _, v, a.post⟩ : KP P Hs accts roles) 1).words, Fix Z0 y := fun y my => by
            rcases mem_append.1 my with my | my <;> obtain ⟨d, md, my⟩ := words_list.1 my
            · obtain ⟨j, q⟩ := mem_iff_getElem?.1 (append_nil _ ▸ md)
              rw [map_take, getElem?_take] at q; split at q
              · cases q.symm.trans (inp_get (p := p) (j := j) (by omega)); exact i j (by omega) y my
              · cases q
            · obtain ⟨d, q, rfl⟩ := mem_map.1 md
              rw [a.view.1] at q
              obtain ⟨j, q⟩ := mem_iff_getElem?.1 (a.view.2 ▸ mem_reverse.2 q)
              rw [getElem?_take] at q; split at q
              · exact (ih j ‹_›).2.2 y (by rw [ent, getD_eq_getElem?_getD, q]; exact mem_wire.1 my)
              · cases q
          exact (od _ _ _ _ (fix_der this s) (fix_der this t)).symm
      simp only [a.view.1, a'.view.1, map_cons, cons.injEq] at d
      have w : ∀ j ≤ k, PR (C2 Z0) ((ent p j).wire p.lt) ((ent p j).wire r.lt) := fun j h =>
        (Nat.lt_or_eq_of_le h).elim (fun h => (ih j h).2.1) fun h => h ▸ d.1 ▸ (z k l).2
      refine fun j h => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim (ih j) fun h => h ▸ ⟨i k (Nat.le_refl _), w k (Nat.le_refl _),
        Sx.pin ⟨G, rg, ⟨hP, ⟨hl.weak⟩⟩, fun j h => (ih j h).2.2, F, T, M, u, i, w⟩ a.ev.1 ?_⟩
      rintro y (rfl | ⟨_, _, _, rfl⟩)
      · have s := a.did (pl_of G)
        generalize ent p k = dd at s; generalize sk v = ss at s
        cases s; cases noteAt x (.got y); trivial; exact flat_note _
      · rw [T.credit _ _ _ _ _ a.ev.1]; trivial
  exact (seen_iff.2 ⟨n, fun j l => let h := H _ (Nat.le_refl _) j l
    ⟨fix_eq u (z j l).1 h.1, fix_eq u (z j l).2 fun a m => h.2.2 a (mem_wire.1 m)⟩⟩).eq.symm
end LedgerRules.Criterion.PlanWorlds.ReadBack.RigidRuns

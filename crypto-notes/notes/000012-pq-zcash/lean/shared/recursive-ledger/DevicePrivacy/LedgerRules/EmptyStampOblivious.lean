import DevicePrivacy.LedgerRules.RejectingCoreClauses
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Obliviousness with empty stamps refused, on runs whose cuts keep a payment. -/
namespace DevicePrivacy.LedgerRules.Criterion.UnseenMerges.RefuseUnsorted
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch TwoOrders
variable {P : Par} {two em : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {u v : KP P two R accts roles} {p q : SP P two R em accts roles}
theorem obl_C (sim : Sim P two em R) (h : Oblivious (designQ P two R)) (p q : SP P two R em accts roles) (g : p.good .fresh noDisk = true) (o0 : uncut em p.x = true)
    (ac : p.act = q.act) (s : p.seen 1 = q.seen 1) (e : OEq p.lt q.lt (p.seen 1) (q.seen 1)) :
    p.x = q.x ∧ p.w.view.map (·.wire Term.lt) = q.w.view.map (·.wire Term.lt) := by
  obtain ⟨u, a⟩ := (sim accts roles).1 p o0; obtain ⟨v, b⟩ := (sim accts roles).1 q ((one_act ac.symm).trans o0)
  have e0 := (oeq_tr a b lr_nil lr_nil).2 e
  have s0 := (frame1 a b e0).2 s
  obtain ⟨x, w⟩ := h _ _ u v (a.good ▸ g) (a.ev.2.1.symm.trans (ac.trans b.ev.2.1)) s0 e0
  refine ⟨a.ev.1.trans (x.trans b.ev.1.symm), ?_⟩
  have n : u.ms.map Move.input = v.ms.map Move.input := by simpa using dlist_inj (Doc.cons.inj s0).1
  have nl : u.ms.length = v.ms.length := by simpa using congrArg List.length n
  have rf : ∀ d : Doc Term, PR (C2 Eq) d d := fun d => by induction d <;> constructor <;> first | assumption | exact .base rfl
  have t : StrictTotal Term.lt := ⟨Term.slt_irrefl, Term.slt_trans, fun a b => by
    cases u : Term.lt a b <;> cases v : Term.lt b a <;> simp; exact Term.slt_total a b u v⟩
  rw [← List.reverse_inj, ← List.map_reverse, ← List.map_reverse] at w ⊢
  refine List.ext_getElem (by simp [a.len.2, b.len.2, nl]) fun j l l' => ?_
  simp only [List.length_map] at l l'
  have lj : j < u.ms.length := by simpa [a.len.2] using l
  have y := List.getElem?_eq_getElem (lens.1 ▸ lj : j < u.x.length)
  have en : (ent u j).wire Term.lt = (ent v j).wire Term.lt := by
    have := congrArg (·[j]?) w
    simp only [List.getElem?_map] at this
    rw [ent, ent, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    revert this; cases u.w.view.reverse[j]? <;> cases v.w.view.reverse[j]? <;> simp
  rw [List.getElem_map, List.getElem_map]
  have y' := (congrArg (·[j]?) x).symm.trans y
  have ie : inp u j = inp v j := by rw [inp, inp, n]
  have o := (oeq_iff.1 e0).2.2
  have .cons pi _ := (oeq_pr e0).mono (R' := C2 _) fun _ _ _ _ => .base
  rw [List.append_nil, List.append_nil] at pi
  replace pi := (pr_list.1 pi).2 j _ _ (RigidEntries.inp_get lj) (RigidEntries.inp_get (nl ▸ lj))
  rcases a.ent j _ _ y (List.getElem?_eq_getElem l) with ⟨c, z⟩ | ⟨_, b0, _, c, i0, _, r0⟩ <;>
    rcases b.ent j _ _ y' (List.getElem?_eq_getElem l') with ⟨d, z'⟩ | ⟨_, b1, _, d, i1, _, r1⟩
  · exact (((te_iff (S := Eq) t (fun _ _ _ _ c d => by rw [c2_eq c, c2_eq d]) (te_re c) (te_re d) rfl (ie ▸ rf _)).1 (en ▸ rf _)).mono fun _ _ _ _ => c2_eq).eq
  · exact absurd (i1 ▸ pi) (mix o z (srt_junk d))
  · rw [i0] at pi; exact absurd pi.c2flip (mix (flp o) z' (srt_junk c))
  · have k := Doc.cons.inj (Doc.cons.inj (i0.symm.trans (ie.trans i1))).2
    have k2 := (List.map_inj_right fun _ _ => (Laws.pack ..).1).1 (dlist_inj (Doc.set.inj (Doc.cons.inj k.2).1))
    have ps : pS u.lt P = pS v.lt P := by krfl
    rw [r0, r1, k.1, (List.cons.inj k2).2]; unfold bS; rw [ps]
end DevicePrivacy.LedgerRules.Criterion.UnseenMerges.RefuseUnsorted

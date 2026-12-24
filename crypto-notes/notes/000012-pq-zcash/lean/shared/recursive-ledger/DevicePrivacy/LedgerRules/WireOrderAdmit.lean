import DevicePrivacy.LedgerRules.WireOrderPrivacy
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Obliviousness and admissibility for the wire-order core. -/
namespace DevicePrivacy.LedgerRules.Criterion.UnseenMerges
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch TwoOrders
variable {P : Par} {two : Bool} {R : Nat} (sim : Sim P two R)
theorem te_re {lt lt' i e d s} (h : TE lt P i e d s) : TE lt' P i e d s := by
  have a : pS lt P = pS lt' P := by krfl
  have b : bS lt P = bS lt' P := by unfold bS; rw [a]
  cases h <;> (try rw [a]) <;> (try rw [b]) <;> first | exact .unseen | exact .none _ | exact .no | (constructor <;> assumption)
include sim
theorem admit_S (h : Admit (designQ P two R)) : Admit (designT P two R) := by
  intro accts roles p q g g' m0 m1 wf f0 f1 e
  obtain ⟨u, a⟩ := (sim accts roles).1 p; obtain ⟨v, b⟩ := (sim accts roles).1 q
  obtain ⟨n0, t0, y0, z0⟩ := a.adm m0 f0; obtain ⟨n1, t1, y1, z1⟩ := b.adm m1 f1
  rw [← z0, ← z1]
  exact h _ _ u v (a.ev.1 ▸ g) (b.ev.1 ▸ g') n0 n1 (List.all_eq_true.2 fun y m => List.all_eq_true.1 wf y (List.mem_append.2 ((List.mem_append.1 m).imp (ti_sub t0 y) (ti_sub t1 y)))) y0 y1
    ((oeq_tr a b (lr_cons.2 ⟨t0, lr_nil⟩) (lr_cons.2 ⟨t1, lr_nil⟩)).2 e)
theorem obl_S (h : Oblivious (designQ P two R)) : Oblivious (designT P two R) := by
  intro accts roles p q g ac s e
  obtain ⟨u, a⟩ := (sim accts roles).1 p; obtain ⟨v, b⟩ := (sim accts roles).1 q
  have e0 := (oeq_tr a b lr_nil lr_nil).2 e
  have s0 := (frame_tr a b e0).2 s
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
  refine (((te_iff (S := Eq) t (fun _ _ _ _ c d => by rw [c2_eq c, c2_eq d]) (te_re (a.ent j _ _ y (List.getElem?_eq_getElem l)))
    (te_re (b.ent j _ _ (x ▸ y) (List.getElem?_eq_getElem l'))) rfl ?_).1 (en ▸ rf _)).mono fun _ _ _ _ => c2_eq).eq
  rw [inp, inp, n]; exact rf _
end DevicePrivacy.LedgerRules.Criterion.UnseenMerges

import LedgerRules.SortingNodeModel
/-! Oblivious and Admit for the refusing core and for the node, on any slot. -/
namespace LedgerRules.PassiveSlot
/-- Oblivious on a class of runs, one coalition -/
def OblAtO (D : Design) (ok : Ords) (B : List Ev → Bool) (accts : List Acct) (roles : List Role) : Prop := ∀ (p q : Play D accts roles), ok p.lt → ok q.lt →
  p.good .fresh B = true → p.act = q.act → p.seen 1 = q.seen 1 →
  OEq p.lt q.lt (p.seen 1) (q.seen 1) → p.x = q.x ∧ p.w.view.map (·.wire Term.lt) = q.w.view.map (·.wire Term.lt)
theorem oblO_iff {D ok} : ObliviousO D ok ↔ ∀ a r, OblAtO D ok noDisk a r := .rfl
/-- Admit on a class of runs, one coalition, all orders -/
def AdmitAt (D : Design) (B : List Ev → Bool) (accts : List Acct) (roles : List Role) : Prop :=
  ∀ p q : Play D accts roles, B p.x = true → B q.x = true → Criterion.UnseenMerges.RefuseUnsorted.BAt p q
end LedgerRules.PassiveSlot
namespace LedgerRules.Criterion.PlanWorlds.WireOrder
open LedgerRules.PassiveSlot LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch TwoOrders List
open LedgerRules.Criterion.UnseenMerges (te_iff te_re good_and bS pS)
open LedgerRules.Criterion.UnseenMerges.RefuseUnsorted (uncut mix flp srt_junk blk_inj BAt)
open LedgerRules.Criterion.UnseenMerges.NearestNode (dk TJ)
variable {P : Par} {Hs : Hist} {em : Bool} {accts : List Acct} {roles : List Role} {ok : Ords} {B : List Ev → Bool}
theorem RefusingCore.obl_S (sim : RefusingCore.Sim P Hs em) (h : OblAtO (designH P Hs) ok B accts roles) : OblAtO (designVH P Hs em) ok (fun x => B x && uncut em x) accts roles := by
  intro p q kp kq g ac s e
  obtain ⟨g, o⟩ := good_and.1 g
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q ((Criterion.UnseenMerges.RefuseUnsorted.one_act ac.symm).trans o)
  have e0 := (oeq_tr a b lr_nil lr_nil).2 e
  have s0 := (frame_tr a b e0).2 s
  obtain ⟨x, w⟩ := h u v (a.lt ▸ kp) (b.lt ▸ kq) (a.good ▸ g) (a.ev.2.1.symm.trans (ac.trans b.ev.2.1)) s0 e0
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
  have ie : inp u j = inp v j := by rw [inp, inp, n]
  have .cons r _ := (oeq_pr e0).mono (R' := C2 _) fun _ _ _ _ => .base
  replace r := (Criterion.RigidEntries.prl.1 r).2 j _ _ (by rw [append_nil]; exact RigidPlain.inp_get lj) (by rw [append_nil]; exact RigidPlain.inp_get (nl ▸ lj))
  have y' := (congrArg (·[j]?) x).symm.trans y
  have od := (oeq_iff.1 e0).2.2
  rcases a.ent j _ _ y (List.getElem?_eq_getElem l) with ⟨c, z⟩ | ⟨_, _, _, c, c1, _, c2⟩ <;>
    rcases b.ent j _ _ y' (List.getElem?_eq_getElem l') with ⟨d, z'⟩ | ⟨_, _, _, d, d1, _, d2⟩
  · exact (((te_iff (S := Eq) t (fun _ _ _ _ c d => by rw [c2_eq c, c2_eq d]) (te_re c) (te_re d) rfl (ie ▸ rf _)).1 (en ▸ rf _)).mono fun _ _ _ _ => c2_eq).eq
  · exact absurd (by rw [← d1]; exact r) (mix od z (srt_junk d))
  · exact absurd (by rw [← c1]; exact r.c2flip) (mix (flp od) z' (srt_junk c))
  · have k := (Doc.cons.inj (c1.symm.trans (ie.trans d1))).2
    cases (Doc.cons.inj k).1; cases blk_inj (Doc.cons.inj (Doc.cons.inj k).2).1
    rw [c2, d2, show bS u.lt P = bS v.lt P by unfold bS; rw [show pS u.lt P = pS v.lt P by krfl]]
theorem NodeModel.obl_S (sim : NodeModel.Sim P Hs em) (h : OblAtO (designVH P Hs em) ok B accts roles) :
    OblAtO (node P (nrm P Hs) em none) ok (fun x => B x && dk em roles x) accts roles := by
  intro p q kp kq g ac s e
  obtain ⟨g, o⟩ := good_and.1 g
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q ((Criterion.UnseenMerges.NearestNode.one_act ac.symm).trans o)
  rw [a.ev.1, b.ev.1, a.view, b.view]
  exact h u v (a.lt ▸ kp) (b.lt ▸ kq) (a.good ▸ g) (a.ev.2.1.symm.trans (ac.trans b.ev.2.1)) ((a.seen ..).symm.trans (s.trans (b.seen ..))) ((oeq_tr a b).1 e)
theorem NodeModel.b_tr {u v : VP P Hs em accts roles} {p q} (a : Pair u p) (b : Pair v q) (Bc : BAt u v) : BAt p q := by
  intro m0 m1 wf f0 f1 e
  · obtain ⟨n0, x0, t0, y0, z0⟩ := a.adm m0 f0; obtain ⟨n1, x1, t1, y1, z1⟩ := b.adm m1 f1
    replace e := (oeq_tr a b).1 e
    obtain ⟨_, z, od⟩ := oeq_iff.1 e
    have .cons i w := (oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base
    generalize Z _ _ = S at z od i w
    have f : ∀ {d d'}, PR (C2 S) d d' → OEq u.lt v.lt (u.seen 0 [d]) (v.seen 0 [d']) := fun k => oeq_of z od (.cons (PR.app (.cons k .nil) i.init) w)
    have sb : ∀ {d s x}, TJ d s x → d.words ⊆ s.words ∧ x.words ⊆ s.words := fun h => by
      cases h; exact ⟨fun _ => id, nofun⟩; constructor <;> intro y <;> simp only [Doc.tup, Doc.list, Doc.words, mem_append] <;> grind
    have k : PR (C2 S) n0.input n1.input ∧ PR (C2 S) x0 x1 := by
      have i := i.last
      generalize n0.input = d at t0; generalize n1.input = d' at t1; generalize m0.input = s at t0 i; generalize m1.input = s' at t1 i
      cases t0 <;> cases t1
      · exact ⟨i, .nil⟩
      · next n _ _ => cases i with | cons c => cases c; exact absurd rfl (n _)
      · next n => cases i with | cons c => cases c; exact absurd rfl (n _)
      · simp only [Doc.tup, Doc.list, pr_cons] at i ⊢; exact ⟨⟨i.1, i.2.1.1, i.2.2⟩, i.2.1.2⟩
    have wf' : ∀ {a b : List Term}, a ⊆ m0.input.words → b ⊆ m1.input.words → (a ++ b).all Term.wf = true := fun s t =>
      all_eq_true.2 fun y m => all_eq_true.1 wf y (mem_append.2 ((mem_append.1 m).imp (s ·) (t ·)))
    have pw : ∀ {lt x}, (probe (P := P) (em := em) (Hs := Hs) (lt := lt) x).input = .tup 3 [.n 0, .set .nil, .list [.tup 0 [.tup 2 [.n 0, .ws x.words], .tup 2 []]]] := rfl
    have ps : ∀ {lt x}, (probe (P := P) (em := em) (Hs := Hs) (lt := lt) x).input.words ⊆ x.words := fun {_ x} y m => by
      rw [pw] at m; simp only [Doc.tup, Doc.list, Doc.words, mem_append, not_mem_nil, false_or, or_false] at m; exact (cl_ws (P := (· ∈ x.words))).2 (fun _ => id) y m
    rw [z0, z1, Bc n0 n1 (wf' (sb t0).1 (sb t1).1) y0 y1 (f k.1), ← probe_ok, ← probe_ok,
      Bc _ _ (wf' (ps.trans (sb t0).2) (ps.trans (sb t1).2)) rfl rfl (f ?_)]
    have lw : ∀ {d d'}, PR (C2 S) d d' → LR (C2 S) d.words d'.words := fun h => by
      induction h with | w r => exact lr_cons.2 ⟨r, lr_nil⟩ | n | nil => exact lr_nil | cons _ _ i j => exact i.app j | set _ i => exact i
    rw [pw, pw]; simp only [Doc.tup, Doc.list, pr_cons, pr_n, pr_nil, pr_set, pr_ws, lw k.2, and_self]
theorem RefusingCore.admit_S (sim : RefusingCore.Sim P Hs em) (h : AdmitAt (designH P Hs) B accts roles) : AdmitAt (designVH P Hs em) (fun x => B x && uncut em x) accts roles := fun p q x y => by
  obtain ⟨x, o⟩ := Bool.and_eq_true_iff.1 x; obtain ⟨y, o'⟩ := Bool.and_eq_true_iff.1 y
  obtain ⟨u, s⟩ := (sim accts roles).1 p o; obtain ⟨v, t⟩ := (sim accts roles).1 q o'
  exact RefusingCore.b_tr s t (h u v (s.ev.1 ▸ x) (t.ev.1 ▸ y))
theorem NodeModel.admit_S (sim : NodeModel.Sim P Hs em) (h : AdmitAt (designVH P Hs em) B accts roles) :
    AdmitAt (node P (nrm P Hs) em none) (fun x => B x && dk em roles x) accts roles := fun p q x y => by
  obtain ⟨x, o⟩ := Bool.and_eq_true_iff.1 x; obtain ⟨y, o'⟩ := Bool.and_eq_true_iff.1 y
  obtain ⟨u, s⟩ := (sim accts roles).1 p o; obtain ⟨v, t⟩ := (sim accts roles).1 q o'
  exact NodeModel.b_tr s t (h u v (s.ev.1 ▸ x) (t.ev.1 ▸ y))
end LedgerRules.Criterion.PlanWorlds.WireOrder

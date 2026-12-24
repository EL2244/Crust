import LedgerRules.AlignedDocuments
/-! Device requests, jobs and plans: the forms of two runs related by an op are alike. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
variable {X Y : LeakWd} {A : Al} (h : Hy X Y A) {r r' : Nat} (f : A.op r r')
/-- keys of level l are shown for every spend of the run -/
def Lv (X Y : LeakWd) (A : Al) (l r r' : Nat) : Prop := ∀ t, X.sp r t → A.ky l (X.acc r t) (Y.acc r' t)
include h f
theorem op_run : X.run r ∧ Y.run r' := ⟨(h.g.op _ _ f).2.2.1.1, (h.g'.op _ _ f).2.2.1.1⟩
theorem op_n : X.n r = Y.n r' ∧ X.c r = Y.c r' ∧ X.slots = Y.slots ∧ X.idx r = Y.idx r' := by
  have n := n_eq h.g f
  exact ⟨n, c_eq h.g f, by funext j; simp [LeakWd.slots, h.g.C], by funext j; simp [LeakWd.idx, h.g.C, n]⟩
theorem op_cl {j} (l : j < X.c r) : A.cl r j r' j := (h.g.lk _ _ _ _ (op_lk h f l)).1
theorem op_rk : RK X Y A (X.rho r) (Y.rho r') := rk_rho h (op_rho h.wx h.g f)
theorem rk_cw {q} (o : X.ok r q) (a : q ≠ .rf) (b : ((∃ t, q = .bo t) → A.prs r r') ∧ (q = .tm → A.pf r r')) : RK X Y A (X.cw r q) (Y.cw r' q) := rk_M (.co f o a b)
theorem lv1 : Lv X Y A 1 r r' := fun t s => by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ((h.wx.scA r t (op_run h f).1 s.1).2 s.2)
  have s' := (sp_iff h.g f).1 s
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((h.wy.scA r' t (op_run h f).2 s'.1).2 s'.2)
  simp only [LeakWd.acc, ha, hb]; exact ((h.g.op _ _ f).2.2.2.2 t s.1).2.2.1 a b s.2 ha hb
theorem rk_hdl {t} (l : t < X.c r * X.C) : RK X Y A (X.hdl r t) (Y.hdl r' t) := by
  unfold LeakWd.hdl; by_cases s : X.sp r t
  · rw [if_pos s, if_pos ((sp_iff h.g f).1 s)]; exact rk_M (.ky (lv1 h f t s))
  · rw [if_neg s, if_neg (mt (sp_iff h.g f).2 s)]; exact rk_M (.oo f ⟨l, s⟩)
theorem itm_rel {t} (l : t < X.n r) : let a := X.itm r t; let b := Y.itm r' t
    a.1.sp = b.1.sp ∧ NR X Y A a.1.nt b.1.nt ∧ RK X Y A a.1.th b.1.th ∧ a.2.2.2.2 = b.2.2.2.2 ∧ RK X Y A a.2.2.1 b.2.2.1 ∧
    (A.prs r r' → Lv X Y A 3 r r' → RK X Y A a.2.1 b.2.1) := by
  obtain ⟨_, g, _, _, k⟩ := h.g.op _ _ f; obtain ⟨s, a, _⟩ := k t l
  have c : t < X.c r * X.C := by
    rcases Nat.eq_zero_or_pos X.C with e | e
    · have := h.wx.pos r (op_run h f).1; simp [LeakWd.c, e] at this
    · have := Nat.div_add_mod (X.n r + X.C - 1) X.C; have := Nat.mod_lt (X.n r + X.C - 1) e; unfold LeakWd.c; rw [Nat.mul_comm]; omega
  refine ⟨s, nr_nt h a, rk_cw h f (q := .th t) l (by simp) (by simp), by simp only [LeakWd.itm, s, g], ?_, fun p v => ?_⟩ <;>
    simp only [LeakWd.itm, ← s] <;> split <;> rename_i e
  · exact rkn _ _
  · exact rk_cw h f (q := .s t) ⟨l, by simpa using e⟩ (by simp) (by simp)
  · exact rk_M (.ky (v t ⟨l, e⟩))
  · exact rk_cw h f (q := .bo t) ⟨c, fun x => e x.2⟩ (by simp) ⟨fun _ => p, by simp⟩
theorem rk_gr (o : X.rs r = some r) : RK X Y A (X.gr r) (Y.gr r') := by
  obtain ⟨_, g, _, c, a⟩ := h.g.op _ _ f
  have p := h.wx.gr r o; have q := h.wy.gr r' (ok_symm (q := .tr) h.wx h.g f o)
  rw [← g] at q; cases e : X.gnd r <;> simp only [e] at p q
  · rw [p, q, c]; exact rkH _ (.cons (rel_num _) .nil)
  · rw [p.2, q.2]; exact (bk_cm h (a _ p.1).2.1 rfl rfl rfl rfl (h.g.nt _ _ (a _ p.1).2.1).2.1).rel
theorem op_hf : X.hf r = Y.hf r' :=
  Bool.eq_iff_iff.2 ⟨fun k => (h.g'.fe _ _ (op_fe h f k)).2.1, fun k => (h.g.fe _ _ (op_fe h.symm f k)).2.1⟩
theorem op_cap (k : X.hf r = true) : (X.pl r).cap = (Y.pl r').cap ∧ X.kc r = Y.kc r' :=
  (nt_fee h ((h.g.op _ _ f).1 k) (h.wx.chg r (op_run h f).1) (op_fe h f k)).2.imp id fun z => z ⟨_, _, op_lk h f (h.wx.pos r (op_run h f).1)⟩
theorem fe_rel : X.feo r = none ∧ Y.feo r' = none ∨ ∃ a b, X.feo r = some a ∧ Y.feo r' = some b ∧ RK X Y A a.1 b.1 ∧ RK X Y A a.2.1 b.2.1 ∧ a.2.2 = b.2.2 := by
  simp only [LeakWd.feo, ← op_hf h f]; cases k : X.hf r
  · exact .inl ⟨rfl, rfl⟩
  have a := (h.g.op _ _ f).1 k
  have s := h.wx.chg r (op_run h f).1; have s' := h.wy.chg r' (op_run h f).2
  obtain ⟨_, q, p, _⟩ := nt_rel h a; obtain ⟨c, v⟩ := op_cap h f k
  rw [(h.wx.hon _ (by simp [s])).2, (h.wy.hon _ (by simp [s'])).2] at q
  simp only [LeakWd.rcmN, s, s'] at q
  exact .inr ⟨_, _, rfl, rfl, p, q, by simp only [LeakWd.fe, c, v]⟩
theorem op_ru : X.run_ r = Y.run_ r' := by
  obtain ⟨_, g, _, _, k⟩ := h.g.op _ _ f
  refine run_eq h.g.C (n_eq h.g f) g ?_ fun t l => ⟨(k t l).1, (h.g.nt _ _ (k t l).2.1).2.1⟩
  rcases fe_rel h f with ⟨a, b⟩ | ⟨_, _, a, b, _, _, c⟩ <;> simp [*]
omit f in
/-- the opening of a cell, as handed to the next party -/
theorem dr_lk {x1 s ow s' ow' j j'} (k : A.lk r j r' j') (e : X.run_ r s ow j = Y.run_ r' s' ow' j') :
    DR (RK X Y A) (dLink (X.lk r x1 s ow j)) (dLink (Y.lk r' x1 s' ow' j')) := by
  obtain ⟨c, ro, _, sl⟩ := h.g.lk _ _ _ _ k; have sl' := (h.g'.lk _ _ _ _ k).2.2.2
  have q := h.g.cl _ _ _ _ c; have q' := h.g'.cl _ _ _ _ c
  simp only [dLink, LeakWd.lk, LeakWd.bw, e, LeakWd.slots, List.map_map, ← h.g.C] at sl' ⊢
  refine dr_list (.cons (dr_ws (.cons (rk_M (.rk k)) (.cons (rkH _ (all2_snoc (all2_map fun i m => ?_) ?_)) (.cons (rk_rho h ro) .nil))))
    (.cons (dr_dn _) (.cons (.n _) .nil)))
  · have m := List.mem_range.1 m
    simp only [LeakWd.aw, Function.comp]; split
    · rename_i s; rw [if_pos (h.g'.am _ _ _ _ (sl i m s)).2]; exact rk_M (.a (sl i m s))
    · rename_i s; rw [if_neg fun s' => s (h.g.am _ _ _ _ (sl' i m s')).2]; exact rkn _ _
  · split
    · rename_i s; have := q.2.2 s; rw [if_pos ⟨this.2, (h.g'.fe _ _ this.1).2.1⟩]; exact rk_M (.aF ⟨this.1, _, _, k⟩)
    · rename_i s; rw [if_neg fun s' => s ⟨(q'.2.2 s').2, (h.g.fe _ _ (q'.2.2 s').1).2.1⟩]; exact rkn _ _
theorem dr_link {x1 s ow j} (l : j < X.c r) : DR (RK X Y A) (dLink (X.lk r x1 s ow j)) (dLink (Y.lk r' x1 s ow j)) :=
  dr_lk h (op_lk h f l) (by rw [op_ru h f])
theorem dr_cell (p : A.prs r r') (v : Lv X Y A 3 r r') {x1 s ow j} (l : j < X.c r) :
    DR (RK X Y A) (dCell (X.cellOf r x1 s ow j)) (dCell (Y.cellOf r' x1 s ow j)) := by
  obtain ⟨n, c, sl, ix⟩ := op_n h f; have ru := op_ru h f
  simp only [dCell, LeakWd.cellOf, ← c, ← sl, ← ix, ← ru]
  refine dr_list (.cons (dr_map fun t m => ?_) (.cons (dr_ws (all2_map fun t m => ?_)) (.cons (dr_ws (.cons
    (rk_cw h f (q := .z j) l (by simp) (by simp)) (.cons (op_rk h f) .nil))) (.cons (dr_dn _) (.cons (.n _) (.cons ?_ .nil))))))
  · obtain ⟨a, b, c, _⟩ := itm_rel h f (idx_lt m)
    unfold dAct; rw [a]; exact dr_list (.cons (.n _) (.cons (dr_note b) (.cons (.w c) (.cons .nil .nil))))
  · simp only [LeakWd.bl, ← n]; split
    · exact (itm_rel h f ‹_›).2.2.2.2.2 p v
    · exact rk_cw h f (q := .bo t) ⟨slot_lt l m, fun x => absurd x.1 ‹_›⟩ (by simp) ⟨fun _ => p, by simp⟩
  · split
    · rcases fe_rel h f with ⟨a, b⟩ | ⟨_, _, a, b, f1, f2, f3⟩ <;> rw [a, b]
      · exact .nil
      simp only [Option.toList, dl, List.map, f3]; exact .cons (dr_list (.cons (.w f1) (.cons (.w f2) (.cons (.n _) (.cons (.n _) .nil))))) .nil
    · exact .nil
theorem dr_vw (v : Lv X Y A 2 r r') {P x1 s ow nw cu pv pv' e j} (l : j < X.c r) (hv : DR (RK X Y A) (dLink pv) (dLink pv'))
    (su : X.clr r j cu = true → X.rs r = some r) (ox : ∀ t, X.sp r t → (X.acc r t).1 = X.own r) (oy : ∀ t, Y.sp r' t → (Y.acc r' t).1 = Y.own r') :
    DR (RK X Y A) (dVW (X.vw (nrow P) r x1 s ow nw cu pv e j)) (dVW (Y.vw (nrow P) r' x1 s ow nw cu pv' e j)) := by
  obtain ⟨n, c, sl, ix⟩ := op_n h f
  have z := rkn (X := X) (Y := Y) (A := A) 0 0
  have an : Y.clr r' j cu = X.clr r j cu := by
    simp only [LeakWd.clr, ← ix]; congr 1; rw [Bool.eq_iff_iff]; simp only [List.any_eq_true]
    exact exists_congr fun t => and_congr_right fun m => by rw [(itm_rel h f (idx_lt m)).2.2.2.1]
  have fs : let a := (if j + 1 = X.c r then X.feo r else none).getD (n2 0 0, n2 0 0, 0, 0); let b := (if j + 1 = X.c r then Y.feo r' else none).getD (n2 0 0, n2 0 0, 0, 0)
      RK X Y A a.1 b.1 ∧ RK X Y A a.2.1 b.2.1 ∧ a.2.2 = b.2.2 := by
    split
    · rcases fe_rel h f with ⟨a, b⟩ | ⟨_, _, a, b, k⟩ <;> rw [a, b]
      · exact ⟨z, z, rfl⟩
      · exact k
    · exact ⟨z, z, rfl⟩
  simp only [dVW, LeakWd.vw, ← c, ← sl, an, ← fs.2.2, ← (h.g.op _ _ f).2.2.1.2.2.1]
  refine dr_list (.cons (dr_ws (.cons z (.cons z (.cons z (.cons (rkH _ (.cons (rk_cw h f (q := .z j) l (by simp) (by simp)) (.cons (rel_num _) .nil)))
    (.cons (op_rk h f) (.cons ?_ (.cons ?_ (.cons (rkH _ (.cons fs.2.1 (.cons fs.1 .nil))) .nil)))))))))
    (.cons (.n _) (.cons (.n _) (.cons (dr_dn _) (.cons (dr_map fun t m => ?_) (.cons ?_ (.cons .nil .nil)))))))
  · split; exact rk_cw h f (q := .tr) (su ‹_›) (by simp) (by simp); exact z
  · split; exact rk_gr h f (su ‹_›); exact z
  rotate_left
  · split; exact hv; exact dr_link h f (by omega)
  · have k := rk_hdl h f (slot_lt l m)
    simp only [LeakWd.posOf, ← n]; split
    · rename_i l; obtain ⟨a, b, c, d, e, _⟩ := itm_rel h f l
      rw [← a, ← d, ← b.1]
      refine dr_list (.cons (.n _) (.cons (.n _) (.cons (.n _) (.cons (.n _) (.cons (dr_ws (.cons k (.cons ?_ (.cons c (.cons ?_ (.cons ?_ .nil))))))
        (.cons .nil (.cons (dr_nrow P) .nil))))))) <;> dsimp only <;> split
      · rename_i q; have q : X.sp r t := ⟨l, q⟩; have q' := (sp_iff h.g f).1 q
        simp only [LeakWd.itm, q.2, q'.2, if_true, ← ox t q, ← oy t q']; exact rk_M (.ky (v t q))
      · exact e
      · exact b.2.2.1
      · exact rkH _ (.cons b.2.2.2 (.cons b.2.1 .nil))
      · exact b.2.2.2
      · exact z
    · exact dr_list (.cons (.n _) (.cons (.n _) (.cons (.n _) (.cons (.n _) (.cons (dr_ws (.cons k (.cons z (.cons z (.cons z (.cons z .nil))))))
        (.cons .nil (.cons (dr_nrow P) .nil)))))))
/-- a prover computes every form of the plan -/
theorem br_job (v : Lv X Y A 2 r r') {e fe hd hd'} (c : HR X Y A hd hd') (wx : (X.cf r fe).v = (X.pl r).cap - fe) (wy : (Y.cf r' fe).v = (Y.pl r').cap - fe) :
    BR X Y A (X.bodyOf r hd e fe) (Y.bodyOf r' hd' e fe) := by
  have u := (op_run h f).1; have u' := (op_run h f).2
  obtain ⟨a, _, _, _, k⟩ := h.g.op _ _ f
  have p := h.wx.cf r fe; have p' := h.wy.cf r' fe
  refine ⟨c, rfl, rfl, ?_, ?_⟩ <;> simp only [LeakWd.bodyOf, LeakWd.prs, LeakWd.cmF, ← (op_n h f).1, ← op_hf h f]
  · split <;> rename_i hf
    · exact (bk_cm h (a hf) p.symm (h.wx.srcF _ r (h.wx.scF r fe u hf).2 (p ▸ h.wx.chg r u)).2.2.1.symm p'.symm
        (h.wy.srcF _ r' (h.wy.scF r' fe u' (op_hf h f ▸ hf)).2 (p' ▸ h.wy.chg r' u')).2.2.1.symm (by rw [wx, wy, (op_cap h f hf).1])).rel
    · exact rkn _ _
  refine all2_map fun t m => ?_
  have l := List.mem_range.1 m; obtain ⟨s, a, _⟩ := k t l
  simp only [LeakWd.g0, LeakWd.g1, ← s]; split <;> rename_i e
  · obtain ⟨p1, p2, _⟩ := nt_rel h a
    have nf : ∀ e, RK X Y A (X.val (X.nfN (X.at_ r t).n e)) (Y.val (Y.nfN (Y.at_ r' t).n e)) := fun _ =>
      rkH _ (.cons (rkH _ (.cons (rk_M (.ky (v t ⟨l, e⟩))) (.cons (rk_M (.ky (lv1 h f t ⟨l, e⟩))) (.cons p2 (.cons p1 .nil))))) (.cons (rkn _ _) (.cons (rkn _ _) .nil)))
    exact ⟨nf _, nf _⟩
  · exact ⟨(bk_cm h a rfl rfl rfl rfl (h.g.nt _ _ a).2.1).rel, (bk_pad h f ⟨l, by simpa using e⟩).rel⟩
end LedgerRules.Priv.PlanLayout

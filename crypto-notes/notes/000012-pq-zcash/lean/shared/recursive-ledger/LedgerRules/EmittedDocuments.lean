import LedgerRules.DeviceRequestForm
/-! The documents that the recursive design emits for two laid plans. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
variable {P : Par} {lt lt' : Term → Term → Bool} {X Y : LeakWd} {A : Al} {r r' : Nat} {x1 s : U} {ow : Bool}
  {p p' : Plan Term} {Hs : Hist}
def jobD (lt : Term → Term → Bool) : Stp Term → Doc Term := fun | .own (.v x) (.v _ w) => dJob (symOps lt) x w | _ => .nil
theorem core_job (low ks ch sg fee d) : ((core (symOps lt) P Hs low).job ks ch p sg fee d).1 =
    dl (jobD lt) (((prove (symOps lt) P Hs (arch (symOps lt) P Hs ch) (fun j => (ks (0, j)).nk) p [] fee (ch.length - d)).map (·.2)).getD []) := by
  refine congrArg (dl · _) (funext fun s => ?_)
  rcases s with ⟨_ | _ | _, _ | _ | _⟩ | _ <;> rfl
theorem all2_app {R : α → β → Prop} {a b c d} (h : All2 R a b) (k : All2 R c d) : All2 R (a ++ c) (b ++ d) := by
  induction h with | nil => exact k | cons p _ ih => exact .cons p ih
theorem all2_flat {R : β → γ → Prop} {f : α → List β} {g : α → List γ} : ∀ {l : List α}, (∀ x ∈ l, All2 R (f x) (g x)) → All2 R (l.flatMap f) (l.flatMap g)
  | [], _ => .nil | _ :: _, h => all2_app (h _ (by simp)) (all2_flat fun x m => h x (by simp [m]))
/-- the run is the whole bundle -/
structure Solo (P : Par) (lt) (X : LeakWd) (r : Nat) (p : Plan Term) : Prop where
  own : Own P lt p
  lo : p.q.lo = 0
  n : p.q.hd.n = uu (X.n r)
theorem solo_at (hP : P.Ok) (w : X.WF) (h : Laid P lt X r x1 s ow p) (o : Solo P lt X r p) : X.At r p := fun j l => by
  rw [(own_eq hP (w.loc r) h o.own).1, o.lo]; simp [l]
abbrev NfOk (Hs : Hist) : Prop := ∀ lt k j, Hs.Nf (val (symOps lt)) k j = H DomainTagNumber.nf [k, n2 0 0, n2 j 0]
/-- Prove: the pack is the body in closed form under the anchor; the job is the stripped witnesses. -/
theorem prove_eq (hP : P.Ok) (w : X.WF) (h : Laid P lt X r x1 s ow p) (o : Solo P lt X r p) (hN : NfOk Hs)
    (u : X.run r) {an find hist live sig f k st}
    (e : proveWith (symOps lt) P Hs an find hist live (keyT (X.own r) 2) p sig f = some (k, st)) : let b := X.bodyOf r p.q.hd (P.x an.n) f
    k = [(b, an.n, an.word (symOps lt) P)] ∧ st.map (jobD lt) = (List.range (X.c r)).flatMap fun j =>
      [.cons (dFact (.v { b.vpub (symOps lt) P (an.word (symOps lt) P) j with anc := n2 0 0 }))
        (dVW (X.vw (nrow P) r x1 s ow p.nw (cu0 lt p) p.prev (uu (P.x an.n)) j)), .nil] := by
  simp only [proveWith, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨ws, e, _, _, _, _, rfl, rfl⟩ := e
  have n : p.q.hd.n.toNat = X.n r := by have := h.n; rw [o.n]; simp only [uu, UInt64.toNat_ofNat']; omega
  have b := body_eq hP w h (hN lt) u (solo_at hP w h o) (f := f) (k := p.q.hd.n.toNat) e ⟨Nat.le_refl _, .inl n⟩
  have b : p.body (symOps lt) P Hs (P.x an.n) f ws = X.bodyOf r p.q.hd (P.x an.n) f := by rw [← b]; simp only [Plan.body, List.take_take, Nat.min_self]
  rw [b]
  refine ⟨rfl, ?_⟩
  have z : ws.zipIdx.map (fun y => (strip y.1.1, y.2)) = (List.range (X.c r)).map fun j => (X.vw (nrow P) r x1 s ow p.nw (cu0 lt p) p.prev (uu (P.x an.n)) j, j) := by
    have q := wits_eq hP w h e
    have l : ws.length = X.c r := by simpa using congrArg List.length q
    apply List.ext_getElem
    · simp [l]
    · intro i a b
      have := List.getElem_of_eq q (i := i) (by simpa using a)
      simp at this ⊢; exact this
  have := congrArg (List.flatMap fun y : VWit Term U Bool × Nat => [Doc.cons (dFact (.v { (X.bodyOf r p.q.hd (P.x an.n) f).vpub (symOps lt) P
    (an.word (symOps lt) P) y.2 with anc := n2 0 0 })) (dVW y.1), .nil]) z
  simp only [List.flatMap_map] at this
  rw [← this, List.map_flatMap]; rfl
/-- heads of two whole bundles whose cells are shown at equal places (masks and windows may differ) -/
theorem hr_solo {y1 s' ow'} (hP : P.Ok) (h : Hy X Y A) (a : Laid P lt X r x1 s ow p) (b : Laid P lt' Y r' y1 s' ow' p') (o : Solo P lt X r p)
    (o' : Solo P lt' Y r' p') (n : X.n r = Y.n r') (cl : ∀ j, j < X.c r → A.cl r j r' j) (v : p.q.hd.vbal = p'.q.hd.vbal)
    (c : p.q.hd.coin = p'.q.hd.coin) : HR X Y A p.q.hd p'.q.hd :=
  ⟨by rw [o.n, o'.n, n], v, c, by rw [(own_eq hP (h.wx.loc r) a o.own).1, (own_eq hP (h.wy.loc r') b o'.own).1]; exact rk_As h n cl⟩
/-- send, block: a released form -/
theorem real_form {y1 s' ow'} (hP : P.Ok) (h : Hy X Y A) (a : Laid P lt X r x1 s ow p) (b : Laid P lt' Y r' y1 s' ow' p') (o : Solo P lt X r p)
    (o' : Solo P lt' Y r' p') (hN : NfOk Hs) {an an' find find' hist hist' live live' sig sig' f k k' st st'}
    (e : proveWith (symOps lt) P Hs an find hist live (keyT (X.own r) 2) p sig f = some (k, st))
    (e' : proveWith (symOps lt') P Hs an' find' hist' live' (keyT (Y.own r') 2) p' sig' f = some (k', st')) (x : P.x an.n = P.x an'.n)
    (g : Frm X Y A r r' (P.x an.n) f) (u : X.run r) (u' : Y.run r')
    (hr : HR X Y A p.q.hd p'.q.hd) (c : CR X Y A p.q.hd p'.q.hd) :
    ∃ t t', k.map (·.1) = [t] ∧ k'.map (·.1) = [t'] ∧ BR X Y A t t' ∧ DR (RK X Y A) (dBody t) (dBody t') := by
  rw [(prove_eq hP h.wx a o hN u e).1, (prove_eq hP h.wy b o' hN u' e').1, ← x]
  exact ⟨_, _, rfl, rfl, br_frm h g hr, dr_body (br_frm h g hr) c⟩
variable (hP : P.Ok) (h : Hy X Y A) (a : Laid P lt X r x1 s ow p) (b : Laid P lt' Y r' x1 s ow p') (hr : HR X Y A p.q.hd p'.q.hd)
include hP h a b hr
/-- press: what a device is shown -/
theorem real_sreq (g : A.prs r r') (l3 : Lv X Y A 3 r r') (lo : p.q.lo = p'.q.lo) (c : CR X Y A p.q.hd p'.q.hd) :
    DR (RK X Y A) (dSReq p.q) (dSReq p'.q) := by
  have f := (h.g.prs _ _ g).1
  obtain ⟨e1, _, _, _, _, e6, e7, _⟩ := laid_eq hP (h.wx.loc r) a; obtain ⟨f1, _, _, _, _, f6, f7, _⟩ := laid_eq hP (h.wy.loc r') b
  simp only [dSReq, e1, e6, e7, f1, f6, f7, lo, ← (op_n h f).2.1]
  refine dr_list (.cons (dr_hd hr c) (.cons (.n _) (.cons ?_ (.cons (dr_map fun j m => dr_cell h f g l3 (List.mem_range.1 m)) (.cons .nil .nil)))))
  simp only [LeakWd.tau, ← (h.g.prs _ _ g).2]; split
  · exact dr_ws (.cons (rk_M (.tau g ‹_›)) .nil)
  · exact .nil
theorem real_msg (f : A.op r r') (lo : p.q.lo = p'.q.lo) (c : CR X Y A p.q.hd p'.q.hd) : RK X Y A (p.q.msg (symOps lt) P) (p'.q.msg (symOps lt') P) := by
  simp only [SReq.msg, msgOf, u, hP.on, (laid_eq hP (h.wx.loc r) a).2.2.2.1, (laid_eq hP (h.wy.loc r') b).2.2.2.1, lo, (op_n h f).2.1]
  exact rkH _ (.cons (rk_m hP hr c) (.cons (rel_num _) .nil))
theorem real_au (g : A.prs r r') (ac : X.tf r = false → A.ac (X.own r) (Y.own r')) : RK X Y A p.au p'.au := by
  rw [(laid_eq hP (h.wx.loc r) a).2.1, (laid_eq hP (h.wy.loc r') b).2.1, h.wx.au, h.wy.au, ← (h.g.prs _ _ g).2]; split
  · exact rk_M (.tau g ‹_›)
  · exact rk_M (.ac (ac (Bool.eq_false_iff.2 ‹_›)))
/-- Reveal plan; it shows the key index of each spend -/
theorem real_plan (pf : A.pf r r') (l3 : Lv X Y A 3 r r') (ac : X.tf r = false → A.ac (X.own r) (Y.own r')) (lo : p.q.lo = p'.q.lo)
    (c : CR X Y A p.q.hd p'.q.hd) (js : ∀ t, X.sp r t → (X.acc r t).2 = (Y.acc r' t).2) (nw : p.nw = p'.nw)
    (o : DR (RK X Y A) (dDraft p.dr) (dDraft p'.dr)) (pv : DR (RK X Y A) (dLink p.prev) (dLink p'.prev)) : DR (RK X Y A) (dPlan p) (dPlan p') := by
  have g := h.g.pf _ _ pf; have f := (h.g.prs _ _ g).1
  obtain ⟨_, cc, _, ix⟩ := op_n h f
  obtain ⟨_, _, e3, _, _, _, _, e8⟩ := laid_eq hP (h.wx.loc r) a; obtain ⟨_, _, f3, _, _, _, _, f8⟩ := laid_eq hP (h.wy.loc r') b
  simp only [dPlan, e3, f3, e8, f8, nw, ← cc, ← ix]
  refine dr_list (.cons o (.cons (real_sreq hP h a b hr g l3 lo c) (.cons (dr_ws (.cons (real_au hP h a b hr g ac) (.cons
    (rk_cw h f (q := .tm) trivial (by simp) ⟨by simp, fun _ => pf⟩) .nil))) (.cons (dr_map fun j _ => dr_map fun t m => ?_) (.cons pv (.cons (.n _) .nil))))))
  obtain ⟨k, _, _, d, e, _⟩ := itm_rel h f (idx_lt m)
  have : (X.itm r t).2.2.2.1 = (Y.itm r' t).2.2.2.1 := by
    simp only [LeakWd.itm] at k ⊢; rw [← k]; split
    · exact js t ⟨idx_lt m, ‹_›⟩
    · rfl
  unfold dHX; rw [d, this]; exact dr_list (.cons (.w e) (.cons (.n _) (.cons (.n _) .nil)))
theorem real_prev (f : A.op r r') (o : Own P lt p) (o' : Own P lt' p') : DR (RK X Y A) (dLink p.prev) (dLink p'.prev) := by
  have := (c_pos hP a).1
  rw [(own_eq hP (h.wx.loc r) a o).2, (own_eq hP (h.wy.loc r') b o').2, ← (op_n h f).2.1]; exact dr_link h f (by omega)
/-- job: what a prover is given -/
theorem real_job (o : Solo P lt X r p) (o' : Solo P lt' Y r' p') (hN : NfOk Hs) {an an' find find' hist hist' live live' sig sig' f k k' st st'}
    (e : proveWith (symOps lt) P Hs an find hist live (keyT (X.own r) 2) p sig f = some (k, st))
    (e' : proveWith (symOps lt') P Hs an' find' hist' live' (keyT (Y.own r') 2) p' sig' f = some (k', st')) (x : P.x an.n = P.x an'.n)
    (g : A.op r r') (l2 : Lv X Y A 2 r r') (nw : p.nw = p'.nw) (cu : cu0 lt p = cu0 lt' p') :
    DR (RK X Y A) (dl (jobD lt) st) (dl (jobD lt') st') := by
  unfold dl
  rw [(prove_eq hP h.wx a o hN (op_run h g).1 e).2, (prove_eq hP h.wy b o' hN (op_run h g).2 e').2, ← (op_n h g).2.1, ← x, ← nw, ← cu]
  exact dr_list (all2_flat fun j m => .cons (.cons (dr_vpub (br_job h g l2 hr (a.w.2 _) (b.w.2 _)) j)
    (dr_vw h g l2 (List.mem_range.1 m) (real_prev hP h a b hr g o.own o'.own) (clr_sup hP h.wx a) (fun t q => (a.own t q).1) fun t q => (b.own t q).1)) (.cons .nil .nil))
end LedgerRules.Priv.PlanLayout

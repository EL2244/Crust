import LedgerRules.WorldAlignmentDefs
/-! Toward simK: symmetry, and what tests on the words of the allowed leakage force. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
def rmap (φ : ι → κ) : Rc ι → Rc κ
  | .v x => .v (φ x) | .num k => .num k | .adv i => .adv i | .nil => .nil
  | .cons a b => .cons (rmap φ a) (rmap φ b) | .h g a => .h g (rmap φ a)
theorem ev_map (φ : ι → κ) (f : κ → Term) (r : Rc ι) : (rmap φ r).ev f = r.ev (fun x => f (φ x)) := by
  induction r <;> simp [rmap, Rc.ev, *]
theorem nv_map (φ : ι → κ) {r : Rc ι} (h : r.nv) : (rmap φ r).nv := by cases r <;> simp [rmap, Rc.nv] at h ⊢
theorem uu_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : uu a = uu b) : a = b := by
  have := congrArg UInt64.toNat h; simp [uu, UInt64.toNat_ofNat'] at this; omega
@[simp] theorem VH (g xs) : AllowedLeakage.SymbolicName.H g xs = H g xs := rfl

theorem pkn_inj (X : LeakWd) {m d : Nt} (e : AllowedLeakage.SymbolicName.pkn m = AllowedLeakage.SymbolicName.pkn d) : m.key = d.key ∧ X.pkw m = X.pkw d := by
  unfold LeakWd.pkw
  rcases a : m.key with _ | ⟨p, j⟩ <;> rcases b : d.key with _ | ⟨q, i⟩ <;>
    simp [AllowedLeakage.SymbolicName.pkn, AllowedLeakage.SymbolicName.pk, AllowedLeakage.SymbolicName.ak, AllowedLeakage.SymbolicName.nk, a, b, H, Term.ofList, Int.natCast_inj] at e ⊢
  · rw [show m.hk = d.hk by omega]
  · simp [e]
variable {X Y : LeakWd} {A : Al}
structure Hy (X Y : LeakWd) (A : Al) : Prop where
  wx : X.WF
  wy : Y.WF
  g : Good X Y A
  g' : Good Y X A.symm
  E : SELeak X Y A
theorem n_eq (g : Good X Y A) {r r'} (h : A.op r r') : X.n r = Y.n r' := (g.op r r' h).2.2.1.2.1
theorem c_eq (g : Good X Y A) {r r'} (h : A.op r r') : X.c r = Y.c r' := by simp [LeakWd.c, g.C, n_eq g h]
theorem sp_iff (g : Good X Y A) {r r' t} (h : A.op r r') : X.sp r t ↔ Y.sp r' t := by
  simp only [LeakWd.sp, ← n_eq g h]; exact and_congr_right fun l => by rw [((g.op r r' h).2.2.2.2 t l).1]
theorem op_rho (w : X.WF) (g : Good X Y A) {r r'} (h : A.op r r') : RhoOK X Y A r r' :=
  (g.lk _ _ _ _ ((g.op r r' h).2.2.1.2.2.2 0 (w.pos r (g.op r r' h).2.2.1.1))).2.1
theorem ok_symm (w : X.WF) (g : Good X Y A) {r r' q} (h : A.op r r') (o : X.ok r q) : Y.ok r' q := by
  have n := n_eq g h; have c := c_eq g h
  cases q <;> simp only [LeakWd.ok, ← n, ← c, ← g.C, ← sp_iff g h] at o ⊢ <;> try exact o
  · exact ⟨o.1, by rw [← ((g.op r r' h).2.2.2.2 _ o.1).1]; exact o.2⟩
  · have := op_rho w g h; unfold RhoOK at this; rw [o] at this
    cases e : Y.rs r' <;> simp only [e] at this
    rw [(g.rh _ _ this).2 r' (.inr h)]
theorem M.symm (w : X.WF) (g : Good X Y A) {x y} (h : M X Y A x y) : M Y X A.symm y x := by
  cases h with
  | co f o a b => exact .co f (ok_symm w g f o) a b
  | oo f o => exact .oo f (ok_symm w g f o)
  | clW f a b => exact .clW f b a
  | rcm f a b => exact .rcm f b a
  | a f => exact .a f
  | A f => exact .A f
  | rk f => exact .rk f
  | th f => exact .th f
  | rho f => exact .rho f
  | aF f => exact .aF ⟨f.1, let ⟨j, j', k⟩ := f.2; ⟨j', j, k⟩⟩
  | g0 f => exact .g0 f
  | g1 f => exact .g1 f
  | cmF f => exact .cmF f
  | ls f => exact .ls f
  | ky f => exact .ky f
  | pa f => exact .pa f
  | ac f => exact .ac f
  | hk f => exact .hk f
  | ck f => exact .ck f
  | tau f a => exact .tau f ((g.prs _ _ f).2 ▸ a)
  | atm f => exact .atm f
theorem MLeak.symm {x y} (h : MLeak X Y A x y) : MLeak Y X A.symm y x := by
  cases h with
  | plnW f => exact .plnW f
  | feW f => exact .feW f
  | g0 f => exact .g0 f
  | g1 f => exact .g1 f
  | cmF f => exact .cmF f
  | ls f => exact .ls f
  | clW f => exact .clW f
  | rcm f => exact .rcm f
  | ky f => exact .ky f
  | pa f => exact .pa f
theorem Hy.symm (h : Hy X Y A) : Hy Y X A.symm := ⟨h.wy, h.wx, h.g', h.g, fun r s => by
  have := h.E (rmap (fun x => ⟨(x.1.2, x.1.1), x.2.symm⟩) r) (rmap (fun x => ⟨(x.1.2, x.1.1), x.2.symm⟩) s)
  simp only [ev_map] at this; exact this.symm⟩
def BK (X Y : LeakWd) (A : Al) : Term → Term → Prop := Blt (X.fr (fK X Y A)) (Y.fr (gK X Y A))
theorem BK.symm (w : X.WF) (g : Good X Y A) {t u} (b : BK X Y A t u) : BK Y X A.symm u t := by
  obtain ⟨r, n, a, b⟩ := b
  exact ⟨rmap (fun x => ⟨(x.1.2, x.1.1), x.2.symm w g⟩) r, nv_map _ n, by rw [ev_map]; exact b, by rw [ev_map]; exact a⟩
theorem rk_M {x y} (h : M X Y A x y) : RK X Y A (X.val x) (Y.val y) := ⟨.v ⟨(x, y), h⟩, rfl, rfl⟩

def RLeak (X Y : LeakWd) (A : Al) : Term → Term → Prop := Rel (fun x : Pairs (MLeak X Y A) => x.1.1) (fun x => x.1.2)
theorem rt {t u} (h : MLeak X Y A t u) : RLeak X Y A t u := ⟨.v ⟨(t, u), h⟩, rfl, rfl⟩
theorem rtH (g : Nat) {xs ys} (h : All2 (RLeak X Y A) xs ys) : RLeak X Y A (H g xs) (H g ys) := (blt_H g h).rel
theorem rtn (k : Int) : RLeak X Y A (.num k) (.num k) := rel_num k
variable (h : Hy X Y A)
include h
/-- A test that holds on the left holds on the right. -/
theorem tfun {t u u'} (a : RLeak X Y A t u) (b : RLeak X Y A t u') : u = u' := by
  obtain ⟨r, r1, rfl⟩ := a; obtain ⟨s, s1, rfl⟩ := b; exact (h.E r s).1 (r1.trans s1.symm)
theorem fe_fun {r r' r''} (a : A.fe r r') (b : A.fe r r'') : r' = r'' := by
  have := tfun h (rt (.feW a)) (rt (.feW b))
  simp [AllowedLeakage.SymbolicName.feW, AllowedLeakage.SymbolicName.clW] at this
  have p := h.wy.chg r' (h.g'.fe _ _ a).1; have q := h.wy.chg r'' (h.g'.fe _ _ b).1
  rw [this.2.2.1, q] at p; injection p with p; exact p.symm
theorem am_fun {r t r' t' s u} (a : A.am r t r' t') (b : A.am r t s u) : r' = s ∧ t' = u := by
  have := tfun h (rt (.plnW a)) (rt (.plnW b))
  have p := h.g'.am _ _ _ _ a; have q := h.g'.am _ _ _ _ b
  exact h.wy.desc _ _ _ _ p.1 q.1 p.2 q.2 this
theorem cl_fun {r t r' t' s u} (a : A.cl r t r' t') (b : A.cl r t s u) : r' = s ∧ t' = u := by
  have := am_fun h (h.g.cl _ _ _ _ a).2.1 (h.g.cl _ _ _ _ b).2.1
  exact ⟨this.1, Nat.eq_of_mul_eq_mul_right h.wx.C this.2⟩
theorem op_am {r r' t} (f : A.op r r') (l : t < X.n r) : A.am r t r' t := ((h.g.op _ _ f).2.2.2.2 t l).2.2.2
theorem op_lk {r r' j} (f : A.op r r') (l : j < X.c r) : A.lk r j r' j := (h.g.op _ _ f).2.2.1.2.2.2 j l
theorem op_fun {r r' s} (a : A.op r r') (b : A.op r s) : r' = s :=
  have l := h.wx.pos r (h.g.op _ _ a).2.2.1.1
  (cl_fun h (h.g.lk _ _ _ _ (op_lk h a l)).1 (h.g.lk _ _ _ _ (op_lk h b l)).1).1
theorem nt_cls {m m' d d'} (a : A.nt m m') (b : A.nt d d') (e : m.cls = d.cls) : m'.cls = d'.cls := by
  have p := rt (X := X) (Y := Y) (.clW a); have q := rt (X := X) (Y := Y) (.clW b)
  simp only [AllowedLeakage.SymbolicName.clW, e] at p q; simpa using tfun h p q
omit h in
theorem kyLeak_inj {l a b} (e : kyLeak l a = kyLeak l b) : a = b := by
  obtain ⟨p, j⟩ := a; obtain ⟨q, k⟩ := b
  unfold kyLeak at e; split at e <;> simp [AllowedLeakage.SymbolicName.pk, AllowedLeakage.SymbolicName.ak, AllowedLeakage.SymbolicName.nk, Int.natCast_inj] at e <;> simp [e]
theorem ky_fun {l a a' a''} (p : A.ky l a a') (q : A.ky l a a'') : a' = a'' := kyLeak_inj (tfun h (rt (.ky p)) (rt (.ky q)))
theorem rl_ky {p p'} (s : A.pa p p') (l j : Nat) : RLeak X Y A (kyLeak l (p, j)) (kyLeak l (p', j)) := by
  have k := fun g => rtH (X := X) (Y := Y) (A := A) g (.cons (rt (.pa s)) (.cons (rtn j) .nil))
  unfold kyLeak; split
  · exact rtH 3 (.cons (k 1) (.cons (k 2) .nil))
  · exact k 2
  · exact k 1
theorem pa_ky {l a a' p'} (s : A.pa a.1 p') (k : A.ky l a a') : a' = (p', a.2) := kyLeak_inj (tfun h (rt (.ky k)) (rl_ky h s l a.2))
theorem nt_adv {m m'} (a : A.nt m m') (s : X.src m.cls = .adv) : Y.src m'.cls = .adv ∧
    RK X Y A (X.psi m.cls) (Y.psi m'.cls) ∧ RK X Y A (X.rcm m.cls) (Y.rcm m'.cls) := by
  obtain ⟨d, d', b, e, _, p⟩ := h.g.adv m (h.g.nt _ _ a).1 s
  rw [← e, ← nt_cls h b a e]; exact p
theorem nt_rel {m m'} (a : A.nt m m') : RK X Y A (X.psi m.cls) (Y.psi m'.cls) ∧ RK X Y A (X.rcm m.cls) (Y.rcm m'.cls) ∧
    RK X Y A (X.pkw m) (Y.pkw m') ∧ RLeak X Y A (AllowedLeakage.SymbolicName.pkn m) (AllowedLeakage.SymbolicName.pkn m') := by
  have k : RK X Y A (X.pkw m) (Y.pkw m') ∧ RLeak X Y A (AllowedLeakage.SymbolicName.pkn m) (AllowedLeakage.SymbolicName.pkn m') := by
    have := (h.g.nt _ _ a).2.2
    unfold LeakWd.pkw AllowedLeakage.SymbolicName.pkn; cases e : m.key <;> cases e' : m'.key <;> simp only [e, e'] at this ⊢
    · exact ⟨this.2, this.1 ▸ rtH 3 (.cons ⟨.adv (2 * m.hk), rfl, rfl⟩ (.cons ⟨.adv 1, rfl, rfl⟩ .nil))⟩
    · exact ⟨rk_M (.ky this), rt (.ky this)⟩
  by_cases s : X.src m.cls = .adv
  · exact ⟨(nt_adv h a s).2.1, (nt_adv h a s).2.2, k⟩
  · have s' : Y.src m'.cls ≠ .adv := fun e => s (nt_adv h.symm a e).1
    rw [(h.wx.hon _ s).1, (h.wx.hon _ s).2, (h.wy.hon _ s').1, (h.wy.hon _ s').2]
    exact ⟨rk_M (.clW a s s'), rk_M (.rcm a s s'), k⟩
/-- the commitment of any note of an opened class is recomputed -/
theorem rl_cm {d d' m : Nt} (a : A.nt d d') (c : d.cls = m.cls) (k : AllowedLeakage.SymbolicName.pkn d = AllowedLeakage.SymbolicName.pkn m) (g : d.grp = m.grp) :
    RLeak X Y A (AllowedLeakage.SymbolicName.cm m) (H 4 [.num m.v, AllowedLeakage.SymbolicName.pkn d', AllowedLeakage.SymbolicName.clW d', AllowedLeakage.SymbolicName.rcm d']) := by
  have := rtH 4 (.cons (rtn m.v) (.cons (nt_rel h a).2.2.2 (.cons (rt (.clW a)) (.cons (rt (.rcm a)) .nil))))
  simpa [AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.rcm, AllowedLeakage.SymbolicName.clW, c, k, g] using this
theorem nt_out {m m' r r' t t'} (a : A.nt m m') (s : X.src m.cls = .out r t) (f : (∃ e, A.pr r t r' t' e) ∨ (A.op r r' ∧ t' = t)) :
    Y.src m'.cls = .out r' t' ∧ (Y.at_ r' t').spend = false := by
  obtain ⟨_, ⟨l, o⟩, c, k, g⟩ := h.wx.srcO m r t (h.g.nt _ _ a).1 s
  have l' := h.g'.am r' t' r t (f.elim (fun ⟨_, f⟩ => (h.g.pr _ _ _ _ _ f).1) fun f => by rw [f.2]; exact op_am h f.1 l)
  suffices q : (Y.at_ r' t').spend = false ∧ m'.cls = (Y.at_ r' t').n.cls from ⟨q.2 ▸ h.wy.out r' t' l'.1 l'.2 q.1, q.1⟩
  rcases f with ⟨e, f⟩ | ⟨f, rfl⟩
  · have p := rt (X := X) (Y := Y) (.g0 f)
    simp only [LeakWd.h0, o] at p
    have := tfun h p (rl_cm h a c k g)
    cases q : (Y.at_ r' t').spend <;> simp [q, AllowedLeakage.SymbolicName.nf, AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.clW] at this
    exact ⟨rfl, this.2.2.1.symm⟩
  · have := (h.g.op _ _ f).2.2.2.2 _ l
    exact ⟨this.1 ▸ o, nt_cls h a this.2.1 c⟩
theorem nt_fee {m m' r r'} (a : A.nt m m') (s : X.src m.cls = .fee r) (f : A.fe r r') :
    Y.src m'.cls = .fee r' ∧ (X.pl r).cap = (Y.pl r').cap ∧ ((∃ j j', A.lk r j r' j') → X.kc r = Y.kc r') := by
  obtain ⟨ru, c, k, g, _⟩ := h.wx.srcF m r (h.g.nt _ _ a).1 s
  have p := rtH 6 (.cons (rtn (X.pl r).cap) (.cons (nt_rel h a).2.2.2 (.cons (rt (.clW a)) (.cons (rt (.rcm a)) .nil))))
  have q := rt (X := X) (Y := Y) (.feW f)
  simp only [AllowedLeakage.SymbolicName.feW, AllowedLeakage.SymbolicName.clW, AllowedLeakage.SymbolicName.rcm, VH, c, k, g] at p q
  have := tfun h p q
  simp [Int.natCast_inj] at this
  exact ⟨this.2.2.1 ▸ h.wy.chg r' (h.g'.fe _ _ f).1, this.1, (h.g.fe _ _ f).2.2 ⟨m, m', a, c⟩ this.1⟩
theorem op_fe {r r'} (f : A.op r r') (k : X.hf r = true) : A.fe r r' := by
  have := h.wx.pos r (h.g.op _ _ f).2.2.1.1
  exact ((h.g.cl _ _ _ _ (h.g.lk _ _ _ _ (op_lk h f (j := X.c r - 1) (by omega))).1).2.2 ⟨by omega, k⟩).1
theorem kf_op {r r'} (f : A.kf r r') : A.pf r r' ∧ A.prs r r' ∧ A.op r r' :=
  have a := (h.g.kf _ _ f).1; ⟨a, h.g.pf _ _ a, (h.g.prs _ _ (h.g.pf _ _ a)).1⟩
end LedgerRules.Priv.PlanLayout

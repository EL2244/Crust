import LedgerRules.RebuiltNames
/-! simK: if the words of the allowed leakage at aligned places are statically equivalent, so are the design's. All sizes. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
variable {X Y : LeakWd} {A : Al} (h : Hy X Y A)
include h
theorem g1_poolWd {r t r' t' e} (k : A.pr r t r' t' e) :
    PoolWd X (X.g1 r t e) (X.h1 r t e) ∧ PoolWd Y (Y.g1 r' t' e) (Y.h1 r' t' e) ∧ RLeak X Y A (X.h1 r t e) (Y.h1 r' t' e) :=
  have b := h.g.pr _ _ _ _ _ k; have p := h.g.am _ _ _ _ b.1; have q := h.g'.am _ _ _ _ b.1
  ⟨tg1 h.wx p.1 p.2 b.2, tg1 h.wy q.1 q.2 b.2, rt (.g1 k)⟩
/-- M with the pool words in one case -/
theorem M.tg {x y} (m : M X Y A x y) (c : x.cls = DomainTagNumber.cm ∨ x.cls = DomainTagNumber.nf) : ∃ u u', PoolWd X x u ∧ PoolWd Y y u' ∧ RLeak X Y A u u' := by
  cases m with
  | g0 k => have b := h.g.pr _ _ _ _ _ k; have p := h.g.am _ _ _ _ b.1; have q := h.g'.am _ _ _ _ b.1
            exact ⟨_, _, tg0 h.wx p.1 p.2 b.2, tg0 h.wy q.1 q.2 b.2, rt (.g0 k)⟩
  | g1 k => exact ⟨_, _, g1_poolWd h k⟩
  | cmF f => exact ⟨_, _, tgF h.wx (h.g.fe _ _ (h.g.ff _ _ _ f)).1 (h.g.fe _ _ (h.g.ff _ _ _ f)).2.1,
      tgF h.wy (h.g'.fe _ _ (h.g.ff _ _ _ f)).1 (h.g'.fe _ _ (h.g.ff _ _ _ f)).2.1, rt (.cmF f)⟩
  | ls f => have a := h.g.ls _ _ _ f; have b := h.g'.ls _ _ _ f
            exact ⟨_, _, .nf a.1 a.2.1 a.2.2, .nf b.1 b.2.1 b.2.2, rt (.ls f)⟩
  | _ => exfalso; revert c; (try simp only [LeakWd.psiN, LeakWd.rcmN, kyN]); (try split) <;> simp only [Ix.cls] <;> decide
/-- the psi of an opened change note is the last cell word on both sides -/
theorem last_psi {m m' r r' j'} (a : A.nt m m') (s : X.src m.cls = .fee r) (f : A.cl r (X.c r - 1) r' j') :
    Y.psiN (Y.src m'.cls) = .A r' (Y.ci r' (.z j')) := by
  have k := h.g.cl _ _ _ _ f; have := k.2.2 ⟨by omega, (h.wx.srcF m r (h.g.nt _ _ a).1 s).2.2.2.2⟩
  rw [(nt_fee h a s this.1).1]; simp only [LeakWd.psiN, ← this.2, Nat.add_sub_cancel]

theorem half_st {x y} (m : M X Y A x y) : BK X Y A (X.val x) (Y.val y) ∨ Closed X.toWd (fK X Y A) x := by
  have tg := fun c => let ⟨_, _, a, b, t⟩ := m.tg h c; poolWd_half h a b t
  have cA : ∀ {r j}, j < X.c r → (¬∃ r' j', A.lk r j r' j') → Closed X.toWd (fK X Y A) (.A r (X.ci r (.z j))) :=
    fun l o => ⟨hid_co' h (q := .z _) l (by simp) fun r' f => o ⟨r', _, op_lk h f l⟩, hid_rk h l fun r' j' f => o ⟨r', j', f⟩⟩
  cases m with
  | @a r t r' t' f =>
    have l := (h.g.am _ _ _ _ f).2
    by_cases o : ∃ s, A.op r s
    · obtain ⟨s, o⟩ := o; obtain ⟨rfl, rfl⟩ := am_fun h f (op_am h o l)
      have := (h.g.op _ _ o).2.2.2.2 _ l
      exact .inl (bk_a h f this.1 this.2.1 (rk_M (.co (q := .th _) o l (by simp) (by simp))))
    by_cases d : ∃ s u, A.cd r t s u
    · obtain ⟨s, u, d⟩ := d; have k := h.g.cd _ _ _ _ d; obtain ⟨rfl, rfl⟩ := am_fun h f k.1
      exact .inl (bk_a h f (k.2.1.trans (h.g'.cd _ _ _ _ d).2.1.symm) k.2.2 (rk_M (.th d)))
    · exact .inr (hid_co h (q := .th t) l (by rw [if_neg (by simp)]; exact fun s f => absurd ⟨s, f⟩ o)
        fun _ s u e f => d ⟨s, u, by injection e with e; exact e ▸ f⟩)
  | @A r j r' j' f =>
    by_cases o : ∃ s k, A.lk r j s k
    · obtain ⟨s, k, o⟩ := o; obtain ⟨rfl, rfl⟩ := cl_fun h f (h.g.lk _ _ _ _ o).1; exact .inl (bk_A h o)
    · exact .inr (cA (h.g.cl _ _ _ _ f).1 o)
  | @rk r j r' j' f =>
    have c := (h.g.lk _ _ _ _ f).1; have l := (h.g.cl _ _ _ _ c).1
    by_cases o : ∃ s, A.op r s
    · obtain ⟨s, o⟩ := o; obtain ⟨rfl, rfl⟩ := cl_fun h c (h.g.lk _ _ _ _ (op_lk h o l)).1; exact .inl (bk_rk h o l)
    · exact .inr (hid_co' h (q := .z _) l (by simp) fun s f => o ⟨s, f⟩)
  | @th r t r' t' f =>
    by_cases o : ∃ s, A.kf r s
    · obtain ⟨s, o⟩ := o; have m := (h.g.cd _ _ _ _ f).1; have l := (h.g.am _ _ _ _ m).2
      obtain ⟨rfl, rfl⟩ := am_fun h m (op_am h (kf_op h o).2.2 l); exact .inl (bk_co h o (q := .th _) l)
    · exact .inr (hid_ck fun s f => o ⟨s, f⟩)
  | ck => exact .inr trivial
  | @tau r r' f k =>
    by_cases p : A.pf r r'
    · exact .inl (bkH _ (.cons (rkH _ (.cons (rk_M (.co (q := .tm) (h.g.prs _ _ f).1 trivial (by simp) ⟨by simp, fun _ => p⟩)) .nil)) .nil))
    · exact .inr (hid_co h (q := .tm) trivial (by rw [if_neg (by simp)]; exact fun s g => .inr ⟨rfl, op_fun h (h.g.prs _ _ f).1 g ▸ p⟩) (by simp))
  | @rho r r' f =>
    have k := h.g.rh _ _ f
    by_cases o : ∃ s, A.op r s
    · obtain ⟨s, o⟩ := o; obtain rfl := k.2 s (.inr o); exact .inl (bk_rho h o k.1)
    · exact .inr (hid_co' h (q := .tr) k.1 (by simp) fun s f => o ⟨s, f⟩)
  | @aF r r' f =>
    obtain ⟨f, lk⟩ := f
    by_cases o : On A (X.pl r).chg.cls
    · obtain ⟨d, d', a, c⟩ := o
      have u := (h.g.fe _ _ f).1; have s : X.src d.cls = .fee r := c ▸ h.wx.chg r u
      obtain ⟨s', cap, v⟩ := nt_fee h a s f
      obtain ⟨_, q, p, _⟩ := nt_rel h a
      rw [(h.wx.hon _ (by simp [s])).2, (h.wy.hon _ (by simp [s'])).2] at q
      simp only [LeakWd.rcmN, s, s', Wd.val] at q
      rw [(pkn_inj X (h.wx.srcF d r (h.g.nt _ _ a).1 s).2.2.1).2, (pkn_inj Y (h.wy.srcF d' r' (h.g'.nt _ _ a).1 s').2.2.1).2] at p
      simp only [Wd.val, h.wx.fee, h.wy.fee, kT, cap, v lk]
      exact .inl (bkH _ (.cons (rkH _ (.cons q (.cons p .nil))) (.cons (rkn _ _) .nil)))
    · exact .inr (hid_co h (q := .rf) trivial (by rw [if_pos rfl]; exact ⟨(h.g.fe _ _ f).2.1, o⟩) (by simp))
  | g0 f => exact tg (by unfold LeakWd.g0; split <;> simp [LeakWd.cmN, LeakWd.nfN, Ix.cls])
  | g1 f => have := g1_poolWd h f; exact poolWd_half h this.1 this.2.1 this.2.2
  | cmF f => exact tg (.inl rfl)
  | ls f => exact tg (.inr rfl)
  | @co r r' q f k =>
    by_cases o : ∃ s, A.kf r s
    · obtain ⟨s, o⟩ := o; obtain rfl := op_fun h f (kf_op h o).2.2; exact .inl (bk_co h o k)
    · exact .inr (hid_ck fun s f => o ⟨s, f⟩)
  | pa => exact .inr trivial
  | atm => exact .inr trivial
  | @oo r r' t f o =>
    by_cases p : A.prs r r'
    · have b : RK X Y A (X.co r _) (Y.co r' _) := rk_M (.co f o (by simp) ⟨fun _ => p, by simp⟩)
      have e := (h.g.prs _ _ p).2; have a := h.wx.au r; have a' := h.wy.au r'
      cases k : X.tf r <;> simp only [← e, k, if_true, Bool.false_eq_true, if_false] at a a'
      · by_cases q : ∃ p', A.ac (X.own r) p'
        · obtain ⟨p', q⟩ := q
          simp only [Wd.val, a, a', (h.g.ac _ _ q).2.2 r r' p k rfl]
          exact .inl (bkH _ (.cons (rk_M (.ac q)) (.cons b .nil)))
        · refine .inr (.inr ?_); rw [a]
          exact closed_sec h.g.fresh (y := .au _) (hid_seed fun p' s => q ⟨p', h.g.pa _ _ s⟩) (hid_au fun p' s => q ⟨p', s⟩)
      · exact .inl (bkH _ (.cons (a ▸ a' ▸ rk_M (.tau p k)) (.cons b .nil)))
    · exact .inr (.inl (hid_co h o (by rw [if_neg (by simp)]; exact fun r'' g => .inl ⟨t, rfl, op_fun h f g ▸ p⟩) (by simp)))
  | @clW m m' a s s' =>
    cases q : X.src m.cls with
    | adv => exact absurd q s
    | out r t =>
      have k := (h.wx.srcO m r t (h.g.nt _ _ a).1 q).2.1
      by_cases o : ∃ r', A.op r r'
      · obtain ⟨r', f⟩ := o; rw [(nt_out h a q (.inr ⟨f, rfl⟩)).1]; exact .inl (bk_pad h f k)
      · exact .inr (hid_co' h k (by simp) fun r' f => o ⟨r', f⟩)
    | fee r =>
      have k : X.c r - 1 < X.c r := by have := h.wx.pos r (h.wx.srcF m r (h.g.nt _ _ a).1 q).1; omega
      by_cases o : ∃ r' j', A.lk r (X.c r - 1) r' j'
      · obtain ⟨r', j', f⟩ := o; rw [last_psi h a q (h.g.lk _ _ _ _ f).1]; exact .inl (bk_A h f)
      · exact .inr (cA k o)
  | @rcm m m' a s s' =>
    cases q : X.src m.cls with
    | adv => exact absurd q s
    | fee r =>
      by_cases o : ∃ s, A.kf r s
      · obtain ⟨r', o⟩ := o
        simp only [LeakWd.rcmN, q, (nt_fee h a q (op_fe h (kf_op h o).2.2 (h.wx.srcF m r (h.g.nt _ _ a).1 q).2.2.2.2)).1]
        exact .inl (bk_co h o (q := .rf) trivial)
      · simp only [LeakWd.rcmN, q]; exact .inr (hid_ck fun s f => o ⟨s, f⟩)
    | out r t =>
      by_cases o : ∃ x', A.atm (X.sd m.cls) x'
      · obtain ⟨x', o⟩ := o
        obtain ⟨rfl, r', t', q'⟩ := (h.g.sd m r t x' (h.g.nt _ _ a).1 q o).1 m' a
        simp only [LeakWd.rcmN, q, q']
        exact .inl (bkH _ (.cons (rk_M (.atm o)) (.cons (nt_rel h a).1 .nil)))
      · simp only [LeakWd.rcmN, q]
        exact .inr (hid_sec (y := .atom _ _) opq_coin (hid_atom fun x' f => o ⟨x', f⟩))
  | @ac p p' s =>
    by_cases o : ∃ p', A.pa p p'
    · obtain ⟨q, o⟩ := o; rw [(h.g.ac _ _ s).1 q (h.g.pa _ _ o)]; exact .inl (bk_au o)
    · exact .inr (hid_seed fun q f => o ⟨q, f⟩)
  | @hk p p' s =>
    by_cases o : ∃ p', A.pa p p'
    · obtain ⟨q, o⟩ := o; rw [(h.g.ac _ _ s).1 q (h.g.pa _ _ o)]; exact .inl (bk_key o _ _)
    · exact .inr (hid_seed fun q f => o ⟨q, f⟩)
  | @ky l a a' k =>
    obtain ⟨b, k1, _⟩ := h.g.ky _ _ _ k
    have c : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    by_cases o : ∃ p', A.pa a.1 p'
    · obtain ⟨p', s⟩ := o; rw [pa_ky h s k]
      rcases c with rfl | rfl | rfl | rfl
      · exact .inl (bkH _ (.cons (bk_o s _).rel (.cons (rkH _ (.cons (bk_key s _ _).rel .nil)) .nil)))
      · exact .inl (bk_o s _)
      · exact .inl (bk_key s _ _)
      · exact .inl (bk_key s _ _)
    have hs : Hid (fK X Y A) (.seed a.1) := hid_seed fun q f => o ⟨q, f⟩
    rcases c with rfl | rfl | rfl | rfl
    · by_cases n : Kn A a
      · obtain ⟨a'', _, e, q1, q2⟩ := kn_rel h n; rw [e a' k]
        exact .inl (bkH _ (.cons q2 (.cons (rkH _ (.cons q1 .nil)) .nil)))
      · exact .inr (nk_hid h n)
    · by_cases p : ∃ p', A.ac a.1 p'
      · by_cases q : ∃ b, A.ky 3 a b
        · obtain ⟨p', p⟩ := p; obtain ⟨b, q⟩ := q
          obtain rfl := ky_fun h k ((h.g.ky _ _ _ q).2.1 (by omega))
          obtain rfl := (h.g.ac _ _ p).2.1 a a' q rfl
          exact .inl (bkH _ (.cons (rk_M (.ac p)) (.cons (rk_M (.ky q)) .nil)))
        · exact .inr ⟨hs, .inr (hid_ky h (l := 3) (by omega) fun b f => q ⟨b, f⟩)⟩
      · exact .inr ⟨hs, .inl (hid_au fun b f => p ⟨b, f⟩)⟩
    · exact .inr hs
    · exact .inr hs

set_option maxHeartbeats 1600000 in
/-- A name of the left world has one partner. -/
theorem M_fun {x x' y y'} (m : M X Y A x y) (m' : M X Y A x' y') (e : x = x') : y = y' := by
  by_cases c : x.cls = DomainTagNumber.cm ∨ x.cls = DomainTagNumber.nf
  · obtain ⟨_, _, a, b, t⟩ := m.tg h c; obtain ⟨_, _, a', b', t'⟩ := m'.tg h (e ▸ c)
    exact (b.iff h.wy b').2 (tfun h t ((a.iff h.wx a').1 e ▸ t'))
  have pp : ∀ {d d' n n'}, A.nt d d' → A.nt n n' → X.src d.cls ≠ .adv → X.src n.cls ≠ .adv → X.psi d.cls = X.psi n.cls → d'.cls = n'.cls :=
    fun a b s s' e => nt_cls h a b (same_src h.wx (h.g.nt _ _ a).1 (h.g.nt _ _ b).1 s (psi_src h.wx (h.g.nt _ _ a).1 (h.g.nt _ _ b).1 s s' e)).1
  have gp : ∀ {r t r' t' e n n'}, A.pr r t r' t' e → A.nt n n' → X.g1 r t e = X.psiN (X.src n.cls) → Y.g1 r' t' e = Y.psiN (Y.src n'.cls) := by
    intro r t r' t' e n n' k a q
    have l := (h.g.am _ _ _ _ (h.g.pr _ _ _ _ _ k).1).2
    cases s : X.src n.cls <;> cases z : (X.at_ r t).spend <;> simp [s, z, LeakWd.g1, LeakWd.psiN, LeakWd.nfN] at q
    obtain ⟨rfl, q⟩ := q
    have := h.wx.ci _ (.s _) _ ⟨l, z⟩ (h.wx.srcO n _ _ (h.g.nt _ _ a).1 s).2.1 q; injection this with this; subst this
    have := nt_out h a s (.inl ⟨_, k⟩); simp [LeakWd.g1, LeakWd.psiN, this]
  have ap : ∀ {r j r' j' n n'}, A.cl r j r' j' → A.nt n n' → Ix.A r (X.ci r (.z j)) = X.psiN (X.src n.cls) →
      Ix.A r' (Y.ci r' (.z j')) = Y.psiN (Y.src n'.cls) := by
    intro r j r' j' n n' k a q
    have l := (h.g.cl _ _ _ _ k).1
    have : ∃ r1, X.src n.cls = .fee r1 := by cases s : X.src n.cls <;> simp [s, LeakWd.psiN] at q ⊢
    obtain ⟨r1, s⟩ := this; simp [s, LeakWd.psiN] at q; obtain ⟨rfl, q⟩ := q
    have := h.wx.ci _ (.z _) (.z _) l (show _ < _ by omega) q; injection this with this; subst this
    exact (last_psi h a s k).symm
  have tc : ∀ {r t r' t' s s' q}, A.cd r t r' t' → A.op s s' → X.ok s q → Ix.co r (X.ci r (.th t)) = .co s (X.ci s q) →
      Ix.co r' (Y.ci r' (.th t')) = .co s' (Y.ci s' q) := by
    intro r t r' t' s s' q d o k e
    have m := (h.g.cd _ _ _ _ d).1; have l := (h.g.am _ _ _ _ m).2
    injection e with e1 e2; subst e1; obtain rfl := h.wx.ci _ (.th _) _ l k e2
    obtain ⟨rfl, rfl⟩ := am_fun h m (op_am h o l); rfl
  have cr : ∀ {r q k}, X.ok r q → q ≠ .rf → Ix.co r (X.ci r q) ≠ X.rcmN k := by
    intro r q k o n e; unfold LeakWd.rcmN at e; split at e <;> simp at e
    obtain ⟨rfl, e⟩ := e; exact n (h.wx.ci _ _ .rf o trivial e)
  cases m <;> cases m' <;>
    first
    | (exfalso; apply c; (try unfold LeakWd.g0); (try split) <;> simp [LeakWd.cmN, LeakWd.nfN, Ix.cls]; done)
    | (exfalso; apply c; rw [e]; (try unfold LeakWd.g0); (try split) <;> simp [LeakWd.cmN, LeakWd.nfN, Ix.cls]; done)
    | exact gp ‹_› ‹_› e
    | exact (gp ‹_› ‹_› e.symm).symm
    | exact ap ‹_› ‹_› e
    | exact (ap ‹_› ‹_› e.symm).symm
    | exact tc ‹_› ‹_› ‹_› e
    | exact (tc ‹_› ‹_› ‹_› e.symm).symm
    | exact absurd e (cr (q := .th _) (h.g.am _ _ _ _ (h.g.cd _ _ _ _ ‹_›).1).2 (by simp))
    | exact absurd e.symm (cr (q := .th _) (h.g.am _ _ _ _ (h.g.cd _ _ _ _ ‹_›).1).2 (by simp))
    | exact absurd e (cr ‹_› ‹_›)
    | exact absurd e.symm (cr ‹_› ‹_›)
    | ((try simp only [LeakWd.g1, LeakWd.nfN, LeakWd.psiN, LeakWd.rcmN, kyN] at e); (try split at e) <;> (try split at e) <;> contradiction)
    | skip
  case neg.a.a f _ _ _ _ g =>
    injection e with e1 e2; subst e1
    have := h.wx.ci _ (.th _) (.th _) (h.g.am _ _ _ _ f).2 (h.g.am _ _ _ _ g).2 e2; injection this with this; subst this
    obtain ⟨rfl, rfl⟩ := am_fun h f g; rfl
  case neg.th.th f _ _ _ _ g =>
    have f := (h.g.cd _ _ _ _ f).1; have g := (h.g.cd _ _ _ _ g).1
    injection e with e1 e2; subst e1
    have := h.wx.ci _ (.th _) (.th _) (h.g.am _ _ _ _ f).2 (h.g.am _ _ _ _ g).2 e2; injection this with this; subst this
    obtain ⟨rfl, rfl⟩ := am_fun h f g; rfl
  case neg.A.A f _ _ _ _ g =>
    injection e with e1 e2; subst e1
    have := h.wx.ci _ (.z _) (.z _) (h.g.cl _ _ _ _ f).1 (h.g.cl _ _ _ _ g).1 e2; injection this with this; subst this
    obtain ⟨rfl, rfl⟩ := cl_fun h f g; rfl
  case neg.rk.rk f _ _ _ _ g =>
    have f := (h.g.lk _ _ _ _ f).1; have g := (h.g.lk _ _ _ _ g).1
    injection e with e1 e2; subst e1
    have := h.wx.ci _ (.z _) (.z _) (h.g.cl _ _ _ _ f).1 (h.g.cl _ _ _ _ g).1 e2; injection this with this; subst this
    obtain ⟨rfl, rfl⟩ := cl_fun h f g; rfl
  case neg.rho.rho f _ _ g => injection e with e1 e2; subst e1; rw [(h.g.rh _ _ f).2 _ (.inl g)]
  case neg.aF.aF r r' f s s' g => injection e with e1 e2; subst e1; rw [fe_fun h f.1 g.1]
  case neg.g1.g1 f _ _ _ _ _ g =>
    have a := g1_poolWd h f; have b := g1_poolWd h g
    exact (a.2.1.iff h.wy b.2.1).2 (tfun h a.2.2 ((a.1.iff h.wx b.1).1 e ▸ b.2.2))
  case neg.co.co f l _ _ _ _ _ g k _ _ =>
    injection e with e1 e2; subst e1; rw [h.wx.ci _ _ _ l k e2, op_fun h f g]
  case neg.oo.oo f l _ _ _ g k =>
    injection e with e1 e2; subst e1; have := h.wx.ci _ _ _ l k e2; injection this with this; rw [this, op_fun h f g]
  case neg.clW.clW f s _ _ _ g s' _ => rw [pp f g s s' (by rw [(h.wx.hon _ s).1, (h.wx.hon _ s').1, e])]
  case neg.rcm.rcm d d' f s _ n n' g s' _ =>
    suffices q : X.psi d.cls = X.psi n.cls by rw [pp f g s s' q]
    have a := (h.wx.hon _ s).1; have b := (h.wx.hon _ s').1
    cases p : X.src d.cls <;> cases q : X.src n.cls <;> simp [LeakWd.rcmN, p, q] at e s s' a b
    · exact e.2
    · rw [a, b, e.1]
  case neg.ky.ky f _ _ _ g =>
    have b := h.g.ky _ _ _ g
    obtain ⟨rfl, rfl⟩ := kyN_inj h f b.1 e; rw [ky_fun h f g]
  case neg.pa.pa f _ _ g => injection e with e; subst e; have := tfun h (rt (.pa f)) (rt (.pa g)); injection this with this; rw [this]
  case neg.ac.ac f _ _ g => injection e with e; subst e; rw [(h.g.ac _ _ f).1 _ g]
  case neg.hk.hk f _ _ g => injection e with e; subst e; rw [(h.g.ac _ _ f).1 _ g]
  case neg.ky.hk => simp only [kyN] at e; split at e <;> simp at e
  case neg.hk.ky => simp only [kyN] at e; split at e <;> simp at e
  case neg.ck.ck f _ _ g => injection e with e; subst e; rw [op_fun h (kf_op h f).2.2 (kf_op h g).2.2]
  case neg.tau.tau f _ _ _ g _ => injection e with e; subst e; rw [op_fun h (h.g.prs _ _ f).1 (h.g.prs _ _ g).1]
  case neg.atm.atm f _ _ g => injection e with e1 e2; obtain rfl := Prod.ext e1 e2; rw [h.g.atm _ _ _ f g]

omit h in
theorem closed_sub {ι κ : Type} {W : Wd} {nm : ι → Ix} {nm' : κ → Ix} (φ : ι → κ) (e : ∀ x, nm' (φ x) = nm x) :
    (∀ t, Sec (W.fr nm') t → Sec (W.fr nm) t) ∧ ∀ y, Closed W nm' y → Closed W nm y := by
  have s : ∀ t, Sec (W.fr nm') t → Sec (W.fr nm) t := fun t s r q => s (rmap φ r) (by rw [ev_map]; simpa [Wd.fr, e] using q)
  have d : ∀ y, Hid nm' y → Hid nm y := fun y s x q => s (φ x) (e x ▸ q)
  refine ⟨s, fun y c => ?_⟩
  cases y <;> simp only [Closed, HC] at c ⊢ <;> first | exact c.imp (And.imp (d _) (d _)) (d _) | exact d _ c | exact s _ c | exact c.imp (d _) (d _) | exact c.imp (s _) (s _) | exact c.imp (d _) (s _) | exact c.imp (d _) (Or.imp (d _) (d _)) | exact c.imp (And.imp (d _) (d _)) (s _)

/-- The design's frames are statically equivalent. -/
theorem simK : SE (X.fr (fK X Y A)) (Y.fr (gK X Y A)) := by
  have sub := closed_sub (W := Y.toWd) (nm := gK X Y A) (nm' := fK Y X A.symm) (fun x => ⟨(x.1.2, x.1.1), x.2.symm h.wx h.g⟩) fun _ => rfl
  refine se_of_match h.g.fresh (fun r => ?_) (fun x => ?_) fun x y _ _ _ _ => ⟨M_fun h x.2 y.2, M_fun h.symm (x.2.symm h.wx h.g) (y.2.symm h.wx h.g)⟩
  · obtain ⟨t, m, s⟩ := h.g'.fresh r; exact ⟨t, m, sub.1 t s⟩
  · rcases half_st h x.2 with b | c
    · exact .inl b
    · rcases half_st h.symm (x.2.symm h.wx h.g) with b | c'
      · exact .inl (b.symm h.wy h.g')
      · exact .inr ⟨c, sub.2 _ c'⟩
#print axioms simK

end LedgerRules.Priv.PlanLayout

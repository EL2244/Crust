import LedgerRules.ShowObjects
/-! The alignment cut by birth: runs in E, classes in N. Good needs the coalition's words of the early notes only. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
abbrev Top : Term → Term → Prop := fun _ _ => True
def LeakWd.cut (X : LeakWd) (E N : Nat → Prop) : LeakWd := { X with run := fun r => X.run r ∧ E r, sc := fun m => X.sc m ∧ N m.cls }
structure Cut (X : LeakWd) (E N : Nat → Prop) : Prop where
  act : ∀ r t, X.run r → E r → t < X.n r → N (X.at_ r t).n.cls
  chg : ∀ r, X.run r → E r → N (X.pl r).chg.cls
  src : ∀ k r, N k → (∃ t, X.src k = .out r t) ∨ X.src k = .fee r → E r
  rs : ∀ r, X.rs r = some r
def Al.cut (A : Al) (E N E' N' : Nat → Prop) : Al :=
  let f (R : Nat → Nat → Prop) (r r' : Nat) := R r r' ∧ E r ∧ E' r'
  let g (R : Nat → Nat → Nat → Nat → Prop) (r t r' t' : Nat) := R r t r' t' ∧ E r ∧ E' r'
  { A with am := g A.am, cl := g A.cl, lk := g A.lk, cd := g A.cd, pr := fun r t r' t' e => A.pr r t r' t' e ∧ E r ∧ E' r'
           ff := fun r r' x => A.ff r r' x ∧ E r ∧ E' r', fe := f A.fe, rh := f A.rh, op := f A.op, prs := f A.prs, pf := f A.pf, kf := fun _ _ => False
           nt := fun m m' => A.nt m m' ∧ N m.cls ∧ N' m'.cls, ls := fun m m' e => A.ls m m' e ∧ N m.cls ∧ N' m'.cls }
variable {X Y : LeakWd} {A : Al} {E N E' N' F O F' O' : Nat → Prop}
theorem cut_symm : (A.cut E N E' N').symm = A.symm.cut E' N' E N := by
  simp only [Al.symm, Al.cut, Al.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, trivial, ?_, rfl, ?_, ?_, trivial, trivial⟩ <;>
    (funext; exact propext (and_congr_right fun _ => And.comm))
theorem wf_cut (w : X.WF) (c : Cut X E N) : (X.cut E N).WF :=
  { w with
    pos := fun r u => w.pos r u.1, desc := fun r t s u a b => w.desc r t s u a.1 b.1, out := fun r t u => w.out r t u.1, chg := fun r u => w.chg r u.1
    srcO := fun m r t s e => let z := w.srcO m r t s.1 e; ⟨⟨z.1, c.src _ r s.2 (.inl ⟨t, e⟩)⟩, z.2⟩
    srcF := fun m r s e => let z := w.srcF m r s.1 e; ⟨⟨z.1, c.src _ r s.2 (.inr e)⟩, z.2⟩
    cls := fun m m' a b => w.cls m m' a.1 b.1
    scA := fun r t u l => ⟨⟨(w.scA r t u.1 l).1, c.act r t u.1 u.2 l⟩, (w.scA r t u.1 l).2⟩
    scF := fun r f u h => ⟨⟨(w.scF r f u.1 h).1, c.chg r u.1 u.2⟩, (w.scF r f u.1 h).2, (w.cf r f).symm ▸ c.chg r u.1 u.2⟩
    bnd := fun m s => w.bnd m s.1 }
theorem M.up (e : (∀ r, E r → F r) ∧ (∀ r, N r → O r) ∧ (∀ r, E' r → F' r) ∧ ∀ r, N' r → O' r) {x y}
    (h : M (X.cut E N) (Y.cut E' N') (A.cut E N E' N') x y) : M (X.cut F O) (Y.cut F' O') (A.cut F O F' O') x y ∧ M X Y A x y := by
  have u {p : Prop} {r r'} (h : p ∧ E r ∧ E' r') : p ∧ F r ∧ F' r' := ⟨h.1, e.1 _ h.2.1, e.2.2.1 _ h.2.2⟩
  have v {p : Prop} {r r'} (h : p ∧ N r ∧ N' r') : p ∧ O r ∧ O' r' := ⟨h.1, e.2.1 _ h.2.1, e.2.2.2 _ h.2.2⟩
  cases h with
  | a f => exact ⟨.a (u f), .a f.1⟩ | A f => exact ⟨.A (u f), .A f.1⟩ | rk f => exact ⟨.rk (u f), .rk f.1⟩ | th f => exact ⟨.th (u f), .th f.1⟩
  | rho f => exact ⟨.rho (u f), .rho f.1⟩ | g0 f => exact ⟨.g0 (u f), .g0 f.1⟩ | g1 f => exact ⟨.g1 (u f), .g1 f.1⟩
  | aF f => first | exact ⟨.aF (u f), .aF f.1⟩ | exact ⟨.aF ⟨u f.1, f.2.imp fun _ => .imp fun _ => u⟩, .aF ⟨f.1.1, f.2.imp fun _ => .imp fun _ => And.left⟩⟩
  | cmF f => exact ⟨.cmF (u f), .cmF f.1⟩ | ls f => exact ⟨.ls (v f), .ls f.1⟩
  | co f o a b => exact ⟨.co (u f) o a ⟨fun k => u (b.1 k), fun k => u (b.2 k)⟩, .co f.1 o a ⟨fun k => (b.1 k).1, fun k => (b.2 k).1⟩⟩
  | ck f => exact f.elim | tau f a => exact ⟨.tau (u f) a, .tau f.1 a⟩ | oo f a => exact ⟨.oo (u f) a, .oo f.1 a⟩
  | clW f a b => exact ⟨.clW (v f) a b, .clW f.1 a b⟩ | rcm f a b => exact ⟨.rcm (v f) a b, .rcm f.1 a b⟩
  | ky f => exact ⟨.ky f, .ky f⟩ | pa f => exact ⟨.pa f, .pa f⟩ | ac f => exact ⟨.ac f, .ac f⟩ | hk f => exact ⟨.hk f, .hk f⟩ | atm f => exact ⟨.atm f, .atm f⟩
abbrev RKc (X Y : LeakWd) (A : Al) (E N E' N' : Nat → Prop) := RK (X.cut E N) (Y.cut E' N') (A.cut E N E' N')
theorem rk_up (e : (∀ r, E r → F r) ∧ (∀ r, N r → O r) ∧ (∀ r, E' r → F' r) ∧ ∀ r, N' r → O' r) {a b} (h : RKc X Y A E N E' N' a b) : RKc X Y A F O F' O' a b := by
  obtain ⟨r, p, q⟩ := h; exact ⟨rmap (fun x => ⟨x.1, (M.up e x.2).1⟩) r, by rw [ev_map]; exact p, by rw [ev_map]; exact q⟩
theorem set_cut (h : SELeak X Y A) : SELeak (X.cut E N) (Y.cut E' N') (A.cut E N E' N') := SE.mono h fun ⟨⟨_, _⟩, m⟩ => by
  refine rt (X := X) (Y := Y) (A := A) ?_
  cases m with
  | plnW f => exact .plnW f.1 | feW f => exact .feW f.1 | g0 f => exact .g0 f.1 | g1 f => exact .g1 f.1 | cmF f => exact .cmF f.1
  | ls f => exact .ls f.1 | clW f => exact .clW f.1 | rcm f => exact .rcm f.1 | ky f => exact .ky f | pa f => exact .pa f
theorem nt_cls0 (h : SELeak X Y A) {m m' d d'} (a : A.nt m m') (b : A.nt d d') (e : m.cls = d.cls) : m'.cls = d'.cls := by
  have := (h (.v ⟨(_, _), .clW a⟩) (.v ⟨(_, _), .clW b⟩)).1 (by simp [Rc.ev, AllowedLeakage.SymbolicName.clW, e]); simpa [Rc.ev, AllowedLeakage.SymbolicName.clW] using this
/-- the partner of an opened output is the output at the partner place -/
theorem out_cls (w : X.WF) (g : GoodR X Y A Top) (h : SELeak X Y A) {m m' r t r' t' e} (a : A.nt m m') (s : X.src m.cls = .out r t) (f : A.pr r t r' t' e) :
    m'.cls = (Y.at_ r' t').n.cls := by
  obtain ⟨_, ⟨l, o⟩, c, k, q⟩ := w.srcO m r t (g.nt _ _ a).1 s
  have pk : RLeak X Y A (AllowedLeakage.SymbolicName.pkn m) (AllowedLeakage.SymbolicName.pkn m') := by
    have := (g.nt _ _ a).2.2
    unfold AllowedLeakage.SymbolicName.pkn; cases e : m.key <;> cases e' : m'.key <;> simp only [e, e'] at this ⊢
    · exact this.1 ▸ rtH 3 (.cons ⟨.adv (2 * m.hk), rfl, rfl⟩ (.cons ⟨.adv 1, rfl, rfl⟩ .nil))
    · exact rt (.ky this)
  obtain ⟨x, x1, x2⟩ := rtH 4 (.cons (rtn (X.at_ r t).n.v) (.cons pk (.cons (rt (.clW a)) (.cons (rt (.rcm a)) .nil))))
  obtain ⟨y, y1, y2⟩ := rt (X := X) (Y := Y) (.g0 f)
  have := (h x y).1 (by rw [x1, y1]; simp [LeakWd.h0, o, AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.rcm, AllowedLeakage.SymbolicName.clW, c, k, q])
  rw [x2, y2, LeakWd.h0] at this
  cases z : (Y.at_ r' t').spend <;> simp [z, AllowedLeakage.SymbolicName.nf, AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.clW] at this
  exact this.2.2.1
theorem good_cut {Rk} (w : X.WF) (g : GoodR X Y A Top) (g' : GoodR Y X A.symm Top) (h : SELeak X Y A) (c : Cut X E N) (c' : Cut Y E' N')
    (hk : ∀ m m', A.nt m m' → N m.cls → N' m'.cls → m.key = none → Rk (X.hk m.hk) (Y.hk m'.hk))
    (adv : ∀ d d', A.nt d d' → N d.cls → X.src d.cls = .adv → N' d'.cls ∧ Rk (X.psi d.cls) (Y.psi d'.cls) ∧ Rk (X.rcm d.cls) (Y.rcm d'.cls)) :
    GoodR (X.cut E N) (Y.cut E' N') (A.cut E N E' N') Rk where
  C := g.C
  am r t r' t' f := ⟨⟨(g.am _ _ _ _ f.1).1, f.2.1⟩, (g.am _ _ _ _ f.1).2⟩
  pr r t r' t' e f := ⟨⟨(g.pr _ _ _ _ _ f.1).1, f.2⟩, (g.pr _ _ _ _ _ f.1).2⟩
  cl r j r' j' f := let z := g.cl _ _ _ _ f.1; ⟨z.1, ⟨z.2.1, f.2⟩, fun k => ⟨⟨(z.2.2 k).1, f.2⟩, (z.2.2 k).2⟩⟩
  fe r r' f := let z := g.fe _ _ f.1; ⟨⟨z.1, f.2.1⟩, z.2.1, fun ⟨d, d', a, b⟩ k => by
    first | exact z.2.2 ⟨d, d', a.1, b⟩ k | exact fun ⟨j, j', l⟩ => z.2.2 ⟨d, d', a.1, b⟩ k ⟨j, j', l.1⟩⟩
  ff r r' x f := ⟨g.ff _ _ _ f.1, f.2⟩
  rh r r' f := ⟨(g.rh _ _ f.1).1, fun s k => (g.rh _ _ f.1).2 s (k.imp And.left And.left)⟩
  lk r j r' j' f := let z := g.lk _ _ _ _ f.1; ⟨⟨z.1, f.2⟩, by
    have := z.2.1; unfold RhoOK at this ⊢
    rw [show (X.cut E N).rs r = some r from c.rs r, show (Y.cut E' N').rs r' = some r' from c'.rs r']; rw [c.rs, c'.rs] at this
    exact ⟨this, f.2⟩, z.2.2.1, fun i a b => ⟨z.2.2.2 i a b, f.2⟩⟩
  cd r t r' t' f := let z := g.cd _ _ _ _ f.1; let a := g.am _ _ _ _ z.1; let b := g'.am _ _ _ _ z.1
    ⟨⟨z.1, f.2⟩, z.2.1, z.2.2, c.act _ _ a.1 f.2.1 a.2, c'.act _ _ b.1 f.2.2 b.2⟩
  op r r' f := let z := g.op _ _ f.1; let u := z.2.2.1.1; let u' := (g'.op _ _ f.1).2.2.1.1
    ⟨fun k => ⟨z.1 k, c.chg _ u f.2.1, c'.chg _ u' f.2.2⟩, z.2.1, ⟨⟨u, f.2.1⟩, z.2.2.1.2.1, z.2.2.1.2.2.1, fun j l => ⟨z.2.2.1.2.2.2 j l, f.2⟩⟩, z.2.2.2.1,
      fun t l => let y := z.2.2.2.2 t l; ⟨y.1, ⟨y.2.1, c.act _ _ u f.2.1 l, c'.act _ _ u' f.2.2 (z.2.2.1.2.1 ▸ l)⟩, y.2.2.1, y.2.2.2, f.2⟩⟩
  prs r r' f := ⟨⟨(g.prs _ _ f.1).1, f.2⟩, (g.prs _ _ f.1).2⟩
  pf r r' f := ⟨g.pf _ _ f.1, f.2⟩
  kf _ _ f := f.elim
  nt m m' f := by
    have z := g.nt _ _ f.1; refine ⟨⟨z.1, f.2.1⟩, z.2.1, ?_⟩; have k := hk _ _ f.1 f.2.1 f.2.2; have := z.2.2
    cases e : m.key <;> cases e' : m'.key <;> simp only [e, e'] at this ⊢
    · exact ⟨this.1, k e⟩
    · exact this
  ls m m' e f := ⟨⟨(g.ls _ _ _ f.1).1, f.2.1⟩, (g.ls _ _ _ f.1).2⟩
  ky := g.ky
  adv m s e := by
    obtain ⟨d, d', a, b, k, y, _⟩ := g.adv m s.1 e; have z := adv d d' a (b ▸ s.2) (b ▸ e)
    exact ⟨d, d', ⟨a, b ▸ s.2, z.1⟩, b, k, y, z.2⟩
  atm := g.atm
  sd m r t x' s e a := let z := g.sd m r t x' s.1 e a; ⟨fun m' f => z.1 m' f.1, fun ⟨r', t', i, f⟩ => (z.2 ⟨r', t', i, f.1⟩).imp_left fun ⟨d, d', a, b⟩ =>
    let y := g'.am _ _ _ _ (g.pr _ _ _ _ _ f.1).1
    ⟨d, d', ⟨a, b ▸ s.2, out_cls w g h a (b ▸ e) f.1 ▸ c'.act _ _ y.1 f.2.2 y.2⟩, b⟩⟩
  pa := g.pa
  ac p p' f := ⟨(g.ac _ _ f).1, (g.ac _ _ f).2.1, fun r r' k => (g.ac _ _ f).2.2 r r' k.1⟩
  fresh r := let ⟨t, m, s⟩ := g.fresh r
    ⟨t, m, fun q e => s (rmap (fun x => ⟨x.1, (M.up ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id⟩ x.2).2⟩) q) (by rw [ev_map]; exact e)⟩
theorem set_symm (h : SELeak X Y A) : SELeak Y X A.symm := fun r s => by
  have := h (rmap (fun x => ⟨(x.1.2, x.1.1), x.2.symm⟩) r) (rmap (fun x => ⟨(x.1.2, x.1.1), x.2.symm⟩) s)
  simp only [ev_map] at this; exact this.symm
theorem rk_flip (w : X.WF) (g : Good X Y A) {a b} (h : RK X Y A a b) : RK Y X A.symm b a := by
  obtain ⟨r, p, q⟩ := h; exact ⟨rmap (fun x => ⟨(x.1.2, x.1.1), x.2.symm w g⟩) r, by rw [ev_map]; exact q, by rw [ev_map]; exact p⟩
/-- the premises of simK for the cut, from the coalition's words of early notes -/
theorem hy_cut (w : X.WF) (w' : Y.WF) (g : GoodR X Y A Top) (g' : GoodR Y X A.symm Top) (h : SELeak X Y A) (c : Cut X E N) (c' : Cut Y E' N')
    (hk : ∀ m m', A.nt m m' → N m.cls → N' m'.cls → m.key = none → RKc X Y A E N E' N' (X.hk m.hk) (Y.hk m'.hk))
    (adv : ∀ d d', A.nt d d' → N d.cls ∧ X.src d.cls = .adv ∨ N' d'.cls ∧ Y.src d'.cls = .adv →
      (N d.cls ∧ N' d'.cls) ∧ RKc X Y A E N E' N' (X.psi d.cls) (Y.psi d'.cls) ∧ RKc X Y A E N E' N' (X.rcm d.cls) (Y.rcm d'.cls)) :
    Hy (X.cut E N) (Y.cut E' N') (A.cut E N E' N') := by
  have a := good_cut w g g' h c c' hk fun d d' a n s => let z := adv d d' a (.inl ⟨n, s⟩); ⟨z.1.2, z.2⟩
  have f := fun {x y} => rk_flip (a := x) (b := y) (wf_cut w c) a
  refine ⟨wf_cut w c, wf_cut w' c', a, ?_, set_cut h⟩
  show GoodR _ _ _ (RK _ _ _); generalize RK _ _ (A.cut E N E' N').symm = R at f; rw [cut_symm]
  refine good_cut w' g' g (set_symm h) c' c (fun m' m a n' n e => f (hk m m' a n n' ?_)) fun d' d a n s => let z := adv d d' a (.inr ⟨n, s⟩); ⟨z.1.1, f z.2.1, f z.2.2⟩
  have := (g.nt _ _ a).2.2; cases k : m.key; rfl; simp [k, e] at this
end LedgerRules.Priv.PlanLayout

import LedgerRules.NameBijection
/-! Name level: the guard table of the words of the allowed leakage, and SELeak. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {π : Nm → Nm → Prop} {X Y : LeakWd} {A : Al}
abbrev fLeak (X Y : LeakWd) (A : Al) : Pairs (MLeak X Y A) → Term := fun x => x.1.1
def BLeak (X Y : LeakWd) (A : Al) : Term → Term → Prop := Blt (fLeak X Y A) (fun x => x.1.2)
theorem aks (a : Acct) : AllowedLeakage.SymbolicName.ak (some a) = H 1 [.seed a.1, .num a.2] := rfl
theorem nks (a : Acct) : AllowedLeakage.SymbolicName.nk (some a) = H 2 [.seed a.1, .num a.2] := rfl
macro "invt " h:ident e:ident : tactic => `(tactic| (cases $h:ident <;>
  (try simp only [LeakWd.h0, LeakWd.h1, kyLeak, AllowedLeakage.SymbolicName.pw] at $e:ident) <;> (try split at $e:ident) <;>
  simp [AllowedLeakage.SymbolicName.feW, AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.pad, AllowedLeakage.SymbolicName.nf, AllowedLeakage.SymbolicName.clW, AllowedLeakage.SymbolicName.rcm, AllowedLeakage.SymbolicName.pk, aks, nks, H, Term.ofList, Int.natCast_inj] at $e:ident))
theorem sec_of {t : Term} (o : Opq (fLeak X Y A) t) (n : ∀ a b, MLeak X Y A a b → a = t → False) : Sec (fLeak X Y A) t := o.sec fun x e => n _ _ x.2 e
theorem wordsLeak : Words (fLeak X Y A) := by
  intro ⟨⟨a, b⟩, m⟩ c d e; simp only [fLeak] at e m; invt m e
theorem sec_psi {m : Nt} (n : ¬On A m.cls) : Sec (fLeak X Y A) (AllowedLeakage.SymbolicName.clW m) := sec_of opq_coin fun a b k e => by
  invt k e; exact n ⟨_, _, ‹_›, e⟩
theorem sec_grp {m : Nt} (n : ¬∃ d d', A.nt d d' ∧ d.grp = m.grp) : Sec (fLeak X Y A) (AllowedLeakage.SymbolicName.rcm m) := sec_of opq_coin fun a b k e => by
  invt k e; exact n ⟨_, _, ‹_›, e⟩
theorem sec_seed {p} (n : ¬∃ p', A.pa p p') : Sec (fLeak X Y A) (.seed p) := sec_of opq_seed fun a b k e => by
  invt k e; subst e; exact n ⟨_, ‹_›⟩
theorem sec_nk {a : Acct} (n : ¬Kn A a) : Sec (fLeak X Y A) (AllowedLeakage.SymbolicName.nk (some a)) :=
  sec_of (opq_H wordsLeak (sec_seed fun s => n (.inr s)) (by simp)) fun _ b k e => by
    invt k e; obtain rfl := Prod.ext e.1 e.2; exact n (.inl ⟨_, ‹_›⟩)
variable {Rk Rk' : Term → Term → Prop} (h : Hn π X Y A Rk Rk')
include h
theorem sec_open {m : Nt} (n : ¬Open A m) : ∃ t ∈ [AllowedLeakage.SymbolicName.clW m, AllowedLeakage.SymbolicName.rcm m, AllowedLeakage.SymbolicName.pkn m], Sec (fLeak X Y A) t := by
  by_cases a : On A m.cls
  · by_cases b : ∃ d d', A.nt d d' ∧ d.grp = m.grp
    · have c : ¬Vk A m.key := fun c => n ⟨a, b, c⟩
      simp only [Vk, Classical.not_forall, not_or] at c; obtain ⟨k, e, c, d⟩ := c
      refine ⟨AllowedLeakage.SymbolicName.pkn m, by simp, ?_⟩
      simp only [AllowedLeakage.SymbolicName.pkn, e, Option.isNone_some, Bool.false_eq_true, if_false]
      refine sec_of (opq_H wordsLeak (sec_nk fun s => s.elim (fun ⟨a', f⟩ => c ⟨a', (h.g.ky _ _ _ f).2.2 rfl⟩) d) (by simp)) fun _ _ q e => ?_
      invt q e; obtain rfl := Prod.ext e.1 e.2; exact c ⟨_, ‹_›⟩
    · exact ⟨_, by simp, sec_grp b⟩
  · exact ⟨_, by simp, sec_psi a⟩
omit h in
theorem bl_ky {p p'} (s : A.pa p p') (l j : Nat) : BLeak X Y A (kyLeak l (p, j)) (kyLeak l (p', j)) := by
  have k := fun g => blt_H g (.cons (rt (X := X) (Y := Y) (.pa s)) (.cons (rtn j) .nil))
  unfold kyLeak; split
  · exact blt_H 3 (.cons (k 1).rel (.cons (k 2).rel .nil))
  · exact k 2
  · exact k 1
theorem kn_fun {l a b c} (p : π (kn l a) (kn l b)) (q : π (kn l a) (kn l c)) : b = c := by
  have := (h.B _ _ _ _ p q).1 rfl; unfold kn at this; split at this <;> simp at this <;> exact Prod.ext this.1 this.2
theorem rl_cls {m m' : Nt} (o : On A m.cls) (p : π (.clW m.cls) (.clW m'.cls)) : RLeak X Y A (AllowedLeakage.SymbolicName.clW m) (AllowedLeakage.SymbolicName.clW m') := by
  obtain ⟨d, d', f, c⟩ := o
  have := (h.B _ _ _ _ (h.f.nt _ _ f).1 p).1 (by rw [c]); injection this with this
  have q := rt (X := X) (Y := Y) (.clW f); simpa only [AllowedLeakage.SymbolicName.clW, c, this] using q
theorem rl_open {m m' : Nt} (o : Open A m) (p : OM π m m') :
    RLeak X Y A (AllowedLeakage.SymbolicName.clW m) (AllowedLeakage.SymbolicName.clW m') ∧ RLeak X Y A (AllowedLeakage.SymbolicName.rcm m) (AllowedLeakage.SymbolicName.rcm m') ∧ RLeak X Y A (AllowedLeakage.SymbolicName.pkn m) (AllowedLeakage.SymbolicName.pkn m') := by
  obtain ⟨o1, ⟨d, d', f, c⟩, o3⟩ := o; obtain ⟨_, p1, p2, p3⟩ := p
  refine ⟨rl_cls h o1 p1, ?_, ?_⟩
  · have := (h.B _ _ _ _ (h.f.nt _ _ f).2 p2).1 (by rw [c]); injection this with this
    have q := rt (X := X) (Y := Y) (.rcm f); simpa only [AllowedLeakage.SymbolicName.rcm, c, this] using q
  · unfold KM at p3; unfold AllowedLeakage.SymbolicName.pkn; cases e : m.key <;> cases e' : m'.key <;> simp only [e, e'] at p3 ⊢
    · exact p3 ▸ rtH 3 (.cons ⟨.adv (2 * m.hk), rfl, rfl⟩ (.cons ⟨.adv 1, rfl, rfl⟩ .nil))
    · rcases o3 _ e with ⟨b, k⟩ | ⟨p', s⟩
      · rw [kn_fun h (l := 0) p3 (h.f.ky _ _ _ k)]; exact rt (.ky k)
      · rw [(h.f.pa _ _ s).2 0 _ _ p3]; exact (bl_ky s 0 _).rel
theorem half_nf {m m' : Nt} {e} (k : m.key.isSome) (f : ∀ k, m.key = some k → On A m.cls → Kn A k → π (.clW m.cls) (.clW m'.cls) ∧ KM π m m') :
    BLeak X Y A (AllowedLeakage.SymbolicName.nf m e) (AllowedLeakage.SymbolicName.nf m' e) ∨ ((∀ k, m.key = some k → ¬(On A m.cls ∧ Kn A k)) ∧ ∀ e, Opq (fLeak X Y A) (AllowedLeakage.SymbolicName.nf m e)) := by
  obtain ⟨a, k⟩ := Option.isSome_iff_exists.1 k
  by_cases o : On A m.cls
  · by_cases n : Kn A a
    · obtain ⟨p, q⟩ := f a k o n
      unfold KM at q; cases e' : m'.key <;> simp only [k, e'] at q
      refine .inl (blt_H 7 (.cons ?_ (.cons (rl_cls h o p) (.cons (rtn e) .nil))))
      rw [k, e']; rcases n with ⟨b, n⟩ | ⟨p', s⟩
      · rw [kn_fun h (l := 0) q (h.f.ky _ _ _ ((h.g.ky _ _ _ n).2.2 rfl))]; exact rt (.ky n)
      · rw [(h.f.pa _ _ s).2 0 _ _ q]; exact (bl_ky s 2 _).rel
    · exact .inr ⟨fun b e c => n (by rw [k] at e; injection e with e; exact e ▸ c.2),
        fun e => opq_H wordsLeak (sec_nk n) (by simp [k])⟩
  · exact .inr ⟨fun b e c => o c.1, fun e => opq_H wordsLeak (sec_psi o) (by simp)⟩
theorem half_cm {m m' : Nt} (g : Nat) (f : Open A m → OM π m m') :
    BLeak X Y A (H g [.num m.v, AllowedLeakage.SymbolicName.pkn m, AllowedLeakage.SymbolicName.clW m, AllowedLeakage.SymbolicName.rcm m]) (H g [.num m'.v, AllowedLeakage.SymbolicName.pkn m', AllowedLeakage.SymbolicName.clW m', AllowedLeakage.SymbolicName.rcm m']) ∨
    (¬Open A m ∧ Opq (fLeak X Y A) (H g [.num m.v, AllowedLeakage.SymbolicName.pkn m, AllowedLeakage.SymbolicName.clW m, AllowedLeakage.SymbolicName.rcm m])) := by
  by_cases o : Open A m
  · obtain ⟨p, q, s⟩ := rl_open h o (f o); rw [← (f o).1]
    exact .inl (blt_H g (.cons (rtn _) (.cons s (.cons p (.cons q .nil)))))
  · obtain ⟨t, m, s⟩ := sec_open h o; exact .inr ⟨o, opq_H wordsLeak s (by simp at m ⊢; rcases m with rfl | rfl | rfl <;> simp)⟩
theorem half_pr {r t r' t' e} (f : A.pr r t r' t' e) : (BLeak X Y A (X.h0 r t e) (Y.h0 r' t' e) ∨ Opq (fLeak X Y A) (X.h0 r t e)) ∧
    (BLeak X Y A (X.h1 r t e) (Y.h1 r' t' e) ∨ Opq (fLeak X Y A) (X.h1 r t e)) := by
  obtain ⟨_, p, q⟩ := h.f.pr _ _ _ _ _ f
  have u := h.g.am _ _ _ _ (h.g.pr _ _ _ _ _ f).1
  unfold LeakWd.h0 LeakWd.h1; cases s : (X.at_ r t).spend
  · by_cases o : Open A (X.at_ r t).n
    · simp only [(p s o).1]
      exact ⟨(half_cm h 4 fun o => (p s o).2).imp id (·.2), (half_cm h 5 fun o => (p s o).2).imp id (·.2)⟩
    · obtain ⟨w, m, k⟩ := sec_open h o
      refine ⟨.inr (opq_H wordsLeak k ?_), .inr (opq_H wordsLeak k ?_)⟩ <;> (simp at m ⊢; rcases m with rfl | rfl | rfl <;> simp)
  · have k := (h.wx.scA r t u.1 u.2).2 s
    have z := fun e => half_nf h (e := e) k fun a b c d => (q a s b c d).2
    obtain ⟨a, k⟩ := Option.isSome_iff_exists.1 k
    by_cases o : On A (X.at_ r t).n.cls ∧ Kn A a
    · simp only [(q a s k o.1 o.2).1]; exact ⟨(z e).imp id (·.2 _), (z (e + 1)).imp id (·.2 _)⟩
    · by_cases c : On A (X.at_ r t).n.cls
      · have := sec_nk (X := X) (Y := Y) fun n => o ⟨c, n⟩
        exact ⟨.inr (opq_H wordsLeak this (by simp [k])), .inr (opq_H wordsLeak this (by simp [k]))⟩
      · exact ⟨.inr (opq_H wordsLeak (sec_psi c) (by simp)), .inr (opq_H wordsLeak (sec_psi c) (by simp))⟩
theorem halfLeak {t u} (m : MLeak X Y A t u) : BLeak X Y A t u ∨ Opq (fLeak X Y A) t := by
  cases m with
  | plnW => exact .inr opq_coin
  | @feW r r' f =>
    by_cases o : Open A (X.pl r).chg
    · have k := (h.f.fe _ _ f).2 o; obtain ⟨p, q, s⟩ := rl_open h o k
      have c := k.1; rw [(h.nx.cap r (h.g.fe _ _ f).1 (h.g.fe _ _ f).2.1).1, (h.ny.cap r' (h.g'.fe _ _ f).1 (h.g'.fe _ _ f).2.1).1] at c
      unfold AllowedLeakage.SymbolicName.feW; rw [← c]
      exact .inl (blt_H 6 (.cons (rtn _) (.cons s (.cons p (.cons q .nil)))))
    · obtain ⟨w, m, k⟩ := sec_open h o
      exact .inr (opq_H wordsLeak k (by simp at m ⊢; rcases m with rfl | rfl | rfl <;> simp))
  | g0 f => exact (half_pr h f).1
  | g1 f => exact (half_pr h f).2
  | cmF f => exact (half_cm h 4 (h.f.ff _ _ _ f).2).imp id (·.2)
  | ls f => exact (half_nf h (h.g.ls _ _ _ f).2.1 (h.f.ls _ _ _ f).2).imp id (·.2 _)
  | clW => exact .inr opq_coin
  | rcm => exact .inr opq_coin
  | pa => exact .inr opq_seed
  | @ky l a a' k =>
    by_cases o : ∃ p', A.pa a.1 p'
    · obtain ⟨p', s⟩ := o; rw [(h.f.pa _ _ s).2 l a.2 a' (h.f.ky _ _ _ k)]; exact .inl (bl_ky s l a.2)
    unfold kyLeak; split
    · by_cases n : ∃ b, A.ky 2 a b
      · obtain ⟨b, n⟩ := n; have z := h.g.ky _ _ _ n
        rw [kn_fun h (h.f.ky _ _ _ k) (h.f.ky _ _ _ (z.2.2 rfl))]
        exact .inl (blt_H 3 (.cons (rt (.ky (z.2.1 (by omega)))) (.cons (rt (.ky n)) .nil)))
      · exact .inr (opq_H wordsLeak (sec_nk fun s => s.elim n o) (by simp))
    · exact .inr (opq_H wordsLeak (sec_seed o) (by simp))
    · exact .inr (opq_H wordsLeak (sec_seed o) (by simp))
theorem MLeak_fun {t t' u u'} (m : MLeak X Y A t u) (m' : MLeak X Y A t' u') (e : t = t') : u = u' := by
  have tw : ∀ {r t r' t' e}, A.pr r t r' t' e → _ := fun {r t r' t' e} f => And.intro
    (tw01 h.wx (h.g.am _ _ _ _ (h.g.pr _ _ _ _ _ f).1) e) (tw01 h.wy (h.g'.am _ _ _ _ (h.g.pr _ _ _ _ _ f).1) e)
  have gg : ∀ {r t r' t' e s u s' u' f}, A.pr r t r' t' e → A.pr s u s' u' f →
      (X.h0 r t e = X.h0 s u f → Y.h0 r' t' e = Y.h0 s' u' f) ∧ (X.h1 r t e = X.h1 s u f → Y.h1 r' t' e = Y.h1 s' u' f) ∧
      (X.h1 r t e = X.h0 s u f → Y.h1 r' t' e = Y.h0 s' u' f) := by
    intro r t r' t' e s u s' u' f p q
    have a := tw p; have b := tw q; have z := pm_eq h.B (h.f.pr _ _ _ _ _ p).1 (h.f.pr _ _ _ _ _ q).1
    exact ⟨fun e => (a.2.1.iff h.ny b.2.1).1 (z.1 ((a.1.1.iff h.nx b.1.1).2 e)), fun e => (a.2.2.iff h.ny b.2.2).1 (z.2.1 ((a.1.2.iff h.nx b.1.2).2 e)),
      fun e => (a.2.2.iff h.ny b.2.1).1 (z.2.2 ((a.1.2.iff h.nx b.1.1).2 e))⟩
  have gl : ∀ {r t r' t' e m m' f}, A.pr r t r' t' e → A.ls m m' f →
      (X.h0 r t e = AllowedLeakage.SymbolicName.nf m f → Y.h0 r' t' e = AllowedLeakage.SymbolicName.nf m' f) ∧ (X.h1 r t e = AllowedLeakage.SymbolicName.nf m f → Y.h1 r' t' e = AllowedLeakage.SymbolicName.nf m' f) := by
    intro r t r' t' e m m' f p q
    have a := tw p; have z := pm_ls h.B (h.f.pr _ _ _ _ _ p).1 (h.f.ls _ _ _ q).1
    exact ⟨fun e => (a.2.1.iff h.ny .nf).1 (z.1 ((a.1.1.iff h.nx .nf).2 e)), fun e => (a.2.2.iff h.ny .nf).1 (z.2 ((a.1.2.iff h.nx .nf).2 e))⟩
  have gc : ∀ {r t r' t' e s s' f}, A.pr r t r' t' e → A.ff s s' f → X.h0 r t e ≠ AllowedLeakage.SymbolicName.cm (X.cf s f) := by
    intro r t r' t' e s s' f p q z
    have u := h.g.am _ _ _ _ (h.g.pr _ _ _ _ _ p).1
    unfold LeakWd.h0 at z; cases o : (X.at_ r t).spend <;> simp [o, AllowedLeakage.SymbolicName.nf, AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.clW] at z
    have a := h.wx.out r t u.1 u.2 o
    rw [z.2.2.1, h.wx.cf, h.wx.chg s (h.g.fe _ _ (h.g.ff _ _ _ q)).1] at a; cases a
  have fe : ∀ {r r' s s'}, A.fe r r' → A.fe s s' → (X.pl r).chg.cls = (X.pl s).chg.cls → r = s ∧ r' = s' := by
    intro r r' s s' p q z
    have a := h.wx.chg r (h.g.fe _ _ p).1; rw [z, h.wx.chg s (h.g.fe _ _ q).1] at a; injection a with a; subst a
    have := (h.B _ _ _ _ (h.f.fe _ _ p).1 (h.f.fe _ _ q).1).1 rfl; injection this with this; exact ⟨rfl, this⟩
  cases m <;> cases m'
  case plnW.plnW f _ _ _ _ g =>
    have p := h.g.am _ _ _ _ f; have q := h.g.am _ _ _ _ g; have p' := h.g'.am _ _ _ _ f; have q' := h.g'.am _ _ _ _ g
    obtain ⟨rfl, rfl⟩ := h.wx.desc _ _ _ _ p.1 q.1 p.2 q.2 e
    obtain ⟨rfl, rfl⟩ := h.f.am _ _ _ _ _ _ f g; rfl
  case feW.feW f _ _ g => simp [AllowedLeakage.SymbolicName.feW, AllowedLeakage.SymbolicName.clW] at e; rw [(fe f g e.2.2.1).2]
  case g0.g0 f _ _ _ _ _ g => exact (gg f g).1 e
  case g1.g1 f _ _ _ _ _ g => exact (gg f g).2.1 e
  case g1.g0 f _ _ _ _ _ g => exact (gg f g).2.2 e
  case g0.g1 f _ _ _ _ _ g => exact ((gg g f).2.2 e.symm).symm
  case g0.ls f _ _ _ g => exact (gl f g).1 e
  case g1.ls f _ _ _ g => exact (gl f g).2 e
  case ls.g0 f _ _ _ _ _ g => exact ((gl g f).1 e.symm).symm
  case ls.g1 f _ _ _ _ _ g => exact ((gl g f).2 e.symm).symm
  case g0.cmF f _ _ _ g => exact absurd e (gc f g)
  case cmF.g0 f _ _ _ _ _ g => exact absurd e.symm (gc g f)
  case ls.ls f _ _ _ g =>
    exact (Tw.iff h.ny .nf .nf).1 ((h.B _ _ _ _ (h.f.ls _ _ _ f).1 (h.f.ls _ _ _ g).1).1 ((Tw.iff h.nx .nf .nf).2 e))
  case cmF.cmF r r' a f s s' b g =>
    simp [AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.clW, Int.natCast_inj, h.wx.cf] at e
    obtain ⟨rfl, rfl⟩ := fe (h.g.ff _ _ _ f) (h.g.ff _ _ _ g) e.2.2.1
    have c := (h.nx.cap r (h.g.fe _ _ (h.g.ff _ _ _ f)).1 (h.g.fe _ _ (h.g.ff _ _ _ f)).2.1).2
    have := (h.f.ff _ _ _ f).1; have := (h.f.ff _ _ _ g).1; have := e.1; rw [c, c] at this
    rw [show a = b by omega]
  case clW.clW f _ _ g =>
    have := (h.B _ _ _ _ (h.f.nt _ _ f).1 (h.f.nt _ _ g).1).1 (by simpa [AllowedLeakage.SymbolicName.clW] using e); simpa [AllowedLeakage.SymbolicName.clW] using this
  case rcm.rcm f _ _ g =>
    have := (h.B _ _ _ _ (h.f.nt _ _ f).2 (h.f.nt _ _ g).2).1 (by simpa [AllowedLeakage.SymbolicName.rcm] using e); simpa [AllowedLeakage.SymbolicName.rcm] using this
  case pa.pa f _ _ g =>
    have := (h.B _ _ _ _ (h.f.pa _ _ f).1 (h.f.pa _ _ g).1).1 (by simpa using e); simpa using this
  case ky.ky l a a' f l' b b' g =>
    have p := h.f.ky _ _ _ f; have q := h.f.ky _ _ _ g
    have := (h.g.ky _ _ _ f).1; have := (h.g.ky _ _ _ g).1
    have c : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    have c' : l' = 0 ∨ l' = 1 ∨ l' = 2 ∨ l' = 3 := by omega
    rcases c with rfl | rfl | rfl | rfl <;> rcases c' with rfl | rfl | rfl | rfl <;>
      simp [kyLeak, AllowedLeakage.SymbolicName.pk, aks, nks, Int.natCast_inj] at e <;> (obtain rfl := Prod.ext e.1 e.2; rw [kn_fun h p q]; try rfl)
  all_goals (try simp only [LeakWd.h0, LeakWd.h1, kyLeak, AllowedLeakage.SymbolicName.pw] at e) <;> (try split at e) <;> (try split at e) <;>
    simp [AllowedLeakage.SymbolicName.feW, AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.pad, AllowedLeakage.SymbolicName.nf, AllowedLeakage.SymbolicName.clW, AllowedLeakage.SymbolicName.rcm, AllowedLeakage.SymbolicName.pk, aks, nks, H, Term.ofList] at e
theorem set_of_names : SELeak X Y A := by
  let φ : Pairs (MLeak X Y A) → Pairs (MLeak Y X A.symm) := fun x => ⟨(x.1.2, x.1.1), x.2.symm⟩
  let ψ : Pairs (MLeak Y X A.symm) → Pairs (MLeak X Y A) := fun x => ⟨(x.1.2, x.1.1), x.2.symm⟩
  refine se_of_pres (fun x => ?_) (fun x y _ e => MLeak_fun h x.2 y.2 e) fun x y _ e => MLeak_fun h.symm x.2.symm y.2.symm e
  rcases halfLeak h x.2 with b | c
  · exact .inl b
  rcases halfLeak h.symm x.2.symm with ⟨r, n, a, b⟩ | c'
  · exact .inl ⟨rmap ψ r, nv_map _ n, by rw [ev_map]; exact b, by rw [ev_map]; exact a⟩
  · exact .inr ⟨c, fun r n q => c' (rmap φ r) (nv_map _ n) (by rw [ev_map]; exact q)⟩
end LedgerRules.Priv.TallyMatch

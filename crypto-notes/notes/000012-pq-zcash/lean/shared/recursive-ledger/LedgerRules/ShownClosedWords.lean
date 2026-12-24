import LedgerRules.WordTestSymmetry
/-! Toward simK: pool words (PoolWd), what is shown, what stays closed. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
variable {X Y : LeakWd} {A : Al}
/-- A pool word: its name in the design and its word in the allowed leakage. -/
inductive PoolWd (X : LeakWd) : Ix → Term → Prop
  | cm {m} : X.sc m → X.src m.cls ≠ .adv → PoolWd X (X.cmN m) (AllowedLeakage.SymbolicName.cm m)
  | pad {r t} : X.run r → X.ok r (.s t) → PoolWd X (.pad r (X.ci r (.s t))) (AllowedLeakage.SymbolicName.pad (X.at_ r t).n)
  | nf {m e} : X.sc m → m.key.isSome → e < 2 ^ 64 → PoolWd X (X.nfN m e) (AllowedLeakage.SymbolicName.nf m e)
theorem tg0 (w : X.WF) {r t e} (u : X.run r) (l : t < X.n r) (b : e + 1 < 2 ^ 64) : PoolWd X (X.g0 r t e) (X.h0 r t e) := by
  unfold LeakWd.g0 LeakWd.h0; cases s : (X.at_ r t).spend
  · exact .cm (w.scA r t u l).1 (by rw [w.out r t u l s]; simp)
  · exact .nf (w.scA r t u l).1 ((w.scA r t u l).2 s) (by omega)
theorem tg1 (w : X.WF) {r t e} (u : X.run r) (l : t < X.n r) (b : e + 1 < 2 ^ 64) : PoolWd X (X.g1 r t e) (X.h1 r t e) := by
  unfold LeakWd.g1 LeakWd.h1; cases s : (X.at_ r t).spend
  · exact .pad u ⟨l, s⟩
  · exact .nf (w.scA r t u l).1 ((w.scA r t u l).2 s) b
theorem tgF (w : X.WF) {r f} (u : X.run r) (k : X.hf r = true) : PoolWd X (X.cmN (X.cf r f)) (AllowedLeakage.SymbolicName.cm (X.cf r f)) :=
  .cm (w.scF r f u k).2 (by rw [w.cf r f, w.chg r u]; simp)
theorem same_src (w : X.WF) {m d : Nt} (a : X.sc m) (b : X.sc d) (s : X.src m.cls ≠ .adv) (e : X.src m.cls = X.src d.cls) :
    m.cls = d.cls ∧ AllowedLeakage.SymbolicName.pkn m = AllowedLeakage.SymbolicName.pkn d ∧ m.grp = d.grp := by
  cases q : X.src m.cls with
  | adv => exact absurd q s
  | out r t => have := w.srcO m r t a q; have := w.srcO d r t b (e ▸ q); simp_all
  | fee r => have := w.srcF m r a q; have := w.srcF d r b (e ▸ q); simp_all
theorem psi_src (w : X.WF) {m d : Nt} (a : X.sc m) (b : X.sc d) (s : X.src m.cls ≠ .adv) (s' : X.src d.cls ≠ .adv)
    (e : X.psi m.cls = X.psi d.cls) : X.src m.cls = X.src d.cls := by
  rw [(w.hon _ s).1, (w.hon _ s').1] at e; have e := val_inj _ e
  cases p : X.src m.cls <;> cases q : X.src d.cls <;> simp [p, q, LeakWd.psiN] at e s s' ⊢
  · obtain ⟨rfl, e⟩ := e
    exact ⟨rfl, by simpa using w.ci _ _ _ (w.srcO m _ _ a p).2.1 (w.srcO d _ _ b q).2.1 e⟩
  · exact e.1
theorem nk_inj {k k' : Option Acct} (e : AllowedLeakage.SymbolicName.nk k = AllowedLeakage.SymbolicName.nk k') : k = k' := by
  rcases k with _ | ⟨p, j⟩ <;> rcases k' with _ | ⟨q, i⟩ <;> simp [AllowedLeakage.SymbolicName.nk, H, Term.ofList, Int.natCast_inj] at e ⊢ <;> exact e
/-- Names in the design repeat exactly when the words of the allowed leakage do. -/
theorem PoolWd.iff (w : X.WF) {x y u v} (a : PoolWd X x u) (b : PoolWd X y v) : x = y ↔ u = v := by
  cases a with
  | @cm m s n => cases b with
    | @cm d s' n' =>
      simp only [LeakWd.cmN, AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.rcm, AllowedLeakage.SymbolicName.clW, Ix.cm.injEq, VH, H_inj, List.cons.injEq, Term.num.injEq, Term.coin.injEq, Int.natCast_inj]
      refine ⟨fun e => ?_, fun e => ?_⟩
      · have := same_src w s s' n (psi_src w s s' n n' e.2.2.1)
        simp [this, uu_inj (w.bnd _ s) (w.bnd _ s') e.2.2.2]
      · have := same_src w s s' n (by rw [e.2.2.2.1.2])
        simp [(pkn_inj X this.2.1).2, this, e.2.1]
    | _ => simp [LeakWd.cmN, LeakWd.nfN, AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.pad, AllowedLeakage.SymbolicName.nf]
  | @pad r t s n => cases b with
    | @pad r' t' s' n' =>
      refine ⟨fun e => ?_, fun e => ?_⟩
      · injection e with e1 e2; subst e1; have := w.ci _ _ _ n n' e2; injection this with this; rw [this]
      · simp [AllowedLeakage.SymbolicName.pad, AllowedLeakage.SymbolicName.clW] at e
        have p := w.out r t s n.1 n.2; rw [e.2.2.1, w.out r' t' s' n'.1 n'.2] at p; injection p with p q; rw [p, q]
    | _ => simp [LeakWd.cmN, LeakWd.nfN, AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.pad, AllowedLeakage.SymbolicName.nf]
  | @nf m e s k l => cases b with
    | @nf d e' s' k' l' =>
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 k; obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 k'
      simp only [LeakWd.nfN, AllowedLeakage.SymbolicName.nf, AllowedLeakage.SymbolicName.clW, Ix.nf.injEq, VH, H_inj, List.cons.injEq, Term.num.injEq, Term.coin.injEq, Int.natCast_inj]
      refine ⟨fun q => ?_, fun q => ?_⟩
      · have ab : m.key = d.key := by
          rw [ha, hb] at q ⊢; simp at q
          rw [Prod.ext q.1 q.2.1]
        simp [ab, w.cls m d s s' ab q.2.2.1 q.2.2.2.1, uu_inj l l' q.2.2.2.2]
      · simp [nk_inj q.2.1, q.2.2.1.2, q.2.2.2.1]
    | _ => simp [LeakWd.cmN, LeakWd.nfN, AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.pad, AllowedLeakage.SymbolicName.nf]

def On (A : Al) (k : Nat) : Prop := ∃ d d', A.nt d d' ∧ d.cls = k
def Kn (A : Al) (a : Acct) : Prop := (∃ a', A.ky 2 a a') ∨ ∃ p', A.pa a.1 p'
macro "invj " h:ident e:ident : tactic => `(tactic| (cases $h:ident <;>
  (try simp only [LeakWd.g0, LeakWd.g1, LeakWd.cmN, LeakWd.nfN, LeakWd.psiN, LeakWd.rcmN, kyN] at $e:ident) <;> (try split at $e:ident) <;> (try contradiction)))
theorem hid_of {y : Ix} (n : ∀ x x', M X Y A x x' → x = y → False) : Hid (fK X Y A) y := fun x e => n _ _ x.2 e
theorem hid_seed {p} (n : ∀ p', ¬A.pa p p') : Hid (fK X Y A) (.seed p) := hid_of fun x x' m e => by
  invj m e
  injection e with e; subst e; exact n _ ‹_›
theorem hid_au {p} (n : ∀ p', ¬A.ac p p') : Hid (fK X Y A) (.au p) := hid_of fun x x' m e => by
  invj m e
  injection e with e; subst e; exact n _ ‹_›
theorem hid_atom {x : Nat × Nat} (n : ∀ x', ¬A.atm x x') : Hid (fK X Y A) (.atom x.1 x.2) := hid_of fun _ _ m e => by
  invj m e
  injection e with e1 e2; rw [← Prod.ext e1 e2] at n; exact n _ ‹_›
variable (h : Hy X Y A)
include h
theorem kyN_inj {l l' a a' b} (p : A.ky l a a') (q : l' ≤ 3) (e : kyN l a = kyN l' b) : l = l' ∧ a = b := by
  have := h.g.ky _ _ _ p
  have c : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  have c' : l' = 0 ∨ l' = 1 ∨ l' = 2 ∨ l' = 3 := by omega
  have k : a.1 = b.1 ∧ a.2 = b.2 → a = b := fun e => Prod.ext e.1 e.2
  rcases c with rfl | rfl | rfl | rfl <;> rcases c' with rfl | rfl | rfl | rfl <;> simp [kyN] at e <;> exact ⟨rfl, k e⟩
theorem hid_ky {l a} (b : l ≤ 3) (n : ∀ a', ¬A.ky l a a') : Hid (fK X Y A) (kyN l a) := hid_of fun x x' m e => by
  cases m with
  | ky k => obtain ⟨rfl, rfl⟩ := kyN_inj h k b e; exact n _ k
  | hk k => simp only [kyN] at e; split at e <;> simp at e
  | _ => simp only [LeakWd.g0, LeakWd.g1, LeakWd.cmN, LeakWd.nfN, LeakWd.psiN, LeakWd.rcmN, kyN] at e <;> split at e <;> (try split at e) <;> contradiction
theorem hid_rk {r j} (l : j < X.c r) (n : ∀ r' j', ¬A.lk r j r' j') : Hid (fK X Y A) (.rk r (X.ci r (.z j))) := hid_of fun x x' m e => by
  invj m e
  rename_i f; injection e with e1 e2; subst e1
  have := h.wx.ci _ (.z _) (.z _) (h.g.cl _ _ _ _ (h.g.lk _ _ _ _ f).1).1 l e2; injection this with this; subst this; exact n _ _ f
omit h in
theorem hid_ck {r} (n : ∀ r', ¬A.kf r r') : Hid (fK X Y A) (.ck r) := hid_of fun x x' m e => by
  invj m e
  injection e with e; subst e; exact n _ ‹_›
theorem hid_co {r q} (o : X.ok r q) (n : if q = .rf then X.hf r = true ∧ ¬On A (X.pl r).chg.cls else
    ∀ r', A.op r r' → (∃ t, q = .bo t ∧ ¬A.prs r r') ∨ (q = .tm ∧ ¬A.pf r r')) (n' : ∀ t r' t', q = .th t → ¬A.cd r t r' t') :
    HC (fK X Y A) r (X.ci r q) := by
  refine ⟨hid_of fun x x' m e => ?_, hid_ck fun r' f => ?_⟩
  · invj m e
    · rename_i f; injection e with e1 e2; subst e1
      exact n' _ _ _ (h.wx.ci _ (.th _) _ (h.g.am _ _ _ _ (h.g.cd _ _ _ _ f).1).2 o e2).symm f
    · rename_i f o' a b; injection e with e1 e2; subst e1; obtain rfl := h.wx.ci _ _ _ o' o e2
      rw [if_neg a] at n; rcases n _ f with ⟨t, e, n⟩ | ⟨e, n⟩
      · exact n (b.1 ⟨t, e⟩)
      · exact n (b.2 e)
    · rename_i m m' f _ _ _ r1 s; injection e with e1 e2; subst e1
      obtain rfl := h.wx.ci _ .rf _ trivial o e2
      exact (if_pos rfl ▸ n :).2 ⟨m, m', f, (h.wx.srcF m _ (h.g.nt _ _ f).1 s).2.1⟩
  · obtain ⟨a, b, c⟩ := kf_op h f
    split at n
    · exact n.2 ⟨_, _, (h.g.op _ _ c).1 n.1, rfl⟩
    · rcases n _ c with ⟨_, _, n⟩ | ⟨_, n⟩
      · exact n b
      · exact n a
theorem hid_co' {r q} (o : X.ok r q) (a : q ≠ .rf ∧ ∀ t, q ≠ .th t) (n : ∀ r', ¬A.op r r') : HC (fK X Y A) r (X.ci r q) :=
  hid_co h o (by rw [if_neg a.1]; exact fun r' f => absurd f (n r')) fun t _ _ e => absurd e (a.2 t)
theorem nk_hid {a : Acct} (n : ¬Kn A a) : Hid (fK X Y A) (.seed a.1) ∧ Hid (fK X Y A) (.key a.1 2 a.2) :=
  ⟨hid_seed fun p' f => n (.inr ⟨p', f⟩), hid_ky h (l := 2) (by omega) fun a' f => n (.inl ⟨a', f⟩)⟩
/-- A class that is not opened keeps rcm secret, or its key is not known at all. -/
theorem sec_rcm {m : Nt} (s : X.sc m) (n : ¬On A m.cls) : Sec (X.fr (fK X Y A)) (X.rcm m.cls) ∨
    ∃ a, m.key = some a ∧ (∀ a', ¬A.ky 0 a a') ∧ ¬Kn A a := by
  have s0 : X.src m.cls ≠ .adv := fun e => by obtain ⟨d, d', f, c, _⟩ := h.g.adv m s e; exact n ⟨d, d', f, c⟩
  rw [(h.wx.hon _ s0).2]
  cases q : X.src m.cls with
  | adv => exact absurd q s0
  | fee r =>
    simp only [LeakWd.rcmN, q]
    have := hid_co h (q := .rf) trivial (by rw [if_pos rfl, ← (h.wx.srcF m r s q).2.1]; exact ⟨(h.wx.srcF m r s q).2.2.2.2, n⟩) (by simp)
    exact .inl (closed_sec h.g.fresh (y := .co _ _) this.2 this.1)
  | out r t =>
    have on : ∀ {d d'}, A.nt d d' → X.src d.cls ≠ .adv → X.psi d.cls ≠ X.psi m.cls := fun {d d'} f s1 e =>
      n ⟨d, d', f, (same_src h.wx (h.g.nt _ _ f).1 s s1 (psi_src h.wx (h.g.nt _ _ f).1 s s1 s0 e)).1⟩
    have hd : Hid (fK X Y A) (.rcm (.coin (X.sd m.cls).1 (X.sd m.cls).2) (X.psi m.cls)) := hid_of fun x x' k e => by
      invj k e
      rename_i d d' f s1 _ _ _ _ _; injection e with _ e; exact on f s1 e
    simp only [LeakWd.rcmN, q]
    by_cases a : ∃ x', A.atm (X.sd m.cls) x'
    · obtain ⟨x', a⟩ := a
      by_cases b : ∃ r' t' e, A.pr r t r' t' e
      · obtain ⟨a, k, p, q⟩ := ((h.g.sd m r t x' s q a).2 b).resolve_left n
        exact .inr ⟨a, k, p, fun z => z.elim (fun ⟨a', f⟩ => p a' ((h.g.ky _ _ _ f).2.2 rfl)) fun ⟨p', f⟩ => q p' f⟩
      · obtain ⟨_, o, c, _⟩ := h.wx.srcO m r t s q
        have e0 := (h.wx.hon _ s0).1; rw [q] at e0
        refine .inl (hid_sec (y := .rcm _ _) (opq_H (words _ _) (t := X.psi m.cls) ?_ (by simp)) hd)
        rw [e0]
        refine closed_sec h.g.fresh (y := .pad _ _) (hid_co' h o (by simp) fun r' f => n ⟨_, _, ((h.g.op _ _ f).2.2.2.2 t o.1).2.1, c.symm⟩) (hid_of fun x x' k e => ?_)
        cases k with
        | clW f s1 _ => exact on f s1 (by rw [(h.wx.hon _ s1).1, e, e0]; rfl)
        | @g1 r1 t1 _ _ _ f =>
          unfold LeakWd.g1 at e; cases z : (X.at_ r1 t1).spend <;> simp [z, LeakWd.nfN] at e
          obtain ⟨rfl, e⟩ := e
          have := h.wx.ci _ (.s _) _ ⟨(h.g.am _ _ _ _ (h.g.pr _ _ _ _ _ f).1).2, z⟩ o e; injection this with this; subst this
          exact b ⟨_, _, _, f⟩
        | _ => (try simp only [LeakWd.g0, LeakWd.cmN, LeakWd.nfN, LeakWd.rcmN, kyN] at e) <;> (try split at e) <;> contradiction
    · exact .inl (closed_sec h.g.fresh (y := .rcm _ _) (hid_sec (y := .atom _ _) opq_coin (hid_atom fun x' f => a ⟨x', f⟩)) hd)
theorem closed_cm {m : Nt} (s : X.sc m) (n : ¬On A m.cls) : Closed X.toWd (fK X Y A) (X.cmN m) := by
  rcases sec_rcm h s n with q | ⟨a, k, p, q⟩
  · exact .inl q
  · refine .inr ?_; simp only [LeakWd.pkw, k]
    exact closed_sec h.g.fresh (y := .pk _ _) (nk_hid h q) (hid_ky h (l := 0) (by omega) p)
theorem closed_nf {m : Nt} {a e} (s : X.sc m) (k : m.key = some a) (n : ¬(On A m.cls ∧ Kn A a)) : Closed X.toWd (fK X Y A) (X.nfN m e) := by
  simp only [LeakWd.nfN, k, Option.getD_some, Closed]
  by_cases q : Kn A a
  · rcases sec_rcm h s fun o => n ⟨o, q⟩ with p | ⟨b, k', _, p⟩
    · exact .inr p
    · rw [k] at k'; injection k' with k'; exact absurd (k' ▸ q) p
  · exact .inl (nk_hid h q)
end LedgerRules.Priv.PlanLayout

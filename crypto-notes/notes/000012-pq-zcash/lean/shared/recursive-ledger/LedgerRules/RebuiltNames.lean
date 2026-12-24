import LedgerRules.ShownClosedWords
/-! Toward simK (in StaticEquivalenceTransfer): which words are rebuilt. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
variable {X Y : LeakWd} {A : Al}
theorem rkH (g : Nat) {xs ys} (h : All2 (RK X Y A) xs ys) : RK X Y A (H g xs) (H g ys) := (blt_H g h).rel
theorem bkH (g : Nat) {xs ys} (h : All2 (RK X Y A) xs ys) : BK X Y A (H g xs) (H g ys) := blt_H g h
theorem rkn (a b : U) : RK X Y A (n2 a b) (n2 a b) := rel_num _
theorem all2_map {R : β → γ → Prop} {f : α → β} {g : α → γ} : ∀ {l : List α}, (∀ x ∈ l, R (f x) (g x)) → All2 R (l.map f) (l.map g)
  | [], _ => .nil | _ :: _, h => .cons (h _ (by simp)) (all2_map fun x m => h x (by simp [m]))
theorem all2_snoc {R : β → γ → Prop} {l m a b} (h : All2 R l m) (k : R a b) : All2 R (l ++ [a]) (m ++ [b]) := by
  induction h with | nil => exact .cons k .nil | cons p _ ih => exact .cons p ih
theorem bk_key {p p'} (s : A.pa p p') (k j : Nat) : BK X Y A (keyT p k j) (keyT p' k j) :=
  bkH _ (.cons (rkH _ (.cons (rk_M (.pa s)) (.cons (rel_num _) (.cons (rel_num _) .nil)))) (.cons (rel_num _) (.cons (rel_num _) .nil)))
theorem bk_au {p p'} (s : A.pa p p') : BK X Y A (auT p) (auT p') := bkH _ (.cons (rkH _ (.cons (rk_M (.pa s)) .nil)) .nil)
theorem bk_o {p p'} (s : A.pa p p') (j : Nat) : BK X Y A (oT p j) (oT p' j) := bkH _ (.cons (bk_au s).rel (.cons (bk_key s _ _).rel .nil))
variable (h : Hy X Y A)
include h
theorem bk_cm {d d' m m' : Nt} (a : A.nt d d') (c : d.cls = m.cls) (k : AllowedLeakage.SymbolicName.pkn d = AllowedLeakage.SymbolicName.pkn m) (c' : d'.cls = m'.cls) (k' : AllowedLeakage.SymbolicName.pkn d' = AllowedLeakage.SymbolicName.pkn m')
    (v : m.v = m'.v) : BK X Y A (X.val (X.cmN m)) (Y.val (Y.cmN m')) := by
  obtain ⟨p, q, s, _⟩ := nt_rel h a
  simp only [c, (pkn_inj X k).2, c', (pkn_inj Y k').2] at p q s
  simp only [LeakWd.cmN, Wd.val, cmT, kT, v]
  exact bkH _ (.cons (rkH _ (.cons q (.cons s .nil))) (.cons p (.cons (rkn _ _) .nil)))
theorem kn_rel {a} (k : Kn A a) : ∃ a' : Acct, RLeak X Y A (AllowedLeakage.SymbolicName.nk (some a)) (AllowedLeakage.SymbolicName.nk (some a')) ∧ (∀ b, A.ky 0 a b → b = a') ∧
    RK X Y A (keyT a.1 2 a.2) (keyT a'.1 2 a'.2) ∧ RK X Y A (oT a.1 a.2) (oT a'.1 a'.2) := by
  rcases k with ⟨a', k⟩ | ⟨p', s⟩
  · exact ⟨a', rt (.ky k), fun b f => ky_fun h f ((h.g.ky _ _ _ k).2.2 rfl), rk_M (.ky k), rk_M (.ky ((h.g.ky _ _ _ k).2.1 (by omega)))⟩
  · exact ⟨(p', a.2), rl_ky h s 2 a.2, fun b f => pa_ky h s f, (bk_key s _ _).rel, (bk_o s _).rel⟩
theorem bk_co {r r' q} (f : A.kf r r') (o : X.ok r q) : BK X Y A (X.val (.co r (X.ci r q))) (Y.val (.co r' (Y.ci r' q))) :=
  bkH _ (.cons (rk_M (.ck f)) ((h.g.kf _ _ f).2 q o))
theorem rk_rho {r r'} (f : RhoOK X Y A r r') : RK X Y A (X.rho r) (Y.rho r') := by
  unfold RhoOK at f; cases p : X.rs r <;> cases q : Y.rs r' <;> simp only [p, q] at f
  · exact f
  · rw [(h.wx.rho _ _ p).2, (h.wy.rho _ _ q).2]; exact rk_M (.rho f)
theorem bk_rho {r r'} (f : A.op r r') (o : X.rs r = some r) : BK X Y A (X.val (.rho r (X.ci r .tr))) (Y.val (.rho r' (Y.ci r' .tr))) := by
  obtain ⟨_, g, _, c, a⟩ := h.g.op _ _ f
  have p := h.wx.gr r o; have q := h.wy.gr r' (ok_symm (q := .tr) h.wx h.g f o)
  refine bkH _ (.cons (rk_M (.co (q := .tr) f o (by simp) (by simp))) (.cons ?_ .nil))
  rw [← g] at q; cases e : X.gnd r <;> simp only [e] at p q
  · rw [p, q, c]; exact rkH _ (.cons (rel_num _) .nil)
  · rw [p.2, q.2]; exact (bk_cm h (a _ p.1).2.1 rfl rfl rfl rfl (h.g.nt _ _ (a _ p.1).2.1).2.1).rel
theorem bk_pad {r r' t} (f : A.op r r') (o : X.ok r (.s t)) : BK X Y A (X.val (.pad r (X.ci r (.s t)))) (Y.val (.pad r' (Y.ci r' (.s t)))) :=
  bkH _ (.cons (rk_rho h (op_rho h.wx h.g f)) (.cons (rk_M (.co f o (by simp) (by simp))) .nil))
theorem bk_a {r r' t t'} (m : A.am r t r' t') (s : (X.at_ r t).spend = (Y.at_ r' t').spend) (a : A.nt (X.at_ r t).n (Y.at_ r' t').n)
    (th : RK X Y A (X.co r (X.ci r (.th t))) (Y.co r' (Y.ci r' (.th t')))) :
    BK X Y A (X.val (.a r (X.ci r (.th t)))) (Y.val (.a r' (Y.ci r' (.th t')))) := by
  have c := (bk_cm h a rfl rfl rfl rfl (h.g.nt _ _ a).2.1).rel
  have p := h.wx.act r t (h.g.am _ _ _ _ m).2; have q := h.wy.act r' t' (h.g'.am _ _ _ _ m).2
  generalize X.val (X.cmN _) = u at c p; generalize Y.val (Y.cmN _) = u' at c q
  simp only [Wd.val, p, q, ← s]; split <;> exact bkH _ (.cons th (.cons c .nil))
theorem bk_rk {r r' j} (f : A.op r r') (l : j < X.c r) : BK X Y A (X.val (.rk r (X.ci r (.z j)))) (Y.val (.rk r' (Y.ci r' (.z j)))) := by
  have c := c_eq h.g f
  have p := h.wx.cell r j l; have q := h.wy.cell r' j (c ▸ l)
  have sl : Y.slots j = X.slots j := by simp [LeakWd.slots, h.g.C]
  have z : RK X Y A (X.co r _) (Y.co r' _) := rk_M (.co (q := .z j) f l (by simp) (by simp))
  simp only [Wd.val, Wd.rk, Wd.al, p, q, sl, ← (h.g.op _ _ f).2.2.1.2.2.1]
  refine bkH _ (.cons (rkH _ (.cons z (.cons (rel_num _) .nil))) (all2_map fun t m => ?_))
  simp only [LeakWd.hdl]; split
  · rename_i s
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ((h.wx.scA r t (h.g.op _ _ f).2.2.1.1 s.1).2 s.2)
    have s' := (sp_iff h.g f).1 s
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((h.wy.scA r' t (h.g'.op _ _ f).2.2.1.1 s'.1).2 s'.2)
    rw [if_pos s', ha, hb]; exact rk_M (.ky (((h.g.op _ _ f).2.2.2.2 t s.1).2.2.1 a b s.2 ha hb))
  · rename_i s; rw [if_neg (mt (sp_iff h.g f).2 s)]
    refine rk_M (.oo f ⟨?_, s⟩)
    simp only [LeakWd.slots, List.mem_map, List.mem_range] at m; obtain ⟨i, hi, rfl⟩ := m
    have := Nat.mul_le_mul_right X.C (Nat.succ_le_of_lt l); rw [Nat.succ_mul] at this; omega
theorem bk_A {r r' j j'} (f : A.lk r j r' j') : BK X Y A (X.val (.A r (X.ci r (.z j)))) (Y.val (.A r' (Y.ci r' (.z j')))) := by
  obtain ⟨c, ro, nu, sl⟩ := h.g.lk _ _ _ _ f; have sl' := (h.g'.lk _ _ _ _ f).2.2.2
  have k := h.g.cl _ _ _ _ c; have k' := h.g'.cl _ _ _ _ c
  have p := h.wx.cell r j k.1; have q := h.wy.cell r' j' k'.1
  have rk : RK X Y A (X.rk r _) (Y.rk r' _) := rk_M (.rk f)
  show BK X Y A (H _ [_, (X.cell _ _).2.2]) (H _ [_, (Y.cell _ _).2.2])
  simp only [p, q, LeakWd.slots, List.map_map, ← h.g.C, nu] at sl' ⊢
  refine bkH _ (.cons rk (.cons (rkH _ (.cons (rkH _ (all2_snoc (all2_map fun i m => ?_) ?_)) (.cons (rk_rho h ro) (.cons (rel_num _) .nil)))) .nil))
  · have m := List.mem_range.1 m
    simp only [LeakWd.aw, Function.comp]; split
    · rename_i s; rw [if_pos (h.g'.am _ _ _ _ (sl i m s)).2]; exact rk_M (.a (sl i m s))
    · rename_i s; rw [if_neg fun s' => s (h.g.am _ _ _ _ (sl' i m s')).2]; exact rkn _ _
  · split
    · rename_i s; have := k.2.2 s; rw [if_pos ⟨this.2, (h.g'.fe _ _ this.1).2.1⟩]; exact rk_M (.aF ⟨this.1, _, _, f⟩)
    · rename_i s; rw [if_neg fun s' => s ⟨(k'.2.2 s').2, (h.g.fe _ _ (k'.2.2 s').1).2.1⟩]; exact rkn _ _
/-- a pool word is closed on the left or rebuilt on both sides -/
theorem poolWd_half {x y u u'} (a : PoolWd X x u) (b : PoolWd Y y u') (t : RLeak X Y A u u') :
    BK X Y A (X.val x) (Y.val y) ∨ Closed X.toWd (fK X Y A) x := by
  cases a with
  | @cm m s n =>
    by_cases o : On A m.cls
    · obtain ⟨d, d', f, c⟩ := o
      obtain ⟨_, k, g⟩ := same_src h.wx (h.g.nt _ _ f).1 s (c ▸ n) (by rw [c])
      have e := tfun h t (rl_cm h f c k g)
      cases b <;> simp [AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.pad, AllowedLeakage.SymbolicName.nf, AllowedLeakage.SymbolicName.clW, Int.natCast_inj] at e
      exact .inl (bk_cm h f c k e.2.2.1.symm e.2.1.symm e.1.symm)
    · exact .inr (closed_cm h s o)
  | @pad r i s n =>
    by_cases o : ∃ r', A.op r r'
    · obtain ⟨r', f⟩ := o
      obtain ⟨_, a, _⟩ := (h.g.op _ _ f).2.2.2.2 i n.1
      have e := tfun h t (rtH 5 (.cons (rtn _) (.cons (nt_rel h a).2.2.2 (.cons (rt (.clW a)) (.cons (rt (.rcm a)) .nil)))))
      rw [(h.g.nt _ _ a).2.1] at e
      rw [(b.iff h.wy (.pad (h.g'.op _ _ f).2.2.1.1 (ok_symm h.wx h.g f n))).2 e]
      exact .inl (bk_pad h f n)
    · exact .inr (hid_co' h n (by simp) fun r' f => o ⟨r', f⟩)
  | @nf m e s k l =>
    obtain ⟨a, k⟩ := Option.isSome_iff_exists.1 k
    by_cases o : On A m.cls ∧ Kn A a
    · obtain ⟨⟨d, d', f, c⟩, o⟩ := o
      obtain ⟨a', p, _, q1, q2⟩ := kn_rel h o
      have z := rtH 7 (.cons p (.cons (rt (X := X) (Y := Y) (.clW f)) (.cons (rtn e) .nil)))
      have z := tfun h t (by simpa [AllowedLeakage.SymbolicName.nf, AllowedLeakage.SymbolicName.clW, k, c] using z)
      obtain ⟨p1, p2, _⟩ := nt_rel h f
      cases b <;> simp [AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.pad, AllowedLeakage.SymbolicName.nf, AllowedLeakage.SymbolicName.clW, Int.natCast_inj] at z
      simp only [LeakWd.nfN, Wd.val, mkT, k, nk_inj z.1, z.2.1, z.2.2, ← c, Option.getD_some]
      exact .inl (bkH _ (.cons (rkH _ (.cons q1 (.cons q2 (.cons p2 (.cons p1 .nil))))) (.cons (rkn _ _) (.cons (rkn _ _) .nil))))
    · exact .inr (closed_nf h s k o)
end LedgerRules.Priv.PlanLayout

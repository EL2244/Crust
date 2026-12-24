import LedgerRules.PassiveAnchors
import LedgerRules.ListedLedgerLeak
import LedgerRules.ListedLeak
/-! pasU, pasF with lists: one matching for views and listed nullifiers. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim.NullifierLists
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.TallyMatch LedgerRules.Priv.PassiveNames LedgerRules.Criterion LedgerRules.Lists
variable {lt lt' : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role} {g : CoreLeakView.Dial} {ep : Pol → List Nat}
theorem zs_plus {s x} : zs (plus ep roles s x) = zs s ++ x.map fun e => (row ep roles s e, .nil) := by
  rw [zs, zs, plus, List.zip_append (by simp), List.reverse_append]; congr 1
  rw [List.zip, List.reverse_zipWith (by simp), List.reverse_reverse, List.reverse_replicate]; induction x <;> simp [List.replicate_succ, *]
theorem h_plus {s : CoreLeakView.S} {x l} (h : l = s.t.out.reverse.foldl hstep [1]) : l = (plus ep roles s x).t.out.reverse.foldl ListEvents.hstep [1] := by
  rw [plus, List.reverse_append, List.reverse_reverse, List.foldl_append]; erw [← h]; clear h
  induction x with | nil => rfl | cons e _ i => rw [List.map_cons, List.foldl_cons]; unfold row; split <;> exact i
def Ep (ep : Pol → List Nat) : Prop := (∀ p q, p.mode = 0 → kyP p = kyP q → ep p = ep q) ∧ ∀ p, ∀ j ∈ ep p, j < p.hi
def nfW (a : Acct) (m : Note Term) (j : Nat) : Term := H DomainTagNumber.nf [mkT a.1 a.2 m.rcm m.psi, n2 0 0, n2 (uu j) 0]
def RW (ep : Pol → List Nat) (C : List LedgerRules.Role) (S : Term → Term → Prop) (u : World (cD lt P two Kc)) (u' : World (cD lt' P two Kc)) (e e' : Ev) : Prop :=
  match shownA C e, shownA C e' with
  | none, none => True
  | some (a, i, p), some (a', i', p') => kyP p = kyP p' ∧ (p.mode = 0 → p.real = true → ∀ m m', noteAt u i = some m → noteAt u' i' = some m' → ∀ j ∈ ep p, C2 S (nfW a m j) (nfW a' m' j))
  | _, _ => False
theorem key_eq {p q : Pol} (m : p.mode = 0) (e : kyP p = kyP q) : q.mode = 0 ∧ p.lo = q.lo ∧ p.hi = q.hi ∧ p.birth = q.birth ∧ p.real = q.real ∧ p.decoys = q.decoys := by
  unfold kyP at e; rw [if_pos m] at e; split at e <;> simp only [Prod.mk.injEq] at e
  · refine ⟨‹_›, e.1, e.2.1, ?_⟩; have := e.2.2; revert this; cases p.birth <;> cases q.birth <;> cases p.real <;> cases q.real <;> simp <;> omega
  · omega
theorem rw_of (hP : P.Ok) (ee : Ep ep) {c : Cx} (hC : c.C = .chain :: roles) (o : c.on .sess = true) {u : World (cD lt P two Kc)} {u' : World (cD lt' P two Kc)} {s s' τ τ' e e'} (b : Br c u s τ) (b' : Br c.symm u' s' τ')
    (i : ((shownA roles e).all fun (a, i, pol) => pol.mode != 0 || (pol.decoys == 0 || !pol.det) && pol.hi < 2 ^ 64 && (CoreLeakView.ref s i).2 && (CoreLeakView.ref s i).1.key == some a) = true)
    (j : ((shownA roles e').all fun (a, i, pol) => pol.mode != 0 || (pol.decoys == 0 || !pol.det) && pol.hi < 2 ^ 64 && (CoreLeakView.ref s' i).2 && (CoreLeakView.ref s' i).1.key == some a) = true)
    (t : EvC c (row ep roles s e) (row ep roles s' e')) (t' : seen c.C (row ep roles s' e') = true → seen c.C (row ep roles s e) = true) : RW ep roles (RK c.X c.Y c.al) u u' e e' := by
  unfold RW; unfold row EvC at t; unfold row at t'; rw [hC] at t t'
  generalize shownA roles e = y at i t t' ⊢; generalize shownA roles e' = y' at j t t' ⊢
  rcases y with _ | ⟨a, n, p⟩ <;> rcases y' with _ | ⟨a', n', p'⟩
  · trivial
  · exact nomatch t' rfl
  · exact nomatch (t rfl).1
  obtain ⟨⟨d1, _, _, vs, z, k⟩, r⟩ := a2_1 (t rfl).2; have d2 := (a2_1 r).1.1
  simp only [ev, Doc.tup, Doc.list, dm_cons, num, o, if_true, dm_n, Int.natCast_inj] at d1 d2
  injection z with _ _ z1 z2
  have ky : kyP p = kyP p' := Prod.ext z1.symm (Prod.ext d1.2.2.1 d2.2.1)
  refine ⟨ky, fun md re m m' x x' l ml => ?_⟩
  have q := key_eq md ky
  rw [if_pos ⟨md, re⟩] at k; rw [if_pos ⟨q.1, q.2.2.2.2.1 ▸ re⟩, ← ee.1 p p' md ky] at z2; subst z2
  obtain ⟨_, mv, k⟩ := k _ (.head _); cases List.mem_singleton.1 mv
  simp [md] at i; simp [q.1] at j
  have nm := b.nm _ m ⟨n, Prod.ext rfl i.1.2, x⟩; have nm' := b'.nm _ m' ⟨n', Prod.ext rfl j.1.2, x'⟩
  have dg : ∀ {T : Nat → Nat → Prop} {l : List Nat}, All2 T l l → ∀ a ∈ l, T a a := fun {T l} h => by
    induction l with | nil => nofun | cons _ _ i => exact List.forall_mem_cons.2 ⟨(a2_1 h).1, i (a2_1 h).2⟩
  have := rk_M (X := c.X) (Y := c.Y) (.ls (dg (MoveVerdicts.unmap k) l ml _ _ l rfl rfl ⟨nm.1, by simp [i.2]⟩ ⟨nm'.1, by simp [j.2]⟩ (by have := ee.2 p l ml; omega)))
  rw [← nm.2, ← nm'.2]; simp only [LeakWd.nfN, i.2, j.2] at this; exact .base this
section
variable {w : World (cD lt P two Kc)} {s : CoreLeakView.S}
theorem kx {x X τ} {c : Cx} (hP : P.Ok) (wi : P.win.toNat = g.win) (W : Wk w s X) (v : Sim (symEnv accts roles lt) g w s τ)
    (e : c.X = X ∧ c.ix = ixK s ∧ c.rx = rxK τ ∧ c.on = CoreLeakView.on g ∧ c.T = CoreLeakView.lower g (plus ep roles s x) c.C) (q : s = CoreLeakView.run g x) (li : listed g roles x = true) : ListEvents.KX g (plus ep roles s x) c := by
  obtain ⟨rfl, hi, hr, on⟩ := e; have h := v.p
  refine ⟨on, ⟨h.ok.len, h.ok.got, fun y m => Nat.lt_of_lt_of_le (h.ok.src y m) (by simp [plus]),
      fun k n => let p := h.ok.plan k n; ⟨p.q, p.f, p.chg, p.cap, p.slot, p.act, p.ord⟩, h.ok.cred⟩, by simp [plus, v.ex], fun z m => ?_, W.wf, ⟨W.sk.1, W.sk.2.1, W.sk.2.2.1, W.sk.2.2.2.1, W.sk.2.2.2.2.1, hi⟩,
    fun r => ⟨(W.so r).1, (W.so r).2.1, (W.so r).2.2.1, (W.so r).2.2.2.1⟩, fun _ _ e => rxK_inj v.k.tau.2.1 (hr ▸ e), fun k u => ?_,
    fun y m => let ⟨a, b, _, d⟩ := W.seeds y m; ⟨a, b, fun j e => by rw [d, e]; rfl⟩, fun k r t e => ?_⟩
  · rw [zs_plus] at m; rcases List.mem_append.1 m with m | m
    · obtain ⟨_, _, a⟩ := MoveVerdicts.mem v.view z (List.mem_reverse.1 m); have := shn h a
      exact ⟨fun y u => by have := this.1 y u; cases y <;> first | exact this | exact this.elim, by have := this.2; cases e : z.2 <;> rw [e] at this <;> exact this⟩
    · obtain ⟨e, u, rfl⟩ := List.mem_map.1 m; have := List.all_eq_true.1 li e u
      unfold row; split
      · rename_i a i pol b; rw [b, ← q] at this
        refine ⟨List.forall_mem_cons.2 ⟨fun n m => ?_, List.forall_mem_singleton.2 trivial⟩, List.forall_mem_cons.2 ⟨id, List.forall_mem_singleton.2 id⟩⟩
        split at m
        · rename_i k; simp [k.1] at this; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append] at m
          obtain ⟨_, z, m⟩ := List.mem_flatMap.1 m; obtain ⟨_, _, rfl⟩ := List.mem_map.1 z; exact .inl ⟨i, Prod.ext (List.mem_singleton.1 m).symm this.1.2⟩
        · cases m
      · exact ⟨List.forall_mem_singleton.2 trivial, List.forall_mem_singleton.2 id⟩
  · obtain ⟨x, e⟩ := has_plan hP h u.1; obtain ⟨l, _, _, tf, gd, net⟩ := W.plan k x e
    obtain ⟨_, d, _, f, _⟩ := (h.more.plan k x e).frm; have M := (h.yes k x e).hd
    rw [(h.more.plan k x e).x1, wi, M.2.2.2.2.2.2.2.1, ← M.2.2.2.2.1, f.hd.2.2, show ({ d.hd with As := x.plan.q.hd.As } : Hd Term).vbal = _ from f.run.D.hd.1, ← M.2.2.1] at l
    exact ⟨tf, gd, fun t p => (l.own t p).1, net, (W.so _).2.2.2.2, l.nums⟩
  · rcases W.sd k r t e with ⟨i, b, m⟩ | ⟨i, j, b⟩ <;> injection b with b1 b2
    · exact .inr ⟨i, Prod.ext b1 b2, m⟩
    · exact .inl (by omega)
end
theorem pasU {w : World (cD lt P two Kc)} {w' : World (cD lt' P two Kc)} (D : DialOk g P)
    (a : One accts roles g w) (b : One accts roles g w') {τ τ'} (v : SimE accts roles g w τ) (v' : SimE accts roles g w' τ')
    (hk : w.hkeys = w'.hkeys ∧ ∀ k ∈ w.hkeys, Gnd k) (ee : Ep ep) (ln : w.ev.length = w'.ev.length)
    (li : listed g roles w.ev.reverse = true) (li' : listed g roles w'.ev.reverse = true) (lk : LeakEq (leakL g ep roles w.ev.reverse) (leakL g ep roles w'.ev.reverse)) :
    ∃ S, BiU S ∧ ∀ l l' (u : World (cD l P two Kc)) (u' : World (cD l' P two Kc)), u.ev = w.ev → u'.ev = w'.ev → Same u w → Same u' w' →
      SimE accts roles g u τ → SimE accts roles g u' τ' → All2 (RW ep roles S u u') w.ev.reverse w'.ev.reverse ∧ All2 (Ent S u u') u.view u'.view := by
  obtain ⟨⟨_, r⟩, p, ag, _⟩ := a; obtain ⟨⟨_, r'⟩, p', ag', _⟩ := b
  obtain ⟨X, W⟩ := wk_of D.ok D.lay.1 v.p (run_inv r) p; obtain ⟨Y, W'⟩ := wk_of D.ok D.lay.1 v'.p (run_inv r') p'
  have d : DOk g := ⟨D.dial.2.1, D.dial.2.2.1, D.dial.2.2.2.2.2⟩
  obtain ⟨π0, B, m⟩ := dm_number lk; obtain ⟨p1, q1⟩ := dm_cons.1 m; obtain ⟨R, π, dl, sub⟩ := dl_of_dm (std_K d).1 B p1
  have k : ListEvents.KK g _ _ (ListEvents.mkCx g (plus ep roles (CoreLeakView.run g w.ev.reverse) w.ev.reverse) (plus ep roles (CoreLeakView.run g w'.ev.reverse) w'.ev.reverse) (.chain :: roles) X Y τ τ' R π π0) π0 :=
    ⟨d, dl, B, sub, q1, kx D.ok D.lay.2.1 W v ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl li, kx D.ok D.lay.2.1 W' v' ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl li',
      W.sk.2.2.2.2.2.1.trans W'.sk.2.2.2.2.2.1.symm, fun _ _ => .rfl, fun _ _ => ⟨.rfl, .rfl, id, fun _ _ => ⟨id, id⟩⟩, fun _ => ⟨.rfl, .rfl⟩⟩
  have gk : ∀ i, X.hk i = Y.hk i ∧ Gnd (X.hk i) := fun i => by
    rw [W.sk.2.2.2.2.2.2, W'.sk.2.2.2.2.2.2, hkW, hkW, ← hk.1, List.getD_eq_getElem?_getD]
    refine ⟨rfl, ?_⟩
    cases e : w.hkeys[i - 1]? with | none => exact .adv 0 | some x => exact hk.2 x (List.mem_of_getElem? e)
  have z : ∀ {t} {l : List Term}, .coin (3 * t) 0 ∈ l → ∃ x : Nat × Nat, .coin x.1 x.2 ∈ l ∧ x.1 % 3 = 0 := fun m => ⟨(_, _), m, Nat.mul_mod_right ..⟩
  obtain ⟨_, _, hy, al⟩ := ListEvents.lk_privacy k (fun i => (gk i).1 ▸ rel_cl (cl_mono nofun (gk i).2)) (fun i => (gk i).1 ▸ rel_cl (cl_mono nofun (gk i).2))
    (fun r => z (W.z r).choose_spec) (fun r => z (W'.z r).choose_spec) (by erw [(got_nil v.p rfl p).2, (got_nil v'.p rfl p').2]; exact .nil)
  obtain ⟨n, ht⟩ := ListEvents.ht_eq k (.head _) (h_plus ((run_h g _).2.2 (pasv_hon p) ag)) (h_plus ((run_h g _).2.2 (pasv_hon p') ag'))
  have rx : ∀ (τ : List Nat) (v t : Nat), τ[v]? = some t → rxK τ v = t := fun τ v t e => by simp [rxK, List.getD_eq_getElem?_getD, e]
  rw [zs_plus, zs_plus] at al
  have le : (zs (CoreLeakView.run g w.ev.reverse)).length = (zs (CoreLeakView.run g w'.ev.reverse)).length := by simp [zs, v.ex, v'.ex, out_len, ln]
  obtain ⟨al, rw⟩ := PlanLayout.all2_take al (zs (CoreLeakView.run g w.ev.reverse)).length
  rw [List.take_left, le, List.take_left] at al; rw [List.drop_left, le, List.drop_left] at rw
  have al := all2_rev al; simp only [zs, List.reverse_reverse] at al
  refine ⟨_, biu_rel (simK hy), fun l l' u u' e e' m m' x x' => ?_⟩
  unfold SimE at x x'; rw [e] at x; rw [e'] at x'
  have b := br_same D.lay.2.2 (br_of (c := ListEvents.mkCx g (plus ep roles (CoreLeakView.run g w.ev.reverse) w.ev.reverse) (plus ep roles (CoreLeakView.run g w'.ev.reverse) w'.ev.reverse) (.chain :: roles) X Y τ τ' R π π0)
    D.ok D.lay.1 v.p W rfl rfl (rx τ)) m ((got_nil x.p (by rw [e]) (e ▸ p)).1.trans (got_nil v.p rfl p).1.symm)
  have b' := br_same D.lay.2.2 (br_of (c := (ListEvents.mkCx g (plus ep roles (CoreLeakView.run g w.ev.reverse) w.ev.reverse) (plus ep roles (CoreLeakView.run g w'.ev.reverse) w'.ev.reverse) (.chain :: roles) X Y τ τ' R π π0).symm)
    D.ok D.lay.1 v'.p W' rfl rfl (rx τ')) m' ((got_nil x'.p (by rw [e']) (e' ▸ p')).1.trans (got_nil v'.p rfl p').1.symm)
  refine ⟨TallyMatch.MoveVerdicts.imp (MoveVerdicts.unmap rw) fun _ i _ j t => rw_of D.ok ee rfl rfl b b' (List.all_eq_true.1 li _ i) (List.all_eq_true.1 li' _ j) t.1 t.2.1,
    all2_three al x.view x'.view fun _ _ _ _ _ t i j Q hQ an => show_dp D.ok hy (ListEvents.stdK k) d.has b b'
      (fun _ _ e => hQ _ _ (.base e)) ⟨rfl, rfl, rfl⟩ rfl ht i j (fun a y y' e e' ib _ _ => ?_) t.1 t.2.1 t.2.2⟩
  have : y.1 = y'.1 := by rw [anc_ht x.k e, anc_ht x'.k e']; exact ht _
  exact ⟨this, an a y.1 _ _ e (this ▸ e') ib⟩
theorem dp_mono2 {R R' : Term → Term → Prop} {d d'} (h : DP R d d') : (∀ a ∈ d.words, ∀ b ∈ d'.words, R a b → R' a b) → DP R' d d' := by
  induction h with
  | w r => exact fun m => .w (m _ (.head _) _ (.head _) r)
  | n => exact fun _ => .n _ | nil => exact fun _ => .nil
  | cons _ _ i j => exact fun m => .cons (i fun a p b q => m a (List.mem_append_left _ p) b (List.mem_append_left _ q)) (j fun a p b q => m a (List.mem_append_right _ p) b (List.mem_append_right _ q))
  | set _ p i => exact fun m => .set (i fun a u b v => m a u b (let ⟨d, x, y⟩ := mem_words_list.1 v; mem_words_list.2 ⟨d, p.mem_iff.1 x, y⟩)) p
theorem pasF {w : World (cD lt P two Kc)} {w' : World (cD lt' P two Kc)} (D : DialOk g P) (a : Fol accts roles g w) (b : Fol accts roles g w') (k : w.hkeys = []) (k' : w'.hkeys = [])
    (ee : Ep ep) (ln : w.ev.length = w'.ev.length) (li : listed g roles w.ev.reverse = true) (li' : listed g roles w'.ev.reverse = true)
    (lk : LeakEq (leakL g ep roles w.ev.reverse) (leakL g ep roles w'.ev.reverse)) :
    ∃ S, BiU S ∧ ∀ l l' (u : World (cD l P two Kc)) (u' : World (cD l' P two Kc)), Fol accts roles g u → Fol accts roles g u' →
      u.ev = w.ev → u'.ev = w'.ev → Same u w → Same u' w' → All2 (RW ep roles S u u') w.ev.reverse w'.ev.reverse ∧
      ∀ S' (G : Term → Prop), BiU S' → (∀ a b, G a → G b → C2 S a b → C2 S' a b) → (∀ d ∈ u.view, ∀ a ∈ d.words, G a) → (∀ d ∈ u'.view, ∀ a ∈ d.words, G a) →
        StrictTotal l → StrictTotal l' → OrdPair l l' (C2 S') → All2 (DP (C2 S')) u.view u'.view := by
  have one : ∀ {l} {u : World (cD l P two Kc)}, Fol accts roles g u → One accts roles g u := fun a => ⟨a.reach, a.pas, a.agr, _, a.sim⟩
  obtain ⟨S, bu, k⟩ := pasU D (one a) (one b) a.sim b.sim ⟨k.trans k'.symm, by rw [k]; exact nofun⟩ ee ln li li' lk
  refine ⟨S, bu, fun l l' u u' x x' e e' m m' => ?_⟩
  have z := k l l' u u' e e' m m' (e ▸ x.sim) (e' ▸ x'.sim)
  exact ⟨z.1, fun S' G bu up y y' t t' o => (fill bu o t' ((one x).nl D.ok t) ((one x').nl D.ok t') (TallyMatch.MoveVerdicts.imp z.2 fun d i d' j k Q hQ an =>
    dp_mono2 (k (fun a b => G a → G b → Q a b) (fun a b c p q => hQ _ _ (up a b p q c)) fun a h x x' p q r _ _ => an a h x x' p q r) fun a p b q r => r (y d i a p) (y' d' j b q))).2⟩
end LedgerRules.Priv.DeliverySim.NullifierLists

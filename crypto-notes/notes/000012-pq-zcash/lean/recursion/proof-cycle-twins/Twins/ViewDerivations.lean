import Twins.LedgerDefinitions
import Twins.UnfoldingFromBudget
/-! Derivations from unfoldings; the extractor needs no app or free cell but the set-up's; chances of games with devices. -/
open Classical
namespace LazyTwins
theorem filterMap_map_eq {α β γ} {f : α → Option β} {g : β → γ} {h : α → γ} {l : List α}
    (e : ∀ a ∈ l, ∃ b, f a = some b ∧ g b = h a) : (l.filterMap f).map g = l.map h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨b, x, y⟩ := e a List.mem_cons_self
    simp [x, y, ih fun a m => e a (List.mem_cons_of_mem _ m)]
namespace Sys
variable {T : Ty} {S : Sys T} {D V D0 : L T}
theorem dt_head {n u t} (h : S.dt D n u = some t) : t.id = u.id ∧ t.rk = u.rk ∧ t.root = u.root := by
  cases n with
  | zero => cases h
  | succ n => obtain ⟨W, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨rfl, rfl, rfl⟩
/-- the node part of a derivation -/
theorem der_node {B n u W x} (tb : S.tab D u = some W) (va : S.valid ⟨u.id, u.rk, x⟩ W)
    (g : ∀ q ∈ S.pairs u.id (S.Lam u.id W), ∃ v ∈ B q.1, S.ok q.2 v) (al : S.allow u.id ((S.frame u.id W).kids.map (·.id)))
    (rk : ∀ c ∈ (S.frame u.id W).kids, c.rk ≤ u.rk)
    (ap : run B (S.app u.id W ((S.frame u.id W).kids.map (·.root))) = some u.root)
    (ks : ∀ c ∈ (S.frame u.id W).kids, ∃ t ∈ S.dt D n c, S.Der B t) : ∃ t ∈ S.dt D (n + 1) u, S.Der B t := by
  refine ⟨_, by simp only [dt, tb]; rfl, .mk va g ?_ (fun t m => ?_) ?_ fun t m => ?_⟩
  · rwa [filterMap_map_eq fun c m => let ⟨t, a, _⟩ := ks c m; ⟨t, a, (dt_head a).1⟩]
  · obtain ⟨c, m, e⟩ := List.mem_filterMap.1 m
    rw [(dt_head e).2.1]; exact rk c m
  · rwa [filterMap_map_eq fun c m => let ⟨t, a, _⟩ := ks c m; ⟨t, a, (dt_head a).2.2⟩]
  · obtain ⟨c, m, e⟩ := List.mem_filterMap.1 m
    obtain ⟨t', a, b⟩ := ks c m
    cases a.symm.trans e; exact b
theorem size_lt {c v e} (s : (c, v) :: D <:+ V) (p : S.parse c = some e) : S.size D < S.size V := by
  refine lt_of_lt_of_le ?_ (size_suf s)
  simp [size, List.countP_cons, cls_parse p, cls_free]
theorem Unf.der {ev} (k : S.Keys D) (h : Free ev D) {u} (x : S.Unf D u) {n z} (o : S.one u = some z)
    (l : S.size (older D z) < n) : ∃ t ∈ S.dt D n u, S.Der (get D) t := by
  induction x generalizing n z with
  | @mk u W z' f _ ih =>
    cases f.one.1.symm.trans o
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt l)
    obtain ⟨x, -, va, out, ho⟩ := f.valid
    have up := h.get_mono (older_suffix D z')
    refine der_node f.tab va (fun q m => let ⟨v, a, b, _⟩ := f.gates q m; ⟨v, up _ _ a, b⟩) ho.allow
      (fun c m => (ho.kid c m).1) (run_mono up f.app) fun c m => ?_
    have nl : S.leaf u.id = false := by
      cases l : S.leaf u.id with
      | false => rfl
      | true => rw [ho.leaf l] at m; cases m
    have a := (ho.kid c m).2
    rw [(f.words.2 nl).1] at a
    have a' := a
    simp only [ver, run_bind_some] at a'
    obtain ⟨κ, a', -⟩ := a'
    obtain ⟨y, v, μ, x, o, b, p, -⟩ := ver_one k ((run_mono up a').symm.trans (k.key _) ▸ a') a
    refine ih c m o (lt_of_lt_of_le ?_ (Nat.le_of_lt_succ l))
    rw [h.older_eq (older_suffix D z') b]
    exact size_lt (older_cons ((h.suffix (older_suffix D z')).get b)) p
theorem yields_of {acc : L T → Node T → Prop} (i : ∀ D u, S.Keys D → Free S.Ev D → acc D u → S.Settled D u)
    (H : S.Sound) : S.Yields acc S.Ev := by
  refine ⟨fun _ _ _ => .inl, fun D u n k h a l => ?_⟩
  obtain ⟨o, s, r⟩ := i D u k h a
  obtain ⟨z, v, m, x, e, b, p, -⟩ := ver_one k (k.key _) s.1
  exact (Settled.unf H k h ⟨o, s, r⟩).der k h e ((size_lt (older_cons (h.get b)) p).trans_le l)
/-- the unfolding theorem gives derivations -/
theorem yields (H : S.Sound) : S.Yields S.AccM S.Ev :=
  yields_of (fun _ _ K f ⟨_, _, _, m, r⟩ => .of_TVm K (freeClash f) m r) H
theorem clean (d : ∀ c, S.isApp c → S.parse c = none) (h : Free S.Clash D) : S.Clean (get D) := by
  have c : ∀ c, S.isApp c → S.cls c = .app := fun c i => by simp [cls, d c i, i]
  refine fun x v i g => ⟨fun z => h.at (get_mem g) (.inr (.inr ⟨c x i, z⟩)), fun x' v' i' g' e => ?_⟩
  exact congrArg Prod.fst (uniq h (get_mem g) (get_mem g') (by simp [c x i]) (by rw [c x i, c x' i']) e)
theorem Keys.const {ev} (k : S.Keys D) (h : Free ev D) : S.Const (get D) := fun _ m => h.get (k.cst m)

/-! The extractor gives on a view what it gives on the log. -/
theorem View.le {ev} (w : S.View V D) (h : Free ev D) (c v) (e : get V c = some v) : get D c = some v :=
  h.get (w.2.1 (get_mem e))
theorem View.keys {ev} (w : S.View V D) (h : Free ev D) : S.Keys D :=
  ⟨w.1.inj, fun d => run_mono (w.le h) (w.1.key d), fun _ m => w.2.1 (w.1.cst m)⟩
theorem View.get {ev} (w : S.View V D) (h : Free ev D) {c} (p : S.parse c ≠ none) : get V c = get D c := by
  cases e : LazyTwins.get V c with
  | some v => exact (w.le h c v e).symm
  | none =>
    cases e' : LazyTwins.get D c with
    | none => rfl
    | some v => exact absurd (w.2.2 _ (get_mem e') p) (get_none e v)
theorem find_sub (h : Free S.Clash D) (s : V ⊆ D) {c v e} (m : (c, v) ∈ V) (p : S.parse c = some e) :
    S.find V (e.cls, S.dg v) = some (e, v) := by
  induction V with
  | nil => cases m
  | cons q V ih =>
    unfold find; split_ifs with i
    · obtain ⟨i1, i2⟩ := Prod.mk.inj i
      have := uniq h (s m) (s List.mem_cons_self) (cls_parse p ▸ cls_free e) (by rw [cls_parse p, i1]) i2.symm
      subst this; simp [p]
    · refine ih (fun _ m => s (List.mem_cons_of_mem _ m)) ((List.mem_cons.1 m).resolve_left fun e => i ?_)
      subst e; rw [cls_parse p]
theorem View.find (w : S.View V D) (h : Free S.Clash D) : S.find V = S.find D := by
  funext x
  cases e : S.find D x with
  | some y =>
    obtain ⟨c, a, b, rfl⟩ := find_some (e := y.1) (v := y.2) e
    exact find_sub h w.2.1 (w.2.2 _ a (by simp [b])) b
  | none =>
    cases e' : S.find V x with
    | none => rfl
    | some y =>
      obtain ⟨c, a, b, rfl⟩ := find_some (e := y.1) (v := y.2) e'
      rw [find_mem h (w.2.1 a) b] at e; cases e
theorem View.ask {ev} (w : S.View V D) (h : Free ev D) {k} (e : Ent T) (hk : k = e.dom.bind S.ks) :
    run (LazyTwins.get V) (S.ask k e) = run (LazyTwins.get D) (S.ask k e) := by
  subst hk; unfold Sys.ask; split
  · rename_i c x; simp [w.get h (c := c) (by simp [parse_cell w.1 x])]
  · rfl
theorem run_test_eq {C V} (B B' : C → Option V) (p : Prop) : run B (test p) = run B' (test p) := by
  unfold test; split_ifs <;> rfl
theorem View.ver {ev} (w : S.View V D) (h : Free ev D) (u : Node T) :
    run (LazyTwins.get V) (S.ver S.reg u) = run (LazyTwins.get D) (S.ver S.reg u) := by
  have ch : ∀ d ms, run (LazyTwins.get V) (S.chain (S.ks d) d ms) = run (LazyTwins.get D) (S.chain (S.ks d) d ms) := by
    intro d ms
    induction ms with
    | nil => rfl
    | cons m ms ih => simp only [chain, run_bind, ih, run_ret, w.ask h (k := S.ks d) (.step d _ _ _) rfl]
  have pa : ∀ d c bs ss, run (LazyTwins.get V) (S.path (S.ks (.inl d)) d c bs ss) = run (LazyTwins.get D) (S.path (S.ks (.inl d)) d c bs ss) := by
    intro d c bs
    induction bs with
    | nil => exact fun _ => w.ask h (.leaf d c) rfl
    | cons b bs ih =>
      rintro (_ | ⟨s, ss⟩)
      · rfl
      · simp only [path, run_bind, ih, w.ask h (k := S.ks (.inl d)) (.node d _ _ _) rfl]
  have ea : ∀ d l, run (LazyTwins.get V) (each (S.opn (S.ks (.inl d)) d u) l) = run (LazyTwins.get D) (each (S.opn (S.ks (.inl d)) d u) l) := by
    intro d l
    induction l with
    | nil => rfl
    | cons q l ih => simp only [each, opn, run_bind, ih, pa, w.ask h (k := S.ks (.inl d)) (.root d _) rfl,
        run_test_eq (LazyTwins.get V) (LazyTwins.get D)]
  have st : run (LazyTwins.get V) (S.stm S.reg u.id u.rk u.root u.acc) = run (LazyTwins.get D) (S.stm S.reg u.id u.rk u.root u.acc) := by
    unfold stm; split_ifs
    · rfl
    · simp only [run_bind, run_ret, w.ask h (k := none) (.hdr ..) rfl]
  simp only [Sys.ver, run_bind, w.1.key, (w.keys h).key, Option.bind_some, st, ch, ea, run_ret,
    run_test_eq (LazyTwins.get V) (LazyTwins.get D)]
/-- **The extractor reads no app or free cell** but the set-up's. -/
theorem View.dt (w : S.View V D) (h : Free S.Clash D) (n) : S.dt V n = S.dt D n := by
  induction n with
  | zero => rfl
  | succ n ih => funext u; simp only [Sys.dt, tab, w.ver h, w.find h, ih]
end Sys

section
variable {C V Rq An St Sec Pub α β : Type} [Fintype V] {P : Prog C V α} {D : Log C V} {E F G : α → Log C V → Prop}
theorem prr_nonneg : 0 ≤ prr P D E := ex_nonneg fun _ _ => by split_ifs <;> norm_num
theorem prr_le_one [Nonempty V] : prr P D E ≤ 1 := ex_le fun _ _ _ => by split_ifs <;> norm_num
theorem prr_or (h : ∀ a L, Ends P D (some a) L → E a L → F a L ∨ G a L) : prr P D E ≤ prr P D F + prr P D G := by
  unfold prr; rw [← ex_add]
  refine ex_mono fun r L x => ?_
  cases r with
  | none => simp
  | some a =>
    have := h a L x
    by_cases e : E a L <;> by_cases f : F a L <;> by_cases g : G a L <;> simp_all
theorem prr_le_pr {E : Log C V → Prop} : prr P D (fun _ => E) ≤ pr P D E :=
  ex_mono fun r L _ => by by_cases e : E L <;> cases r <;> simp [e]
theorem Game.forger_calls (out : α → List (Rq × An) → Log C V → β) (A : Game C V Rq An α) {tr W l n}
    (h : A.Calls l n) : (A.forger out tr W).Calls l n := by
  induction A generalizing tr W l n with
  | ret a => trivial
  | call c k ih =>
    simp only [Game.forger, Game.Calls] at h ⊢
    split_ifs at h ⊢
    exacts [fun v => ih v (h v), ⟨h.1, fun v => ih v (h.2 v)⟩]
  | dev r k ih => exact fun a => ih a (h a)
theorem Game.cmp (dv : St → Rq → Prog C V (An × St)) (out : α → List (Rq × An) → Log C V → β)
    (I : Log C V → Log C V → Prop) (h1 : ∀ W D c v, I W D → get D c = some v → I ((c, v) :: W) D)
    (h2 : ∀ W D c v, I W D → get D c = none → I ((c, v) :: W) ((c, v) :: D))
    (h3 : ∀ W D s r x L, I W D → Ends (dv s r) D x L → I W L)
    {E : α × List (Rq × An) → Log C V → Prop} {F : β × List (Rq × An) → Log C V → Prop}
    (hs : ∀ a tr W D, I W D → E (a, tr) D → F (out a tr W, tr) D) (A : Game C V Rq An α) {s tr W D} (i : I W D) :
    prr (A.play dv s tr) D E ≤ prr ((A.forger out tr W).play dv s tr) D F := by
  unfold prr
  induction A generalizing s tr W D with
  | ret a =>
    have := hs a tr W D i
    simp only [Game.play, Game.forger, ex, Option.mem_def, Option.some.injEq, exists_eq_left']
    split_ifs <;> simp_all
  | call c k ih =>
    simp only [Game.play, Game.forger]
    cases e : get D c with
    | some v => rw [ex_old e, ex_old e]; exact ih v (h1 _ _ _ _ i e)
    | none => rw [ex_new e, ex_new e]; gcongr with v; exact ih v (h2 _ _ _ _ i e)
  | dev r k ih =>
    simp only [Game.play, Game.forger, ex_bind]
    refine ex_mono fun x L e => ?_
    cases x with
    | none => simp
    | some o => exact ih o.1 (h3 _ _ _ _ _ _ i e)
theorem setup_le [Nonempty V] [Fintype Sec] [Nonempty Sec] (su : Sec → Prog C V α) {g g1 g2 g3 : α → Log C V → ℝ}
    {κ : ℝ} (h0 : 0 ≤ κ) (h : ∀ s o D, Ends (su s) [] (some o) D → g o D ≤ κ + g1 o D + g2 o D + g3 o D) :
    setup su g ≤ κ + setup su g1 + setup su g2 + setup su g3 := by
  have c : (0 : ℝ) < Fintype.card Sec := by exact_mod_cast Fintype.card_pos
  have : κ = (∑ _s : Sec, κ) / Fintype.card Sec := by simp
  unfold setup
  rw [this, ← add_div, ← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  gcongr with s
  rw [← ex_const (P := su s) (D := []) κ, ← ex_add, ← ex_add, ← ex_add]
  refine ex_mono fun r D x => ?_
  cases r with
  | none => simpa using h0
  | some o => exact h s o D x
end
end LazyTwins

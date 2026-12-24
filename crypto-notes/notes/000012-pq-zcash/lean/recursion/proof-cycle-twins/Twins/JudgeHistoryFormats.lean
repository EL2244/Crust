import Twins.HistoryLastStep
/-! Unfolding for the judge with history formats: no λ, no record; their tables may have gates. -/
open Classical
noncomputable section
namespace LazyTwins
variable {T : Ty} {U : HTy}
/-- the table read at the entry p, a last step of the format, on the older log D -/
def HSys.endT (H : HSys T U) (S : Sys T) (D : Sys.L T) (p : T.C × T.V) : Option U.W := (H.parse p.1).bind fun e =>
  if e.1 = H.stp H.len then (H.pre S D H.len e.2).map fun t => H.Ext ((e.2, H.side S D H.len e.2, p.2) :: t) else none
namespace Sys
variable (S : Sys T) (Hs : List (HSys T U))
def regH : L T → List (T.C × T.Tst)
  | [] => []
  | p :: D => (Hs.filterMap fun H => (H.endT S D p).bind fun w =>
      (S.pairs H.hid (H.Lam w)).find? fun q => get (p :: D) q.1 = none) ++ regH D
/-- the event at nodes of history formats -/
def HistPair (D : L T) (c : T.C) (v : T.V) : Prop := ∃ q ∈ S.regH Hs D, q.1 = c ∧ S.ok q.2 v
def EvJ (D : L T) (c : T.C) (v : T.V) : Prop := S.EvHLast Hs D c v ∨ S.HistPair Hs D c v
/-- the judge on history proofs: concede at a failing table, refuse at a false pair -/
def judL : List (HSys T U × HNode T U) → L T → P T (Option (L T))
  | [], D => .ret (some D)
  | y :: l, D => match y.1.tab S D y.2 with
    | some w => if y.1.valid y.2.x w then
        (logged (each (fun q => .call q.1 fun v => test (S.ok q.2 v)) (S.pairs y.1.hid (y.1.Lam w))) D).bind fun r => judL l r.2
      else .ret none
    | none => .ret none
def judH : ℕ → Node T → JS T → P T (Option (JS T))
  | 0, _, _ => .ret none
  | n + 1, u, s => match run (get s.1) (S.ver S.reg u), S.tab s.1 u with
    | some o, some W => if (u.id, u.rk, o.1) ∈ s.2 then .ret (some s) else if S.Sat s.1 u W then
        (logged (each (fun q => .call q.1 fun w => test (S.ok q.2 w)) (S.pairs u.id (S.Lam u.id W))) s.1).bind fun r =>
          if run (get r.2) (S.app u.id W ((S.frame u.id W).kids.map (·.root))) = some u.root ∧
            ∀ q ∈ S.pairs u.id (S.Lam u.id W), ∀ v ∈ get r.2 q.1, ¬ S.trap q.1 v
          then ((S.judL (Hs.flatMap fun H => (H.hist u.id W).map (H, ·)) r.2).bind fun y => match y with
            | none => .ret none | some G => every (judH n) (S.frame u.id W).kids (G, s.2)).bind fun x =>
            .ret (x.map fun s' => (s'.1, (u.id, u.rk, o.1) :: s'.2))
          else .ret none
      else .ret none
    | _, _ => .ret none
def hearH (u : Node T) (s : JS T) : P T (Option (JS T)) :=
  (logged ((S.ver S.reg u).bind fun o => test (S.True' u o.2)) s.1).bind fun y => S.judH Hs (S.size y.2) u (y.2, s.2)
def _root_.LazyTwins.World.courtH (S : Sys T) (Hs : List (HSys T U)) :
    World T → JS T → List (L T × Node T) → P T (Option (List (L T × Node T)))
  | .stop, _, l => .ret (some l)
  | .call c k, s, l => .call c fun v => (k v).courtH S Hs (if get s.1 c = none then (c, v) :: s.1 else s.1, s.2) l
  | .check u _ k, s, l => (logged (S.hearH Hs u s).try s.1).bind fun r => match r.1 with
    | none => (k false).courtH S Hs (r.2, s.2) l
    | some none => .ret none
    | some (some s') => (k true).courtH S Hs (r.2, s'.2) ((r.2, u) :: l)
/-- c has a valid table with true, logged pairs -/
def GotJ (D : L T) (H : HSys T U) (c : HNode T U) (w : U.W) : Prop :=
  H.tab S D c = some w ∧ H.valid c.x w ∧ S.Opened (get D) H.hid (H.Lam w)
/-- The judge never conceded or ran too deep; each object that it passed unfolds from then on, history proofs too. -/
def UpheldH (D0 : L T) (r : Option (Option (List (L T × Node T)))) (E : L T) : Prop := S.Upheld D0 r E ∧
  ∀ l, r = some (some l) → ∀ y ∈ l, ∀ D, y.1 <:+ D → D <:+ E → ∀ a, Relation.ReflTransGen (S.Child D) y.2 a →
    ∀ W ∈ S.tab D a, ∀ z, S.At D a (S.len a.id) z → ∀ H ∈ Hs, ∀ c ∈ H.hist a.id W,
      (run (get (upto D z)) (H.ver S c)).isSome ∧ ∃ w, S.GotJ D H c w ∧ ∀ D', D <:+ D' → D' <:+ E → H.tab S D' c = some w
def AccJ (D : L T) (u : Node T) : Prop := S.AccG D u ∧ ∀ a, Relation.ReflTransGen (S.Child D) u a →
  ∀ W ∈ S.tab D a, ∀ H ∈ Hs, ∀ c ∈ H.hist a.id W, ∃ w, S.GotJ D H c w
def FinJ (D : L T) (M : List (Tag T)) : Prop := ∀ κ ∈ M, ∃ a o, S.Semi D a o ∧ κ = (a.id, a.rk, o.1) ∧ S.AccJ Hs D a
variable {S Hs} {D D' G E D0 : L T} {k q n Q : ℕ}
theorem EvJ.hist (h : Free (S.EvJ Hs) D) : Free (S.EvHLast Hs) D := h.mono fun _ _ _ => .inl
theorem EvJ.ev (h : Free (S.EvJ Hs) D) : Free S.EvLast D := EvHLast.ev (EvJ.hist h)
theorem Tight.up {α} {P : P T α} (t : Tight S.EvLast D P) : Tight (S.EvJ Hs) D P := fun r E x =>
  (t r E x).imp_right fun ⟨p, a, c⟩ => ⟨p, a, c.imp_right fun n f => n (EvJ.ev f)⟩
theorem Tight.logged {α ev} {P : P T α} (t : Tight ev D P) : Tight ev D (logged P D) := fun r E y => by
  obtain ⟨r', y', rfl⟩ := logged_ends y
  exact (t r' E y').imp_right fun ⟨p, s, q⟩ => ⟨p, s, q.imp_left fun q => ⟨q.1, by rw [q.2]; rfl⟩⟩
theorem regH_suf (s : G <:+ D) : S.regH Hs G ⊆ S.regH Hs D := by
  obtain ⟨F, rfl⟩ := s
  induction F with
  | nil => exact List.Subset.refl _
  | cons _ _ ih => exact List.subset_append_of_subset_right _ ih
theorem AccG.reach (H : S.Base) (k : S.Keys D) (h : Free S.EvLast D') (s : D <:+ D') {u a} (x : S.AccG D u)
    (r : Relation.ReflTransGen (S.Child D') u a) : S.AccG D a ∧ Relation.ReflTransGen (S.Child D) u a := by
  induction r with
  | refl => exact ⟨x, .refl⟩
  | tail _ c ih =>
    obtain ⟨W, z, f, j⟩ := ih.1.step H k (h.suffix s)
    obtain ⟨W', i, m⟩ := c
    cases (tab_fixed k (freeClash (freeLast h)) s f.tab).symm.trans i
    exact ⟨(j _ m).1, ih.2.tail ⟨_, f.tab, m⟩⟩
theorem AccJ.intro (H : S.Base) (k : S.Keys D) (h : Free S.EvLast D) {u o W} (a : S.Semi D u o) (tb : S.tab D u = some W)
    (va : S.Sat D u W) (t : S.Opened (get D) u.id (S.Lam u.id W)) (g : ∀ H ∈ Hs, ∀ c ∈ H.hist u.id W, ∃ w, S.GotJ D H c w)
    (c : ∀ c ∈ (S.frame u.id W).kids, S.AccJ Hs D c) : S.AccJ Hs D u := by
  refine ⟨.intro H k h a tb va t fun y m => (c y m).1, fun y r => ?_⟩
  rcases r.cases_head with rfl | ⟨x, ⟨W', i, m⟩, r⟩
  · intro W' i; cases tb.symm.trans i; exact g
  · cases tb.symm.trans i; exact (c x m).2 y r
theorem histT (F : ∀ H ∈ Hs, H.Form S) (h : Free (S.EvJ Hs) D) {H c w} (mH : H ∈ Hs) (tb : H.tab S D c = some w) :
    Tight (S.EvJ Hs) D (each (fun q => .call q.1 fun v => test (S.ok q.2 v)) (S.pairs H.hid (H.Lam w))) := by
  simp only [HSys.tab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at tb
  obtain ⟨y, -, v, a2, t, a3, e⟩ := tb
  obtain ⟨z, m, pz⟩ := HSys.ask_has (F H mH) a2
  have s := older_cons (h.get m)
  have A := HSys.agree_at (F H mH) (HSys.freeClash (EvHLast.h (EvJ.hist h) mH)) m
  have en : H.endT S (older D z) (z, v) = some w := by
    simp [HSys.endT, pz, ← A.pre ⟨v, z, List.mem_cons_self, pz⟩, ← A.side ⟨v, z, List.mem_cons_self, pz⟩, a3, e]
  have rg : ∀ q, ((S.pairs H.hid (H.Lam w)).find? fun q => get ((z, v) :: older D z) q.1 = none) = some q →
      ∀ w, S.ok q.2 w → get D q.1 ≠ some w ∧ S.EvJ Hs D q.1 w := fun q l w b => by
    have i : q ∈ S.regH Hs ((z, v) :: older D z) :=
      List.mem_append_left _ (List.mem_filterMap.2 ⟨H, mH, by rw [en]; exact l⟩)
    refine ⟨fun a => ?_, .inr ⟨q, regH_suf s i, rfl, b⟩⟩
    have n := get_none (by simpa using List.find?_some l) w
    rcases h.tri (get_mem a) m with e | e | e
    · exact (n (e ▸ List.mem_cons_self)).elim
    · exact (n (List.mem_cons_of_mem _ e)).elim
    · refine (h.at (get_mem a) (.inr ⟨q, regH_suf (G := (z, v) :: older D z) ?_ i, rfl, b⟩)).elim
      rw [h.older_eq (older_suffix D q.1) e]
      exact older_cons ((h.suffix (older_suffix D q.1)).get e)
  generalize S.pairs H.hid _ = l at rg
  induction l with
  | nil => exact .ret
  | cons q l ih =>
    refine .call (fun g w o => (rg q (List.find?_cons_of_pos ?_) w o).2) fun w g o => ih fun y e => rg y ?_
    · cases n : get ((z, v) :: older D z) q.1 with
      | none => simp
      | some y => rw [h.get_mono s _ _ n] at g; cases g
    · have n : ¬ get ((z, v) :: older D z) q.1 = none := fun n =>
        (rg q (List.find?_cons_of_pos (by simpa using n)) w o).1 g
      rw [List.find?_cons_of_neg (by simpa using n)]; exact e
theorem judL_ok (F : ∀ H ∈ Hs, H.Form S) (h : Free (S.EvJ Hs) D) {l : List (HSys T U × HNode T U)}
    (g : ∀ y ∈ l, y.1 ∈ Hs ∧ ∃ w ∈ y.1.tab S D y.2, y.1.valid y.2.x w) : Tight (S.EvJ Hs) D (S.judL l D) ∧
      ∀ x ∈ run (get D) (S.judL l D), x = some D ∧ ∀ y ∈ l, ∃ w, S.GotJ D y.1 y.2 w := by
  induction l with
  | nil => exact ⟨.ret, fun x e => ⟨(Option.some.inj e).symm, nofun⟩⟩
  | cons y l ih =>
    obtain ⟨⟨m, w, tb, va⟩, g⟩ := List.forall_mem_cons.1 g
    simp only [judL, show y.1.tab S D y.2 = _ from tb, va, ite_true]
    refine ⟨(histT F h m tb).logged.bind fun x e => (logged_run e).1 ▸ (ih g).1, fun x e => ?_⟩
    obtain ⟨r, e1, e2⟩ := run_bind_some.1 e
    obtain ⟨e, e1⟩ := logged_run e1
    exact ((ih g).2 x (e ▸ e2)).imp_right fun i => List.forall_mem_cons.2 ⟨⟨w, tb, va, each_pairs.1 e1⟩, i⟩
variable [Nonempty T.V] (ZH : ∀ H ∈ Hs, H.Sound S ∧ H.ls = none)
include ZH
omit [Nonempty T.V] in
theorem AccJ.later (H : S.Base) (k : S.Keys D) (h : Free (S.EvJ Hs) D') (s : D <:+ D') {u} (x : S.AccJ Hs D u) :
    S.AccJ Hs D' u := by
  refine ⟨x.1.later H k (EvJ.ev h) s, fun a r W t F m c hc => ?_⟩
  obtain ⟨y, r⟩ := x.1.reach H k (EvJ.ev h) s r
  obtain ⟨W', z, f, -⟩ := y.step H k ((EvJ.ev h).suffix s)
  cases (tab_fixed k (freeClash (freeLast (EvJ.ev h))) s f.tab).symm.trans t
  obtain ⟨w, a1, a2, a3⟩ := x.2 a r _ f.tab F m c hc
  exact ⟨w, HSys.tab_fixed (ZH F m).1.toForm (HSys.freeClash (EvHLast.h (EvJ.hist h) m)) s a1, a2, fun q i =>
    let ⟨v, e, o⟩ := a3 q i; ⟨v, h.get_mono s _ _ e, o⟩⟩
omit [Nonempty T.V] in
theorem FinJ.later (H : S.Base) (k : S.Keys D) (h : Free (S.EvJ Hs) D') (s : D <:+ D') {M} (x : S.FinJ Hs D M) :
    S.FinJ Hs D' M :=
  fun κ m => let ⟨a, o, i, j, l⟩ := x κ m; ⟨a, o, ⟨run_mono (h.get_mono s) i.1, i.2⟩, j, l.later ZH H k h s⟩
theorem judH_ok (H : S.SoundL) (k : S.Keys D) (hJ : Free (S.EvJ Hs) D) {n u o z M} (a : S.Semi D u o)
    (az : S.At D u (S.len u.id) z) (lt : S.size (older D z) < n) (fm : S.FinJ Hs D M) : Tight (S.EvJ Hs) D (S.judH Hs n u (D, M)) ∧
      ∀ x ∈ run (get D) (S.judH Hs n u (D, M)), ∃ M', x = some (D, M') ∧ S.FinJ Hs D M' ∧ S.AccJ Hs D u := by
  have h := EvJ.ev hJ
  induction n generalizing u o z M with
  | zero => cases lt
  | succ n ih =>
    obtain ⟨W, tb, va⟩ := readout_table_log H k (freeLast h) a
    have tb : S.tab D u = some W := tb
    simp only [judH, a.1, tb]
    split_ifs with m
    · refine ⟨.ret, fun x e => ⟨M, (Option.some.inj e).symm, fm, ?_⟩⟩
      obtain ⟨y, o', i, j, l⟩ := fm _ m
      obtain ⟨W', _, f, c⟩ := l.1.step H.toBase k h
      simp only [Prod.mk.injEq] at j
      have t' := f.tab
      have t := tb
      simp only [tab, a.1, i.1, Option.bind_some, j.1, j.2.1, j.2.2] at t t'
      cases t.symm.trans t'
      exact .intro H.toBase k h a tb va (j.1 ▸ (f.out h List.suffix_rfl).2) (j.1 ▸ l.2 y .refl _ f.tab)
        (j.1 ▸ fun x m => ⟨(c x m).1, fun e r => l.2 e (.head ⟨_, f.tab, m⟩ r)⟩)
    have key : S.Opened (get D) u.id (S.Lam u.id W) → (run (get D) (S.app u.id W ((S.frame u.id W).kids.map (·.root))) =
        some u.root ∧ ∀ q ∈ S.pairs u.id (S.Lam u.id W), ∀ v ∈ get D q.1, ¬ S.trap q.1 v) ∧
        let P := (S.judL (Hs.flatMap fun H => (H.hist u.id W).map (H, ·)) D).bind fun y => match y with
          | none => .ret none | some G => every (S.judH Hs n) (S.frame u.id W).kids (G, M)
        Tight (S.EvJ Hs) D P ∧ ∀ x ∈ run (get D) P, ∃ M', x = some (D, M') ∧ S.FinJ Hs D M' ∧ S.AccJ Hs D u := fun op => by
      obtain ⟨z', F, j⟩ := children_step H.toBase k h a tb va op
      cases az.uniq F.node
      refine ⟨⟨run_mono (h.get_mono (upto_suffix D z)) F.app, fun q _ v e x =>
        h.at (get_mem e) (.inl (.inr (.inr (.inr x))))⟩, ?_⟩
      suffices ∀ (l : List (Node T)) M, S.FinJ Hs D M → (∀ c ∈ l, c ∈ (S.frame u.id W).kids) →
          Tight (S.EvJ Hs) D (every (S.judH Hs n) l (D, M)) ∧ ∀ x ∈ run (get D) (every (S.judH Hs n) l (D, M)),
            ∃ M', x = some (D, M') ∧ S.FinJ Hs D M' ∧ ∀ c ∈ l, S.AccJ Hs D c by
        obtain ⟨t1, t2⟩ := this _ M fm fun _ => id
        obtain ⟨l1, l2⟩ := judL_ok (l := Hs.flatMap fun H => (H.hist u.id W).map (H, ·)) (fun F m => (ZH F m).1.toForm) hJ
          fun y m' => by
            obtain ⟨F, m, i⟩ := List.mem_flatMap.1 m'
            obtain ⟨c, i', rfl⟩ := List.mem_map.1 i
            obtain ⟨_, -, va⟩ := va
            obtain ⟨out, e, -⟩ := hist_run (ZH F m).1 (k.const h) (fun _ _ => id) va op
            obtain ⟨w, w1, w2, -⟩ := HSys.readout (ZH F m).1 (EvHLast.h (EvJ.hist hJ) m) (e c i') (by simp [HSys.link, (ZH F m).2])
            exact ⟨m, w, w1, w2⟩
        refine ⟨l1.bind fun x m => (l2 x m).1 ▸ t1, fun x m => ?_⟩
        obtain ⟨y, m1, m2⟩ := run_bind_some.1 m
        obtain ⟨rfl, g⟩ := l2 y m1
        exact (t2 x m2).imp fun _ y => ⟨y.1, y.2.1, .intro H.toBase k h a tb va op (fun F m c i =>
          g (F, c) (List.mem_flatMap.2 ⟨F, m, List.mem_map_of_mem i⟩)) y.2.2⟩
      intro l
      induction l with
      | nil => exact fun M f _ => ⟨.ret, fun x m => ⟨M, (Option.some.inj m).symm, f, by simp⟩⟩
      | cons c l il =>
        intro M f hl
        obtain ⟨c1, hl⟩ := List.forall_mem_cons.1 hl
        obtain ⟨⟨r, c2⟩, c3⟩ := j c c1
        obtain ⟨w, aw⟩ := ver_at k h List.suffix_rfl c2.1 le_rfl
        obtain ⟨i1, i2⟩ := ih c2 aw ((c3 w aw).2.trans_le (Nat.le_of_lt_succ lt)) f
        refine ⟨i1.bind fun x m => ?_, fun x m => ?_⟩
        · obtain ⟨M', rfl, f', -⟩ := i2 x m
          exact (il M' f' hl).1
        · obtain ⟨y, m1, m2⟩ := run_bind_some.1 m
          obtain ⟨M', rfl, f', u1⟩ := i2 y m1
          exact ((il M' f' hl).2 x m2).imp fun _ g => ⟨g.1, g.2.1, List.forall_mem_cons.2 ⟨u1, g.2.2⟩⟩
    refine ⟨Tight.bind (fun r E y => ?_) fun x m => ?_, fun x m => ?_⟩
    · obtain ⟨r', y', rfl⟩ := logged_ends y
      exact ((pairs_tight k h a tb).up r' E y').imp_right fun ⟨p, s, q⟩ => ⟨p, s, q.imp_left fun q => ⟨q.1, by rw [q.2]; rfl⟩⟩
    · obtain ⟨e, m⟩ := logged_run m
      rw [e, if_pos (key (each_pairs.1 m)).1]; exact (key (each_pairs.1 m)).2.1.bind fun _ _ => .ret
    · obtain ⟨y, m1, m2⟩ := run_bind_some.1 m
      obtain ⟨e, m1⟩ := logged_run m1
      rw [e, if_pos (key (each_pairs.1 m1)).1] at m2
      obtain ⟨y, m3, m4⟩ := run_bind_some.1 m2
      obtain ⟨M', rfl, f, g⟩ := (key (each_pairs.1 m1)).2.2 y m3
      exact ⟨_, (Option.some.inj m4).symm, List.forall_mem_cons.2 ⟨⟨u, o, a, rfl, g⟩, f⟩, g⟩
theorem hearH_ok (H : S.SoundL) (K : S.Keys D) {u M r} (hk : Len (S.ver S.reg u) k) (fm : Free (S.EvJ Hs) D → S.FinJ Hs D M)
    (x : Ends (S.hearH Hs u (D, M)) D r E) : (∀ D', D' <:+ E → Free (S.EvJ Hs) D'.tail → S.sizeH Hs D' ≤ S.sizeH Hs D + k + 1) ∧
      (Free (S.EvJ Hs) E → r = none ∨ ∃ M', r = some (some (E, M')) ∧ S.FinJ Hs E M' ∧ S.AccJ Hs E u) := by
  have ck : ∀ {r E}, Ends ((S.ver S.reg u).bind fun o => test (S.True' u o.2)) D r E → S.sizeH Hs E ≤ S.sizeH Hs D + k :=
    fun w => sizeH_add w.suf ((hk.bind fun _ => .test) _ _ _ w)
  rcases x.of_bind with y1 | ⟨⟨_, D2⟩, _, y1, x2⟩
  · obtain ⟨_, w, -⟩ := logged_ends y1
    have := ck w
    exact ⟨fun D s _ => by have := sizeH_suf (S := S) (Hs := Hs) s; omega, fun _ => .inl (by rw [← x.ran, hearH, run_bind, y1.ran]; rfl)⟩
  obtain ⟨_ | _, w, e⟩ := logged_ends y1 <;> cases e
  have l2 := ck w
  have j := fun f : Free (S.EvJ Hs) D2 => by
    have k2 := K.ends w
    have a := (run_bind_some.1 w.ran).choose_spec
    have ac := (ver_at k2 f List.suffix_rfl a.1 le_rfl).choose_spec
    exact judH_ok (n := S.size D2) ZH H k2 f ⟨a.1, run_test.1 a.2⟩ ac (let ⟨_, _, _, v, _, _, _, m, p⟩ := ac.ch k2
      size_lt (older_cons (f.get m)) p) ((fm (f.suffix w.suf)).later ZH H.toBase K f w.suf)
  refine ⟨fun D s f => ?_, fun f => ?_⟩
  · rcases List.suffix_or_suffix_of_suffix s x2.suf with c | c
    · have := sizeH_suf (S := S) (Hs := Hs) c; omega
    rcases suffix_tail c with rfl | c
    · omega
    have := (j (f.suffix c)).1.sizeH (S := S) (Hs := Hs) x2 s f
    omega
  · obtain ⟨j1, j2⟩ := j (f.suffix x2.suf)
    rcases j1 _ _ x2 with rfl | ⟨p, s, ⟨-, c⟩ | c⟩
    · cases r with
      | none => exact .inl rfl
      | some y => exact .inr ((j2 y x2.ran).imp fun _ g => ⟨congrArg _ g.1, g.2⟩)
    · exact .inl c
    · exact absurd (f.suffix s) c
theorem courtH_ok (H : S.SoundL) (hk : ∀ u, Len (S.ver S.reg u) k) {W : World T} {M l r} (w : W.Bound q n) (K : S.Keys D) (s0 : D0 <:+ D)
    (fm : Free (S.EvJ Hs) D → S.FinJ Hs D M ∧ ∀ y ∈ l, D0 <:+ y.1 ∧ y.1 <:+ D ∧ S.AccJ Hs y.1 y.2)
    (x : Ends (W.courtH S Hs (D, M) l) D r E) :
    (∀ D', D' <:+ E → Free (S.EvJ Hs) D'.tail → S.sizeH Hs D' ≤ S.sizeH Hs D + q + n * (k + 1)) ∧
      (Free (S.EvJ Hs) E → ∃ l', r = some (some l') ∧ ∀ y ∈ l', D0 <:+ y.1 ∧ y.1 <:+ E ∧ S.AccJ Hs y.1 y.2) := by
  induction W generalizing q n D M l with
  | stop => cases x; exact ⟨fun _ s _ => (sizeH_suf s).trans (by omega), fun f => ⟨l, rfl, (fm f).2⟩⟩
  | call c j ih =>
    obtain ⟨b1, w⟩ := w
    cases x with
    | old e x => exact (ih _ (w _) K s0 fm (by simpa [e] using x)).imp_left fun g D s f => (g D s f).trans (by omega)
    | @new _ _ v _ _ _ e x =>
      have sc := List.suffix_cons (c, v) D
      have := sizeH_add (S := S) (Hs := Hs) (n := 1) sc le_rfl
      exact (ih v (w _) (K.ends (P := .call c .ret) (.new e .ret)) (s0.trans sc) (fun f => ⟨(fm f.tail).1.later ZH H.toBase K f sc,
        fun y m => let g := (fm f.tail).2 y m; ⟨g.1, g.2.1.trans sc, g.2.2⟩⟩) (by simpa [e] using x)).imp_left
        fun g D s f => (g D s f).trans (by omega)
  | check u Rs j ih =>
    obtain ⟨b1, w⟩ := w
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b1.ne'
    rw [Nat.succ_mul]
    rcases x.of_bind with x1 | ⟨⟨o, D1⟩, _, x1, y⟩
    · obtain ⟨_, z, e⟩ := logged_ends x1
      obtain ⟨_, rfl, -⟩ := z.of_try; cases e
    obtain ⟨_, z, e⟩ := logged_ends x1
    obtain ⟨_, rfl, z'⟩ := z.of_try
    cases e
    obtain ⟨h1, h2⟩ := hearH_ok ZH H K (hk u) (fun f => (fm f).1) z'
    have old : Free (S.EvJ Hs) D1 → ∀ y ∈ l, D0 <:+ y.1 ∧ y.1 <:+ D1 ∧ S.AccJ Hs y.1 y.2 := fun f y m =>
      let g := (fm (f.suffix z'.suf)).2 y m; ⟨g.1, g.2.1.trans z'.suf, g.2.2⟩
    have pay : (∀ D', D' <:+ E → Free (S.EvJ Hs) D'.tail → S.sizeH Hs D' ≤ S.sizeH Hs D1 + q + (n + 1 - 1) * (k + 1)) →
        ∀ D', D' <:+ E → Free (S.EvJ Hs) D'.tail → S.sizeH Hs D' ≤ S.sizeH Hs D + q + (n * (k + 1) + (k + 1)) := fun g D' s f => by
      rcases List.suffix_or_suffix_of_suffix s y.suf with c | c
      · have := h1 _ c f; omega
      · have := h1 _ List.suffix_rfl ((suffix_tail c).elim (fun e => e ▸ f) fun e => (f.suffix e).suffix (List.tail_suffix _))
        have := g D' s f
        simp only [Nat.add_sub_cancel] at this
        omega
    rcases o with _ | _ | s'
    · exact (ih _ (w _) (K.ends z') (s0.trans z'.suf) (fun f => ⟨(fm (f.suffix z'.suf)).1.later ZH H.toBase K f z'.suf,
        old f⟩) y).imp_left pay
    · cases y
      exact ⟨fun D' s f => (h1 D' s f).trans (by omega), fun f => by rcases h2 f with e | ⟨_, e, -⟩ <;> cases e⟩
    · refine (ih _ (w _) (K.ends z') (s0.trans z'.suf) (fun f => ?_) y).imp_left pay
      rcases h2 f with e | ⟨_, e, a, c⟩ <;> cases e
      exact ⟨a, List.forall_mem_cons.2 ⟨⟨s0.trans z'.suf, List.suffix_rfl, c⟩, old f⟩⟩
theorem upheldH (H : S.SoundL) (hk : ∀ u, Len (S.ver S.reg u) k) {W : World T} (w : W.Bound q n) (K : S.Keys D0) {r}
    (x : Ends (W.courtH S Hs (D0, []) []) D0 r E) :
    (∀ D, D <:+ E → Free (S.EvJ Hs) D.tail → S.sizeH Hs D ≤ S.sizeH Hs D0 + q + n * (k + 1)) ∧
    (Free (S.EvJ Hs) E → S.UpheldH Hs D0 r E) := by
  refine (courtH_ok (M := []) (l := []) ZH H hk w K List.suffix_rfl (fun _ => ⟨nofun, nofun⟩) x).imp_right fun c f => ?_
  obtain ⟨l, e, g⟩ := c f
  refine ⟨⟨l, e, fun y m => ⟨(g y m).1, (g y m).2.1⟩, .of H.toBase K (EvJ.ev f) fun D u _ h _ ⟨G, m, s⟩ =>
    (g _ m).2.2.1.later H.toBase (K.mono (h.suffix s) (g _ m).1) h s⟩, fun l' e' y m D s1 s2 a r W t z az F mF c hc => ?_⟩
  cases e.symm.trans e'
  have h := f.suffix s2
  have k := K.mono h ((g y m).1.trans s1)
  have x := (g y m).2.2.later ZH H.toBase (K.mono (h.suffix s1) (g y m).1) h s1
  obtain ⟨W', z', j, -⟩ := (x.1.reach H.toBase k (EvJ.ev h) List.suffix_rfl r).1.step H.toBase k (EvJ.ev h)
  cases j.tab.symm.trans t
  cases az.uniq j.node
  obtain ⟨_, -, va, -⟩ := j.valid
  obtain ⟨out, o, -⟩ := hist_run (ZH F mF).1 (k.const h) (h.get_mono (upto_suffix D z)) va fun q m =>
    let ⟨v, a, b, _⟩ := j.gates q m; ⟨v, a, b⟩
  obtain ⟨w, i⟩ := x.2 a r _ t F mF c hc
  exact ⟨by rw [o c hc]; rfl, w, i, fun D' s3 s4 =>
    HSys.tab_fixed (ZH F mF).1.toForm (HSys.freeClash (EvHLast.h (EvJ.hist (f.suffix s4)) mF)) s3 i.1⟩
omit ZH
omit [Nonempty T.V] in
theorem regH_le : (S.regH Hs D).length ≤ Hs.length * S.sizeH Hs D := by
  induction D with
  | nil => simp [regH]
  | cons p D ih =>
    simp only [regH, List.length_append, sizeH, List.countP_cons, Nat.mul_add] at ih ⊢
    split_ifs with e
    · rw [add_comm, Nat.mul_one]; exact add_le_add ih (List.length_filterMap_le _ _)
    · rw [List.filterMap_eq_nil_iff.2 fun H m => by
        have : H.parse p.1 = none := by_contra fun n => e (decide_eq_true (.inr ⟨H, m, n⟩))
        simp [HSys.endT, this]]
      simpa using ih
variable [Fintype T.V] {J : Type} [Fintype J] {fam : T.PD → J} {p εf εh : ℝ} {ε : J → ℝ} {t : J → ℕ} {a : ℕ}
  {α : Type} {P : P T α}
/-- the row for the event at history nodes: Q p a format (0 in light twins, where HistPair is empty) -/
theorem rowHist (p0 : 0 ≤ p) (ok : ∀ x, dens (S.ok x) ≤ p) (f : Free (S.HistPair Hs) D0) (q : S.sizeH Hs D0 ≤ Q) :
    pr P D0 (fun E => ∃ D, D <:+ E ∧ S.sizeH Hs D ≤ Q ∧ ¬ Free (S.HistPair Hs) D) ≤ Hs.length * (Q * p) := by
  have z : ∀ (D : L T) (l : List (T.C × T.Tst)), ∀ x ∈ l.map fun y => if get D y.1 = none then 0 else p, 0 ≤ x ∧ x ≤ p := by
    intro D l x m; obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; split_ifs <;> simp [p0]
  have top : ∀ D, S.sizeH Hs D ≤ Q → ((S.regH Hs D).map fun y => if get D y.1 = none then 0 else p).sum ≤
      Hs.length * (Q * p) := fun D h => by
    refine (List.sum_le_card_nsmul _ p fun x m => (z D _ x m).2).trans ?_
    rw [List.length_map, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast regH_le.trans (Nat.mul_le_mul_left _ h)) p0
  refine (budget (fun c => S.cls c ≠ .free ∨ ∃ H ∈ Hs, H.parse c ≠ none) _ Q _ (fun D c v _ g => ?_) top f (top _ q)).trans
    (sub_le_self _ (List.sum_nonneg fun x m => (z _ _ x m).1))
  · have h := dens_list (S.regH Hs D) (fun y w => y.1 = c ∧ S.ok y.2 w) (fun y => if y.1 = c then p else 0) fun y _ => by
        split_ifs with e
        exacts [(dens_mono fun _ a => a.2).trans (ok _), (dens_false fun _ a => e a.1).le]
    refine (add_le_add le_rfl h).trans ?_
    simp only [regH, List.map_append, List.sum_append]
    rw [← List.sum_map_add]
    refine le_add_of_nonneg_of_le (List.sum_nonneg fun x m => (z _ _ x m).1) (List.sum_le_sum fun y _ => ?_)
    by_cases e : c = y.1
    · simp [get, ← e, g]
    · simp [get, e, Ne.symm e]
variable (R : S.RareRows fam p ε t εf a) (e0 : 0 ≤ εh) (RH : ∀ H ∈ Hs, ∀ t b x, dens (H.bad t b x) ≤ εh)
include R e0 RH
theorem hitsHLast (FH : ∀ H ∈ Hs, H.Form S) (f : Free (S.EvHLast Hs) D0) :
    pr P D0 (fun E => ∃ D, D <:+ E ∧ S.sizeH Hs D ≤ Q ∧ ¬ Free (S.EvHLast Hs) D) ≤
    kapRows p ε t εf a Q + Q * p + Hs.length * (Q * εh + Q ^ 2 * p / 2) := by
  have u : ∀ l : List (HSys T U), l ⊆ Hs → pr P D0 (fun E => ∃ H ∈ l, ∃ D, D <:+ E ∧ H.size S D ≤ Q ∧ ¬ Free (H.Ev S) D) ≤
      l.length * (Q * εh + Q ^ 2 * p / 2) := fun l m => by
    induction l with
    | nil => rw [pr_zero (by simp)]; simp
    | cons H l ih =>
      have h := m List.mem_cons_self
      simp only [List.exists_mem_cons_iff, List.length_cons]
      refine pr_or.trans ((add_le_add (HSys.budget (FH H h) R.dg e0 (RH H h) P (EvHLast.h f h) Q)
        (ih fun _ x => m (List.mem_cons_of_mem _ x))).trans_eq (by push_cast; ring))
  refine le_trans (pr_mono fun r E e n => ?_) (pr_or.trans (add_le_add (shows_or (fun _ _ _ => Iff.rfl) (EvHLast.ev f)
    (fun f => budget_bound R P f Q) (rowLast ((dens_nonneg _).trans (R.dg S.zero)) R.ok)) (u Hs fun _ => id)))
  obtain ⟨G, s, q, n⟩ := n
  obtain ⟨D, x, y, z⟩ := first_event n
  replace q := (sizeH_suf x).trans q
  replace x := x.trans s
  rcases D with _ | ⟨c, D⟩
  · exact (z trivial).elim
  by_cases i : Free (S.EvLast) (c :: D)
  · obtain ⟨H, h, w⟩ := (not_not.1 fun w => z ⟨i.1, w, y⟩ : S.EvHLast Hs D c.1 c.2).resolve_left i.2.1
    refine .inr ⟨H, h, _, x, le_trans (List.countP_mono_left fun p _ j => ?_) q, fun g => g.2.1 w⟩
    simp only [decide_eq_true_eq] at j ⊢
    exact j.symm.imp (fun j => by rw [j.2]; simp) fun j => ⟨H, h, j⟩
  · exact .inl ⟨_, x, le_trans (List.countP_mono_left fun p _ j => by simpa using .inl (by simpa using j)) q, i⟩
/-- **Unfolding for the judge** with history formats. -/
theorem judge_unfold_hist (H : S.SoundL) (ZH : ∀ H ∈ Hs, H.Sound S ∧ H.ls = none) (K : S.Keys D0) (f : Free (S.EvJ Hs) D0)
    (hk : ∀ u, Len (S.ver S.reg u) k) {W : World T} (w : W.Bound q n) (hQ : Q = S.sizeH Hs D0 + q + n * (k + 1)) :
    ex (fun r E => if S.UpheldH Hs D0 r E then 0 else 1) (W.courtH S Hs (D0, []) []) D0 ≤
      kapRows p ε t εf a Q + Q * p + Hs.length * (Q * εh + Q ^ 2 * p / 2) + Hs.length * (Q * p) := by
  refine (ex_le_pr fun r E x => (upheldH ZH H hk w K x).2).trans (le_trans (pr_mono fun r E x n => ?_) (pr_or.trans
    (add_le_add (hitsHLast R e0 RH (fun F m => (ZH F m).1.toForm) (EvJ.hist f)) (rowHist ((dens_nonneg _).trans (R.dg S.zero))
      R.ok (f.mono fun _ _ _ => .inr) (by omega)))))
  obtain ⟨D, s, y, z⟩ := first_event n
  have l := hQ ▸ (upheldH ZH H hk w K x).1 D s y
  rcases D with _ | ⟨c, D⟩
  · exact (z trivial).elim
  by_cases i : Free (S.EvHLast Hs) (c :: D)
  · exact .inr ⟨_, s, l, fun g => z ⟨i.1, fun e => e.elim i.2.1 g.2.1, y⟩⟩
  · exact .inl ⟨_, s, l, i⟩
/-- light twins: history tables have no gates, and the last term goes -/
theorem judge_unfold_hist_light (H : S.SoundL) (ZH : ∀ H ∈ Hs, H.Sound S ∧ H.ls = none) (N : ∀ H ∈ Hs, ∀ R, S.pairs H.hid R = [])
    (K : S.Keys D0) (f : Free (S.EvHLast Hs) D0) (hk : ∀ u, Len (S.ver S.reg u) k) {W : World T} (w : W.Bound q n)
    (hQ : Q = S.sizeH Hs D0 + q + n * (k + 1)) :
    ex (fun r E => if S.UpheldH Hs D0 r E then 0 else 1) (W.courtH S Hs (D0, []) []) D0 ≤
      kapRows p ε t εf a Q + Q * p + Hs.length * (Q * εh + Q ^ 2 * p / 2) := by
  have z : ∀ D, S.regH Hs D = [] := fun D => by
    induction D with
    | nil => rfl
    | cons y D ih => simp +contextual [regH, ih, N]
  have i : ∀ {D}, Free (S.EvHLast Hs) D → Free (S.EvJ Hs) D := fun g => g.mono fun D c v e => e.resolve_right (by simp [HistPair, z])
  exact (ex_le_pr fun r E x g => (upheldH ZH H hk w K x).2 (i g)).trans ((pr_mono fun r E x n => (first_event n).imp
    fun D a => ⟨a.1, hQ ▸ (upheldH ZH H hk w K x).1 D a.1 (i a.2.1), a.2.2⟩).trans
      (hitsHLast R e0 RH (fun F m => (ZH F m).1.toForm) f))
end Sys
end LazyTwins

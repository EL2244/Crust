import Twins.StepUnfolding
/-! One run of TV with the last-step event: interleaved runs. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {b : Com T} {D D' E : L T} {α : Type} {I : T.Id → Prop} {k q n : ℕ}
theorem pairs_tight (k : S.Keys D) (h : Free S.EvLast D) {u o W} (a : S.Semi D u o) (tb : S.tab D u = some W) :
    Tight S.EvLast D (each (fun q => .call q.1 fun w => test (S.ok q.2 w)) (S.pairs u.id (S.Lam u.id W))) := by
  obtain ⟨z, az⟩ := ver_at k h List.suffix_rfl a.1 le_rfl
  obtain ⟨_, _, _, v, -, -, -, m, -⟩ := az.ch k
  have h1 := freeClash (freeLast h)
  have s := older_cons (h.get m)
  obtain ⟨r, x, c, -, e2, tb', -, P⟩ := read_tr k (freeLast h) a
  cases tb.symm.trans tb'
  have en : S.endTab (older D z) (z, v) = some (u.id, S.Ext r) := by
    obtain ⟨l, g, -⟩ := P
    generalize o.1 = y at c
    cases c with
    | nil => cases l
    | @cons r p μ w c hz =>
      obtain ⟨z', z1, z2⟩ := hz
      have := At.of h c (e2 ▸ List.suffix_rfl) z1 z2
      rw [Nat.succ.inj l] at this
      cases az.uniq this
      cases (h.get m).symm.trans (h.get z1)
      have A := agree_at h1 m z2
      simp only [endTab, z2, ← A.sideP _ _ _ _ fun _ => .inr, ← A.chn (A.sideP _) fun j e => .inr (.inl ⟨j, e, rfl⟩), c.chn h1,
        Option.map_some]
      obtain ⟨ρ, g1, g2⟩ := Option.map_eq_some_iff.1 g
      have : (List.map (·.1) r).getLastD μ = ρ.1 := by
        have := congrArg (Option.map (·.1)) g1
        rw [← List.getLast?_map, List.map_cons, List.getLast?_cons] at this
        simpa using this
      rw [this, g2]
  have rg : ∀ q, ((S.pairs u.id (S.Lam u.id (S.Ext r))).find? fun q => get ((z, v) :: older D z) q.1 = none) = some q →
      ∀ w, S.ok q.2 w → get D q.1 ≠ some w ∧ S.EvLast D q.1 w := fun q l w b => by
    refine ⟨fun a => ?_, .inr ⟨q, regL_suf s (by simp [regL, en, l]), rfl, b⟩⟩
    have n := get_none (by simpa using List.find?_some l) w
    rcases h.tri (get_mem a) m with e | e | e
    · exact (n (e ▸ List.mem_cons_self)).elim
    · exact (n (List.mem_cons_of_mem _ e)).elim
    · refine (h.at (get_mem a) (.inr ⟨q, regL_suf (G := (z, v) :: older D z) ?_ (by simp [regL, en, l]), rfl, b⟩)).elim
      rw [h.older_eq (older_suffix D q.1) e]
      exact older_cons ((h.suffix (older_suffix D q.1)).get e)
  generalize S.pairs u.id _ = l at rg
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
theorem Tight.askLast (k : S.Keys D') {e : Ent T} {p : T.V → Prop} {f : T.V → Unit → P T α}
    (n : ∀ v, p v → S.Armed D (e.cls, S.dg v)) (o : ∀ v, S.Has D e v → p v → Tight S.EvLast D (f v ())) :
    Tight S.EvLast D ((S.ask (e.dom.bind S.ks) e).bind fun v => (LazyTwins.test (p v)).bind (f v)) := by
  unfold Sys.ask
  split
  · rename_i c x
    have := parse_cell k (e := e) x
    exact .call (fun _ v q => .inl (.inl (.inr (.inl (cls_parse this ▸ n v q))))) fun v g => o v ⟨c, get_mem g, this⟩
  · exact .fail
theorem down_tightLast (k : S.Keys D') {d c bs ss g} (a : S.Armed D (.node d bs.length, g)) :
    Tight S.EvLast D (S.down d c bs ss g) := by
  induction bs generalizing ss g with
  | nil => exact .askLast k (e := .leaf d c) (fun v q => q ▸ a) fun _ _ _ => .ret
  | cons x bs ih =>
    cases ss with
    | nil => exact .fail
    | cons s ss =>
      exact .askLast k (e := .node d _ _ _) (fun v q => q ▸ a) fun v ⟨y, y1, y2⟩ _ =>
        ih ⟨_, y1, _, y2, by cases x <;> simp [Arm]⟩
theorem fit_tightLast (H : S.SoundBoth b) (k : S.Keys D) (h : Free S.Ev D) {u o y} (a : S.Semi D u o) :
    Tight S.EvLast D (S.fit b (S.link u o.2) y) := by
  cases y with
  | inl R => exact .askLast k (e := .rcd _ R) (fun v q => q.1 ▸ a.armed k) fun _ _ _ => .ret
  | inr y =>
    refine .test fun n => .each fun q _ => ?_
    obtain ⟨t, x, c, e1, -, -, -, P⟩ := read_tr k h a
    obtain ⟨t', p, m, v, -, -, -, x4, z, x5, x6⟩ := c.at (j := b.an u.id)
      (by have := P.1; have := (H.an u.id).1; simp only at *; omega)
    simp only [link, a.tag H k h, H.am u.id o.2 n.1 (m, v) (by rw [← e1, clear, nth_map, x4]; rfl)]
    refine .askLast k (e := .root _ _) (fun w r => ⟨_, x5, _, x6, .inr (.inr ⟨_, r.1, .inl rfl⟩)⟩) fun w f r => ?_
    have f := f.find (freeClash h)
    simp only [Ent.cls] at f
    split
    · rename_i g e
      exact down_tightLast k ⟨_, x5, _, x6, .inr (.inr ⟨_, r.1, .inr ⟨g, by
        simpa [cap, f] using List.mem_of_getElem? e, by rw [r.2]⟩⟩)⟩
    · exact .fail
theorem visitBoth_tightLast (H : S.SoundBoth b) (k : S.Keys D) (h : Free S.EvLast D) {Rs A ls} (g : ∀ l ∈ ls, S.Good D l) :
    Tight S.EvLast D (S.visitBoth b Rs A ls) := by
  induction A, ls using S.visitBoth_ind b with
  | nil A => rw [visitBoth]; exact .ret
  | cons A l ls ih1 ih2 =>
    obtain ⟨g1, g2⟩ := List.forall_mem_cons.1 g
    rw [visitBoth]
    split
    · exact .fail
    rename_i x _
    obtain ⟨c, o, a, e⟩ := id g1
    refine Tight.bind (e ▸ fit_tightLast H k (freeLast h) a) fun _ f => ?_
    split_ifs with m
    · obtain ⟨W, tb, -, r⟩ := (fit_tied H k (freeLast h) a (e ▸ f)).sat H k (freeLast h) a
      have := r ▸ pairs_tight k h a tb
      exact Tight.bind (e ▸ this) fun _ t => ih1 _ m fun j q =>
        (List.mem_append.1 q).elim ((g1.openE H k (freeLast h) f (each_pairs.1 t)).1 j) (g2 j)
    · exact ih2 g2

/-- **The cell count** with k for the checked ids -/
theorem cell_count_last (H : S.SoundBoth b) (K : S.Keys D) (a : S.AddsOn I k) {M u Rs r} (i : I u.id)
    (x : Ends (S.TVBoth b M u Rs) D r E) (s : D' <:+ E) (f : Free S.EvLast D'.tail) : S.size D' ≤ S.size D + k + 1 := by
  rcases x.of_bind with x | ⟨o, D1, x, y⟩
  · exact (size_suf s).trans ((a _ _ _ _ i x).trans (Nat.le_succ _))
  have e := a _ _ _ _ i x
  rcases List.suffix_or_suffix_of_suffix s y.suf with c | c
  · exact (size_suf c).trans (e.trans (Nat.le_succ _))
  rcases suffix_tail c with rfl | c
  · exact e.trans (Nat.le_succ _)
  refine (Tight.size (.test fun t => .bind (visitBoth_tightLast H (K.ends x) (f.suffix c) fun l m =>
    ⟨u, o, ⟨x.ran, t⟩, List.mem_singleton.1 m⟩) fun _ _ => .ret) y s f).trans (Nat.succ_le_succ e)
theorem uptoLast (H : S.SoundBoth b) (a : S.AddsOn I k) {W : WorldMemo T} {M} (w : W.Bound q n) (i : W.Ids I) (K : S.Keys D) :
    S.Upto S.EvLast (W.prog S b M) D (S.size D + q + n * (k + 1)) := by
  intro r E x D' s f
  induction W generalizing q n D M with
  | stop => cases x; exact (size_suf s).trans (by omega)
  | call c j ih =>
    obtain ⟨b1, w⟩ := w
    cases x with
    | old e x => exact (ih _ (w _) (i _) K x).trans (by omega)
    | @new _ _ v _ _ _ e x =>
      have := ih _ (w _) (i _) (K.ends (P := .call c .ret) (.new e .ret)) x
      have := size_cons_le (S := S) (D := D) (c, v)
      omega
  | check u Rs j ih =>
    obtain ⟨b1, w⟩ := w
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b1.ne'
    rw [Nat.succ_mul]
    rcases x.of_bind with x | ⟨o, D1, x, y⟩
    · obtain ⟨_, e, -⟩ := x.of_try; cases e
    obtain ⟨_, -, x⟩ := x.of_try
    rcases List.suffix_or_suffix_of_suffix s y.suf with c | c
    · have := cell_count_last H K a i.1 x c f; omega
    · have := cell_count_last H K a i.1 x List.suffix_rfl
        ((suffix_tail c).elim (fun e => e ▸ f) fun e => (f.suffix e).suffix (List.tail_suffix _))
      have := ih _ (w _) (i.2 _) (K.ends x) y
      simp only [Nat.succ_sub_one] at this
      omega

/-- **The cell count**, interleaved: up to and with the first event, a run of TV itself adds at most k + 1 cells. -/
theorem cell_count_mix [Nonempty T.V] (H : S.SoundBoth b) (K : S.Keys D) {k M u Rs} (a : Len (S.ver S.reg u) k)
    (x : Mix (S.TVBoth b M u Rs) D n E) (f : Free S.EvLast E.tail) : n ≤ k + 1 := by
  have v : ∀ {i F}, Mix (S.ver S.reg u) D i F → i ≤ k := fun y => by
    obtain ⟨r, F, z, l⟩ := y.solo fun _ _ => id
    have := a _ _ _ z; omega
  rcases x.of_bind with y | ⟨o, D1, i, j, rfl, y, e, z⟩
  · exact (v y).trans (Nat.le_succ _)
  refine add_le_add (v y) (mix_tight z (fun D' s h => .test fun t => .bind (visitBoth_tightLast H
    (K.mono h (y.suf.1.trans s)) h fun l m => ?_) fun _ _ => .ret) f)
  exact ⟨u, o, ⟨run_mono (h.get_mono s) e, t⟩, List.mem_singleton.1 m⟩
theorem pool_paysLast [Nonempty T.V] (H : S.SoundBoth b) {k} (a : ∀ u, Len (S.ver S.reg u) k) {W : WorldInterleaved T} {q r D'}
    (w : W.Bound q n) (K : S.Keys D) (l : List (P T (Finset (Tag T)) × ℕ))
    (cp : ∀ y ∈ l, ∀ i F, Mix y.1 D i F → Free S.EvLast F.tail → i ≤ y.2) (x : Ends (W.prog S b (l.map (·.1))) D r E)
    (s : D' <:+ E) (f : Free S.EvLast D'.tail) : S.size D' ≤ S.size D + q + n * (k + 1) + (l.map (·.2)).sum := by
  induction W generalizing q n D l with
  | stop => cases x; exact (size_suf s).trans (by omega)
  | call c j ih =>
    obtain ⟨b1, w⟩ := w
    cases x with
    | old e x => exact (ih _ (w _) K l cp x).trans (by omega)
    | @new _ _ v _ _ _ e x =>
      have := ih _ (w _) (K.ends (P := .call c .ret) (.new e .ret)) l (fun y m i F z => cp y m i F (.other e z)) x
      have := size_cons_le (S := S) (D := D) (c, v)
      omega
  | start M u Rs j ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero w.1.ne'
    have := ih w.2 K ((S.TVBoth b M u Rs, k + 1) :: l)
      (List.forall_mem_cons.2 ⟨fun i F z g => cell_count_mix H K (a u) z g, cp⟩) x
    simp only [Nat.succ_sub_one, List.map_cons, List.sum_cons, Nat.succ_mul] at this ⊢
    omega
  | turn j ih =>
    have := ih w K (l.rotate 1) (fun y m => cp y (List.mem_rotate.1 m)) (by rw [List.map_rotate]; exact x)
    rwa [((List.rotate_perm l 1).map _).sum_eq] at this
  | tick j ih =>
    rcases l with _ | ⟨⟨_ | _ | ⟨c, g⟩, m⟩, l⟩
    · exact ih _ (w _) K [] cp x
    · exact (ih _ (w _) K l (List.forall_mem_cons.1 cp).2 x).trans (by simp)
    · exact (ih _ (w _) K l (List.forall_mem_cons.1 cp).2 x).trans (by simp)
    obtain ⟨c1, c2⟩ := List.forall_mem_cons.1 cp
    cases x with
    | @old _ _ v _ _ _ e x =>
      exact ih _ (w _) K ((g v, m) :: l) (List.forall_mem_cons.2 ⟨fun i F z => c1 i F (.old e z), c2⟩) x
    | @new _ _ v _ _ _ e x =>
      rcases List.suffix_or_suffix_of_suffix s ((List.suffix_cons _ _).trans x.suf) with t | t
      · have := size_suf (S := S) t; omega
      rcases suffix_tail t with rfl | t
      · omega
      have := c1 _ _ (.new (v := v) e .halt) (f.suffix t)
      have := ih _ (w _) (K.ends (P := .call c .ret) (.new e .ret)) ((g v, m - 1) :: l) (List.forall_mem_cons.2
        ⟨fun i F z h => Nat.le_sub_one_of_lt (c1 _ F (.new e z) h), fun y m i F z => c2 y m i F (.other e z)⟩) x
      have := size_cons_le (S := S) (D := D) (c, v)
      simp only [List.map_cons, List.sum_cons] at *
      omega
/-- Q = set-up + q + n (k + 1), however the runs are interleaved -/
theorem uptoLast_mix [Nonempty T.V] (H : S.SoundBoth b) {k} (a : ∀ u, Len (S.ver S.reg u) k) {W : WorldInterleaved T} {q} (w : W.Bound q n)
    (K : S.Keys D) : S.Upto S.EvLast (W.prog S b []) D (S.size D + q + n * (k + 1)) :=
  fun _ _ x _ s f => pool_paysLast H a w K [] nofun x s f
end LazyTwins.Sys

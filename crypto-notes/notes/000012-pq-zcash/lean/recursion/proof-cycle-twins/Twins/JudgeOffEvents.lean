import Twins.InterleavedRuns
/-! Unfolding for the judge off the events. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {D D' E D0 : L T} {k q n : ℕ}
theorem AccG.intro (H : S.Base) (k : S.Keys D) (h : Free S.EvLast D) {u o W} (a : S.Semi D u o) (tb : S.tab D u = some W)
    (va : S.Sat D u W) (t : S.Opened (get D) u.id (S.Lam u.id W)) (c : ∀ c ∈ (S.frame u.id W).kids, S.AccG D c) :
    S.AccG D u := by
  refine ⟨⟨o, a⟩, fun y => y = u ∨ S.AccG D y, .inl rfl, ?_⟩
  rintro y _ (rfl | x) _
  · exact ⟨W, tb, va, t, fun y m => .inr (c y m)⟩
  · obtain ⟨W, z, f, c⟩ := x.step H k h
    exact ⟨W, f.tab, (f.out h List.suffix_rfl).1, (f.out h List.suffix_rfl).2, fun y m => .inr (c y m).1⟩
/-- each remembered mark is the node of an object that unfolds -/
def Fin (S : Sys T) (D : L T) (M : List (Tag T)) : Prop :=
  ∀ κ ∈ M, ∃ a o, S.Semi D a o ∧ κ = (a.id, a.rk, o.1) ∧ S.AccG D a
theorem Fin.later (H : S.Base) (k : S.Keys D) (h : Free S.EvLast D') (s : D <:+ D') {M} (x : S.Fin D M) : S.Fin D' M :=
  fun κ m => let ⟨a, o, i, j, l⟩ := x κ m; ⟨a, o, ⟨run_mono (h.get_mono s) i.1, i.2⟩, j, l.later H k h s⟩
theorem jud_ok (H : S.SoundL) (k : S.Keys D) (h : Free S.EvLast D) {n u o z M} (a : S.Semi D u o)
    (az : S.At D u (S.len u.id) z) (lt : S.size (older D z) < n) (fm : S.Fin D M) : Tight S.EvLast D (S.jud n u (D, M)) ∧
      ∀ x ∈ run (get D) (S.jud n u (D, M)), ∃ M', x = some (D, M') ∧ S.Fin D M' ∧ S.AccG D u := by
  induction n generalizing u o z M with
  | zero => cases lt
  | succ n ih =>
    obtain ⟨W, tb, va⟩ := readout_table_log H k (freeLast h) a
    have tb : S.tab D u = some W := tb
    simp only [jud, a.1, tb]
    split_ifs with m
    · refine ⟨.ret, fun x e => ⟨M, (Option.some.inj e).symm, fm, ?_⟩⟩
      obtain ⟨y, o', i, j, l⟩ := fm _ m
      obtain ⟨W', _, f, c⟩ := l.step H.toBase k h
      simp only [Prod.mk.injEq] at j
      have t' := f.tab
      have t := tb
      simp only [tab, a.1, i.1, Option.bind_some, j.1, j.2.1, j.2.2] at t t'
      cases t.symm.trans t'
      exact .intro H.toBase k h a tb va (j.1 ▸ (f.out h List.suffix_rfl).2) (j.1 ▸ fun y m => (c y m).1)
    have key : S.Opened (get D) u.id (S.Lam u.id W) → (run (get D) (S.app u.id W ((S.frame u.id W).kids.map (·.root))) =
        some u.root ∧ ∀ q ∈ S.pairs u.id (S.Lam u.id W), ∀ v ∈ get D q.1, ¬ S.trap q.1 v) ∧
        Tight S.EvLast D (every (S.jud n) (S.frame u.id W).kids (D, M)) ∧ ∀ x ∈ run (get D) (every (S.jud n)
          (S.frame u.id W).kids (D, M)), ∃ M', x = some (D, M') ∧ S.Fin D M' ∧ S.AccG D u := fun op => by
      obtain ⟨z', F, j⟩ := children_step H.toBase k h a tb va op
      cases az.uniq F.node
      refine ⟨⟨run_mono (h.get_mono (upto_suffix D z)) F.app, fun q _ v e x =>
        h.at (get_mem e) (.inl (.inr (.inr (.inr x))))⟩, ?_⟩
      suffices ∀ (l : List (Node T)) M, S.Fin D M → (∀ c ∈ l, c ∈ (S.frame u.id W).kids) →
          Tight S.EvLast D (every (S.jud n) l (D, M)) ∧ ∀ x ∈ run (get D) (every (S.jud n) l (D, M)),
            ∃ M', x = some (D, M') ∧ S.Fin D M' ∧ ∀ c ∈ l, S.AccG D c from (this _ M fm fun _ => id).imp_right
        fun g x m => (g x m).imp fun _ y => ⟨y.1, y.2.1, .intro H.toBase k h a tb va op y.2.2⟩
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
      exact (pairs_tight k h a tb r' E y').imp_right fun ⟨p, s, q⟩ => ⟨p, s, q.imp_left fun q => ⟨q.1, by rw [q.2]; rfl⟩⟩
    · obtain ⟨e, m⟩ := logged_run m
      rw [e, if_pos (key (each_pairs.1 m)).1]; exact (key (each_pairs.1 m)).2.1.bind fun _ _ => .ret
    · obtain ⟨y, m1, m2⟩ := run_bind_some.1 m
      obtain ⟨e, m1⟩ := logged_run m1
      rw [e, if_pos (key (each_pairs.1 m1)).1] at m2
      obtain ⟨y, m3, m4⟩ := run_bind_some.1 m2
      obtain ⟨M', rfl, f, g⟩ := (key (each_pairs.1 m1)).2.2 y m3
      exact ⟨_, (Option.some.inj m4).symm, List.forall_mem_cons.2 ⟨⟨u, o, a, rfl, g⟩, f⟩, g⟩
theorem hear_ok (H : S.SoundL) (K : S.Keys D) (hk : S.Adds k) {u M r} (fm : Free S.EvLast D → S.Fin D M)
    (x : Ends (S.hear u (D, M)) D r E) : (∀ D', D' <:+ E → Free S.EvLast D'.tail → S.size D' ≤ S.size D + k + 1) ∧
      (Free S.EvLast E → r = none ∨ ∃ M', r = some (some (E, M')) ∧ S.Fin E M' ∧ S.AccG E u) := by
  have ck : ∀ {r E}, Ends ((S.ver S.reg u).bind fun o => test (S.True' u o.2)) D r E → S.size E ≤ S.size D + k :=
    fun w => w.of_bind.elim (hk _ _ _ _) fun ⟨_, _, a, c⟩ => test_ends c ▸ hk _ _ _ _ a
  rcases x.of_bind with y1 | ⟨⟨_, D2⟩, _, y1, x2⟩
  · obtain ⟨_, w, -⟩ := logged_ends y1
    have := ck w
    exact ⟨fun D s _ => by have := size_suf (S := S) s; omega, fun _ => .inl (by rw [← x.ran, hear, run_bind, y1.ran]; rfl)⟩
  obtain ⟨_ | _, w, e⟩ := logged_ends y1 <;> cases e
  have l2 := ck w
  have j := fun f : Free S.EvLast D2 => by
    have k2 := K.ends w
    have a := (run_bind_some.1 w.ran).choose_spec
    have ac := (ver_at k2 f List.suffix_rfl a.1 le_rfl).choose_spec
    exact jud_ok (n := S.size D2) H k2 f ⟨a.1, run_test.1 a.2⟩ ac (let ⟨_, _, _, v, _, _, _, m, p⟩ := ac.ch k2
      size_lt (older_cons (f.get m)) p) ((fm (f.suffix w.suf)).later H.toBase K f w.suf)
  refine ⟨fun D s f => ?_, fun f => ?_⟩
  · rcases List.suffix_or_suffix_of_suffix s x2.suf with c | c
    · have := size_suf (S := S) c; omega
    rcases suffix_tail c with rfl | c
    · omega
    have := (j (f.suffix c)).1.size (S := S) x2 s f
    omega
  · obtain ⟨j1, j2⟩ := j (f.suffix x2.suf)
    rcases j1 _ _ x2 with rfl | ⟨p, s, ⟨-, c⟩ | c⟩
    · cases r with
      | none => exact .inl rfl
      | some y => exact .inr ((j2 y x2.ran).imp fun _ g => ⟨congrArg _ g.1, g.2⟩)
    · exact .inl c
    · exact absurd (f.suffix s) c
theorem court_ok (H : S.SoundL) (hk : S.Adds k) {W : World T} {M l r} (w : W.Bound q n) (K : S.Keys D) (s0 : D0 <:+ D)
    (fm : Free S.EvLast D → S.Fin D M ∧ ∀ y ∈ l, D0 <:+ y.1 ∧ y.1 <:+ D ∧ S.AccG y.1 y.2)
    (x : Ends (W.court S (D, M) l) D r E) :
    (∀ D', D' <:+ E → Free S.EvLast D'.tail → S.size D' ≤ S.size D + q + n * (k + 1)) ∧
      (Free S.EvLast E → ∃ l', r = some (some l') ∧ ∀ y ∈ l', D0 <:+ y.1 ∧ y.1 <:+ E ∧ S.AccG y.1 y.2) := by
  induction W generalizing q n D M l with
  | stop => cases x; exact ⟨fun _ s _ => (size_suf s).trans (by omega), fun f => ⟨l, rfl, (fm f).2⟩⟩
  | call c j ih =>
    obtain ⟨b1, w⟩ := w
    cases x with
    | old e x => exact (ih _ (w _) K s0 fm (by simpa [e] using x)).imp_left fun g D s f => (g D s f).trans (by omega)
    | @new _ _ v _ _ _ e x =>
      have sc := List.suffix_cons (c, v) D
      have := size_cons_le (S := S) (D := D) (c, v)
      exact (ih v (w _) (K.ends (P := .call c .ret) (.new e .ret)) (s0.trans sc) (fun f => ⟨(fm f.tail).1.later H.toBase K f sc,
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
    obtain ⟨h1, h2⟩ := hear_ok H K hk (fun f => (fm f).1) z'
    have old : Free S.EvLast D1 → ∀ y ∈ l, D0 <:+ y.1 ∧ y.1 <:+ D1 ∧ S.AccG y.1 y.2 := fun f y m =>
      let g := (fm (f.suffix z'.suf)).2 y m; ⟨g.1, g.2.1.trans z'.suf, g.2.2⟩
    have pay : (∀ D', D' <:+ E → Free S.EvLast D'.tail → S.size D' ≤ S.size D1 + q + (n + 1 - 1) * (k + 1)) →
        ∀ D', D' <:+ E → Free S.EvLast D'.tail → S.size D' ≤ S.size D + q + (n * (k + 1) + (k + 1)) := fun g D' s f => by
      rcases List.suffix_or_suffix_of_suffix s y.suf with c | c
      · have := h1 _ c f; omega
      · have := h1 _ List.suffix_rfl ((suffix_tail c).elim (fun e => e ▸ f) fun e => (f.suffix e).suffix (List.tail_suffix _))
        have := g D' s f
        simp only [Nat.add_sub_cancel] at this
        omega
    rcases o with _ | _ | s'
    · exact (ih _ (w _) (K.ends z') (s0.trans z'.suf) (fun f => ⟨(fm (f.suffix z'.suf)).1.later H.toBase K f z'.suf,
        old f⟩) y).imp_left pay
    · cases y
      exact ⟨fun D' s f => (h1 D' s f).trans (by omega), fun f => by rcases h2 f with e | ⟨_, e, -⟩ <;> cases e⟩
    · refine (ih _ (w _) (K.ends z') (s0.trans z'.suf) (fun f => ?_) y).imp_left pay
      rcases h2 f with e | ⟨_, e, a, c⟩ <;> cases e
      exact ⟨a, List.forall_mem_cons.2 ⟨⟨s0.trans z'.suf, List.suffix_rfl, c⟩, old f⟩⟩
end LazyTwins.Sys

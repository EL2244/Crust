import Twins.BothBindingsUnfolding
/-! The cell count of a run of TV for both bindings. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {b : Com T} {D D' E : L T} {α β : Type} {ev : L T → T.C → T.V → Prop}
/-- from D, the first new cell of P makes it refuse at once or shows an event -/
def Tight (ev : L T → T.C → T.V → Prop) (D : L T) (P : P T α) : Prop := ∀ r E, Ends P D r E →
  E = D ∨ ∃ p, p :: D <:+ E ∧ ((E = p :: D ∧ r = none) ∨ ¬ Free ev (p :: D))
theorem Tight.ret {a : α} : Tight ev D (.ret a) := fun _ _ x => by cases x; exact .inl rfl
theorem Tight.fail : Tight ev D (.fail : P T α) := fun _ _ x => by cases x; exact .inl rfl
theorem Tight.bind {P : P T α} {f : α → Sys.P T β} (a : Tight ev D P)
    (c : ∀ x, run (get D) P = some x → Tight ev D (f x)) : Tight ev D (P.bind f) := fun r E x => by
  rcases x.of_bind with y | ⟨o, D1, y, z⟩
  · have : r = none := by rw [← x.ran, run_bind, y.ran]; rfl
    exact this ▸ (a _ _ y).imp_right fun ⟨p, s, q⟩ => ⟨p, s, q.imp_left fun q => ⟨q.1, rfl⟩⟩
  · rcases a _ _ y with rfl | ⟨p, s, ⟨-, q⟩ | q⟩
    · exact c o y.ran _ _ z
    · cases q
    · exact .inr ⟨p, s.trans z.suf, .inr q⟩
theorem Tight.test {p : Prop} {f : Unit → P T α} (c : p → Tight ev D (f ())) : Tight ev D ((test p).bind f) :=
  fun r E x => x.of_test.elim (fun y => .inl y.2) fun y => c y.1 _ _ y.2
theorem Tight.call {c : T.C} {p : T.V → Prop} {f : T.V → Unit → P T α} (n : get D c = none → ∀ v, p v → ev D c v)
    (o : ∀ v, get D c = some v → p v → Tight ev D (f v ())) :
    Tight ev D (.call c fun v => (LazyTwins.test (p v)).bind (f v)) := fun r E x => by
  cases x with
  | old g y => exact Tight.test (o _ g) _ _ y
  | @new _ _ v _ _ _ g y =>
    refine .inr ⟨_, y.suf, ?_⟩
    by_cases q : p v
    · exact .inr fun F => F.2.1 (n g v q)
    · simp only [LazyTwins.test, q, ite_false, Prog.bind] at y; cases y; exact .inl ⟨rfl, rfl⟩
theorem Tight.each {γ} {f : γ → P T Unit} {l : List γ} (h : ∀ a ∈ l, Tight ev D (f a)) : Tight ev D (each f l) := by
  induction l with
  | nil => exact .ret
  | cons a l ih => exact (h a List.mem_cons_self).bind fun _ _ => ih fun x m => h x (List.mem_cons_of_mem _ m)
theorem Tight.ask (k : S.Keys D') {e : Ent T} {p : T.V → Prop} {f : T.V → Unit → P T α}
    (n : ∀ v, p v → S.Armed D (e.cls, S.dg v)) (o : ∀ v, S.Has D e v → p v → Tight (S.EvBoth b) D (f v ())) :
    Tight (S.EvBoth b) D ((S.ask (e.dom.bind S.ks) e).bind fun v => (LazyTwins.test (p v)).bind (f v)) := by
  unfold Sys.ask
  split
  · rename_i c x
    have := parse_cell k (e := e) x
    exact .call (fun _ v q => .inl (.inl (.inr (.inl (cls_parse this ▸ n v q))))) fun v g => o v ⟨c, get_mem g, this⟩
  · exact .fail
theorem Tight.size {P : P T α} (o : Tight ev D P) {r} (x : Ends P D r E) (s : D' <:+ E) (f : Free ev D'.tail) :
    S.size D' ≤ S.size D + 1 := by
  rcases o _ _ x with rfl | ⟨p, a, ⟨rfl, -⟩ | c⟩
  · exact (size_suf s).trans (Nat.le_succ _)
  · exact (size_suf s).trans (size_cons_le p)
  · rcases List.suffix_or_suffix_of_suffix s a with d | d
    · exact (size_suf d).trans (size_cons_le p)
    · rcases suffix_tail d with rfl | d
      · exact size_cons_le p
      · exact absurd (f.suffix d) c

theorem down_tight (k : S.Keys D') {d c bs ss g} (a : S.Armed D (.node d bs.length, g)) :
    Tight (S.EvBoth b) D (S.down d c bs ss g) := by
  induction bs generalizing ss g with
  | nil => exact .ask k (e := .leaf d c) (fun v q => q ▸ a) fun _ _ _ => .ret
  | cons x bs ih =>
    cases ss with
    | nil => exact .fail
    | cons s ss =>
      exact .ask k (e := .node d _ _ _) (fun v q => q ▸ a) fun v ⟨y, y1, y2⟩ _ =>
        ih ⟨_, y1, _, y2, by cases x <;> simp [Arm]⟩
theorem fit_tight (H : S.SoundBoth b) (k : S.Keys D) (h : Free S.Ev D) {u o y} (a : S.Semi D u o) :
    Tight (S.EvBoth b) D (S.fit b (S.link u o.2) y) := by
  cases y with
  | inl R => exact .ask k (e := .rcd _ R) (fun v q => q.1 ▸ a.armed k) fun _ _ _ => .ret
  | inr y =>
    refine .test fun n => .each fun q _ => ?_
    obtain ⟨t, x, c, e1, -, -, -, P⟩ := read_tr k h a
    obtain ⟨t', p, m, v, -, -, -, x4, z, x5, x6⟩ := c.at (j := b.an u.id)
      (by have := P.1; have := (H.an u.id).1; simp only at *; omega)
    simp only [link, a.tag H k h, H.am u.id o.2 n.1 (m, v) (by rw [← e1, clear, nth_map, x4]; rfl)]
    refine .ask k (e := .root _ _) (fun w r => ⟨_, x5, _, x6, .inr (.inr ⟨_, r.1, .inl rfl⟩)⟩) fun w f r => ?_
    have f := f.find (freeClash h)
    simp only [Ent.cls] at f
    split
    · rename_i g e
      exact down_tight k ⟨_, x5, _, x6, .inr (.inr ⟨_, r.1, .inr ⟨g, by
        simpa [cap, f] using List.mem_of_getElem? e, by rw [r.2]⟩⟩)⟩
    · exact .fail
theorem Reg.tight {ev'} (h : Free ev' D) {z i R} (r : S.Reg b D z i R) :
    Tight (S.EvBoth b) D (each (fun q => .call q.1 fun w => test (S.ok q.2 w)) (S.pairs i R)) := by
  unfold Reg at r
  generalize S.pairs i R = l at r
  induction l with
  | nil => exact .ret
  | cons q l ih =>
    refine .call (fun g w o => (r q (List.find?_cons_of_pos ?_) w o).2) fun w g o => ih fun y e => r y ?_
    · cases n : get (LazyTwins.older D z) q.1 with
      | none => simp
      | some y => rw [h.get_mono (older_suffix D z) _ _ n] at g; cases g
    · have n : ¬ get (LazyTwins.older D z) q.1 = none := fun n =>
        (r q (List.find?_cons_of_pos (by simpa using n)) w o).1 g
      rw [List.find?_cons_of_neg (by simpa using n)]; exact e
theorem visitBoth_tight (H : S.SoundBoth b) (k : S.Keys D) (h : Free (S.EvBoth b) D) {Rs A ls} (g : ∀ l ∈ ls, S.Good D l) :
    Tight (S.EvBoth b) D (S.visitBoth b Rs A ls) := by
  induction A, ls using S.visitBoth_ind b with
  | nil A => rw [visitBoth]; exact .ret
  | cons A l ls ih1 ih2 =>
    obtain ⟨g1, g2⟩ := List.forall_mem_cons.1 g
    rw [visitBoth]
    split
    · exact .fail
    rename_i x _
    obtain ⟨c, o, a, e⟩ := id g1
    refine Tight.bind (e ▸ fit_tight H k (freeBoth h) a) fun _ f => ?_
    split_ifs with m
    · obtain ⟨_, _, _, _, -, -, -, -, -, r, -⟩ := (fit_tied H k (freeBoth h) a (e ▸ f)).read H k h a
      exact Tight.bind (e ▸ r.tight h) fun _ t => ih1 _ m fun j q =>
        (List.mem_append.1 q).elim ((g1.open H k h f (each_pairs.1 t)).1 j) (g2 j)
    · exact ih2 g2

theorem cell_count_both (H : S.SoundBoth b) (K : S.Keys D) {k} (a : S.Adds k) {M u Rs r} (x : Ends (S.TVBoth b M u Rs) D r E)
    (s : D' <:+ E) (f : Free (S.EvBoth b) D'.tail) : S.size D' ≤ S.size D + k + 1 := by
  rcases x.of_bind with x | ⟨o, D1, x, y⟩
  · exact (size_suf s).trans ((a _ _ _ _ x).trans (Nat.le_succ _))
  have e := a _ _ _ _ x
  rcases List.suffix_or_suffix_of_suffix s y.suf with c | c
  · exact (size_suf c).trans (e.trans (Nat.le_succ _))
  rcases suffix_tail c with rfl | c
  · exact e.trans (Nat.le_succ _)
  refine (Tight.size (.test fun t => .bind (visitBoth_tight H (K.ends x) (f.suffix c) fun l m =>
    ⟨u, o, ⟨x.ran, t⟩, List.mem_singleton.1 m⟩) fun _ _ => .ret) y s f).trans (Nat.succ_le_succ e)
theorem world_paysBoth (H : S.SoundBoth b) {k} (a : S.Adds k) (W : WorldMemo T) {M q n r} (w : W.Bound q n) (K : S.Keys D)
    (x : Ends (W.prog S b M) D r E) (s : D' <:+ E) (f : Free (S.EvBoth b) D'.tail) :
    S.size D' ≤ S.size D + q + n * (k + 1) := by
  induction W generalizing q n D M with
  | stop => cases x; exact (size_suf s).trans (by omega)
  | call c j ih =>
    obtain ⟨b1, w⟩ := w
    cases x with
    | old e x => exact (ih _ (w _) K x).trans (by omega)
    | @new _ _ v _ _ _ e x =>
      have := ih _ (w _) (K.ends (P := .call c .ret) (.new e .ret)) x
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
    · have := cell_count_both H K a x c f; omega
    · have := cell_count_both H K a x List.suffix_rfl
        ((suffix_tail c).elim (fun e => e ▸ f) fun e => (f.suffix e).suffix (List.tail_suffix _))
      have := ih _ (w _) (K.ends x) y
      simp only [Nat.succ_sub_one] at this
      omega
end LazyTwins.Sys

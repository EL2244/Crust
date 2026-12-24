import Twins.VisitedLinks
/-! Who pays for the verifier's calls. -/
open Classical
namespace LazyTwins
section
variable {C V α β : Type} {P : Prog C V α} {D L : Log C V} {r : Option α}
theorem Ends.suf (h : Ends P D r L) : D <:+ L := by
  induction h with
  | ret => exact List.suffix_rfl
  | fail => exact List.suffix_rfl
  | old _ _ ih => exact ih
  | new _ _ ih => exact (List.suffix_cons _ _).trans ih
theorem get_cons_new {c v x w} (n : get D c = none) (e : get D x = some w) : get ((c, v) :: D) x = some w := by
  have : c ≠ x := fun q => by rw [q, e] at n; cases n
  simp [get, this, e]
theorem Ends.keep (h : Ends P D r L) : ∀ c v, get D c = some v → get L c = some v := by
  induction h with
  | ret => exact fun _ _ => id
  | fail => exact fun _ _ => id
  | old _ _ ih => exact ih
  | new n _ ih => exact fun c v e => ih c v (get_cons_new n e)
/-- the final log holds all calls of the run -/
theorem Ends.ran (h : Ends P D r L) : run (get L) P = r := by
  induction h with
  | ret => rfl
  | fail => rfl
  | old e h ih => simp [h.keep _ _ e, ih]
  | @new c k v D r L n h ih => simp [h.keep c v (by simp [get]), ih]
theorem Ends.of_bind {f : α → Prog C V β} {r : Option β} (h : Ends (P.bind f) D r L) :
    Ends P D none L ∨ ∃ a D1, Ends P D (some a) D1 ∧ Ends (f a) D1 r L := by
  induction P generalizing D with
  | ret a => exact .inr ⟨a, D, .ret, h⟩
  | fail => cases h; exact .inl .fail
  | call c k ih =>
    cases h with
    | old e h => exact (ih _ h).imp (.old e) fun ⟨a, D1, x, y⟩ => ⟨a, D1, .old e x, y⟩
    | new e h => exact (ih _ h).imp (.new e) fun ⟨a, D1, x, y⟩ => ⟨a, D1, .new e x, y⟩
theorem Ends.of_try {r : Option (Option α)} (h : Ends P.try D r L) : ∃ x, r = some x ∧ Ends P D x L := by
  induction P generalizing D with
  | ret a => cases h; exact ⟨_, rfl, .ret⟩
  | fail => cases h; exact ⟨_, rfl, .fail⟩
  | call c k ih =>
    cases h with
    | old e h => exact let ⟨x, a, b⟩ := ih _ h; ⟨x, a, .old e b⟩
    | new e h => exact let ⟨x, a, b⟩ := ih _ h; ⟨x, a, .new e b⟩
theorem Ends.of_test {p : Prop} {f : Unit → Prog C V α} (h : Ends ((test p).bind f) D r L) :
    (¬ p ∧ L = D) ∨ (p ∧ Ends (f ()) D r L) := by
  unfold test at h; split_ifs at h with e
  · exact .inr ⟨e, h⟩
  · cases h; exact .inl ⟨e, rfl⟩
theorem suffix_tail {γ} {A B : List γ} (h : A <:+ B) : A = B ∨ A <:+ B.tail := by
  cases B with
  | nil => exact .inr h
  | cons b B => exact List.suffix_cons_iff.1 h
end
namespace Sys
variable {T : Ty} {S : Sys T} {D D' E : L T}
theorem size_suf (h : D <:+ D') : S.size D ≤ S.size D' := h.sublist.countP_le
theorem size_cons_le (p) : S.size (p :: D) ≤ S.size D + 1 := by
  unfold size; rw [List.countP_cons]; split_ifs <;> simp
theorem Keys.ends {α} {P : P T α} {r} (k : S.Keys D) (h : Ends P D r E) : S.Keys E :=
  ⟨k.inj, fun d => run_mono h.keep (k.key d), fun _ m => h.suf.subset (k.cst m)⟩

theorem late_false (H : S.Sound) (h : Free S.LatePair D) {z v q w} (m : (z, v) ∈ D) (l : S.late D z = some q)
    (g : get D q.1 = some w) : ¬ S.ok q.2 w := by
  intro o
  have l0 := l
  unfold late at l
  split at l
  · rename_i i R p
    have n : get (older D z) q.1 = none := by simpa using List.find?_some l
    rcases h.tri (get_mem g) m with e | e | e
    · exact H.norec i R q (List.mem_of_find?_eq_some l) ((cell_parse p).trans (by cases e; rfl))
    · exact get_none n w e
    · refine h.at (get_mem g) ⟨_, e, q.2, ?_, o⟩
      rw [← l0]; unfold late
      rw [h.older_eq (older_suffix D q.1) e]
  · cases l

/-- the run added nothing, or its first new entry ended it or showed an event -/
def One (S : Sys T) (D E : L T) : Prop := E = D ∨ ∃ p, p :: D <:+ E ∧ (E = p :: D ∨ ¬ Free S.Ev (p :: D))

theorem One.size (o : S.One D E) (s : D' <:+ E) (f : Free S.Ev D'.tail) : S.size D' ≤ S.size D + 1 := by
  rcases o with rfl | ⟨p, a, rfl | b⟩
  · exact (size_suf s).trans (Nat.le_succ _)
  · exact (size_suf s).trans (size_cons_le p)
  · rcases List.suffix_or_suffix_of_suffix s a with c | c
    · exact (size_suf c).trans (size_cons_le p)
    · rcases suffix_tail c with rfl | c
      · exact size_cons_le p
      · exact absurd (f.suffix c) b

theorem pairs_one (H : S.Sound) (h : Free S.Ev D) {z v} (m : (z, v) ∈ D) {α} {f : Unit → P T α} {r}
    {l : List (T.C × T.Tst)} (e : S.late D z = l.find? fun q => get (older D z) q.1 = none)
    (x : Ends ((each (fun q => .call q.1 fun w => test (S.ok q.2 w)) l).bind f) D r E) :
    S.One D E ∨ (∀ q ∈ l, ∃ w ∈ get D q.1, S.ok q.2 w) ∧ Ends (f ()) D r E := by
  induction l with
  | nil => exact .inr ⟨by simp, x⟩
  | cons q l ih =>
    simp only [each, Prog.bind] at x
    cases x with
    | @old _ _ w _ _ _ g x =>
      by_cases o : S.ok q.2 w
      · simp only [test, o, if_true, Prog.bind] at x
        have n : ¬ get (older D z) q.1 = none := fun n =>
          late_false H (Ev.noLate h) m (e.trans (List.find?_cons_of_pos (by simpa using n))) g o
        exact (ih (e.trans (List.find?_cons_of_neg (by simpa using n))) x).imp_right fun ⟨a, b⟩ =>
          ⟨List.forall_mem_cons.2 ⟨⟨w, g, o⟩, a⟩, b⟩
      · simp only [test, o, if_false, Prog.bind] at x
        cases x; exact .inl (.inl rfl)
    | @new _ _ w _ _ _ g x =>
      refine .inl (.inr ⟨_, x.suf, ?_⟩)
      by_cases o : S.ok q.2 w
      · refine .inr fun F => F.2.1 (.inr (.inr (.inl ⟨_, m, q.2, e.trans (List.find?_cons_of_pos ?_), o⟩)))
        cases n : get (older D z) q.1 with
        | none => simp
        | some y => rw [h.get_mono (older_suffix D z) _ _ n] at g; cases g
      · simp only [test, o, if_false, Prog.bind] at x
        cases x; exact .inl rfl

theorem visit_one (H : S.Sound) (k : S.Keys D) (h : Free S.Ev D) {Rs A ls r}
    (s : ∀ l ∈ ls, ∃ c o, S.Semi D c o ∧ l = S.link c o.2) (x : Ends (S.visit Rs A ls) D r E) : S.One D E := by
  induction A, ls using S.visit_ind Rs with
  | nil A => rw [visit] at x; cases x; exact .inl rfl
  | cons A l ls ih1 ih2 =>
    obtain ⟨⟨c, o, a, rfl⟩, s'⟩ := List.forall_mem_cons.1 s
    rw [visit] at x
    split at x
    · cases x; exact .inl rfl
    rename_i R _
    cases e : S.enc none (.rcd c.id R) with
    | none => simp only [ask, link, e, Prog.bind] at x; cases x; exact .inl rfl
    | some z =>
      have p := parse_cell k (e := .rcd c.id R) e
      simp only [ask, link, e, Prog.bind] at x
      cases x with
      | @old _ _ v _ _ _ g x =>
        rcases x.of_test with ⟨-, rfl⟩ | ⟨⟨b, v0⟩, x1⟩
        · exact .inl rfl
        by_cases m : c.lam ∈ A
        · erw [dif_pos m] at x1
          rcases pairs_one H h (get_mem g) (l := S.pairs c.id R) (by simp only [late, p]) x1 with y | ⟨t, x2⟩
          · exact y
          obtain ⟨W, -, -, -, out, n, j⟩ := step H k h a (ask_iff.2 ⟨z, e, g⟩) b v0 t
          refine ih1 R m (fun l q => (List.mem_append.1 q).elim (fun q => ?_) (s' l)) x2
          obtain ⟨y, y1, rfl⟩ := List.mem_map.1 (n ▸ q)
          exact ⟨y, out y, (j y y1).1, rfl⟩
        · erw [dif_neg m] at x1; exact ih2 s' x1
      | @new _ _ v _ _ _ g x =>
        refine .inr ⟨_, x.suf, ?_⟩
        rcases x.of_test with ⟨-, rfl⟩ | ⟨⟨b, -⟩, -⟩
        · exact .inl rfl
        · refine .inr fun F => F.2.1 (.inl (.inr (.inl ?_)))
          rw [cls_of_parse p, b]; exact a.armed k

/-- every run of the native verifier (key, header, steps, openings) adds at most k entries in classes -/
def Adds (S : Sys T) (k : ℕ) : Prop := ∀ u D r E, Ends (S.ver S.reg u) D r E → S.size E ≤ S.size D + k

theorem pays (H : S.Sound) (K : S.Keys D) {k} (a : S.Adds k) {u Rs A r}
    (x : Ends ((S.ver S.reg u).bind fun o => (test (S.True' u o.2)).bind fun _ => S.visit Rs A [S.link u o.2]) D r E)
    (s : D' <:+ E) (f : Free S.Ev D'.tail) : S.size D' ≤ S.size D + k + 1 := by
  rcases x.of_bind with x | ⟨o, D1, x, y⟩
  · exact (size_suf s).trans ((a _ _ _ _ x).trans (Nat.le_succ _))
  have b := a _ _ _ _ x
  rcases List.suffix_or_suffix_of_suffix s y.suf with c | c
  · exact (size_suf c).trans (b.trans (Nat.le_succ _))
  rcases suffix_tail c with rfl | c
  · exact b.trans (Nat.le_succ _)
  rcases y.of_test with ⟨-, rfl⟩ | ⟨t, y⟩
  · exact (size_suf s).trans (b.trans (Nat.le_succ _))
  exact ((visit_one H (K.ends x) (f.suffix c) (fun l m => ⟨u, o, ⟨x.ran, t⟩, List.mem_singleton.1 m⟩) y).size
    s f).trans (Nat.succ_le_succ b)

theorem cell_count (H : S.Sound) (K : S.Keys D) {k} (a : S.Adds k) {u Rs r} (x : Ends (S.TV u Rs) D r E)
    (s : D' <:+ E) (f : Free S.Ev D'.tail) : S.size D' ≤ S.size D + k + 1 := pays H K a x s f

theorem world_pays (H : S.Sound) {k} (a : S.Adds k) (W : World T) {q n r} (b : W.Bound q n) (K : S.Keys D)
    (x : Ends (W.prog S) D r E) (s : D' <:+ E) (f : Free S.Ev D'.tail) : S.size D' ≤ S.size D + q + n * (k + 1) := by
  induction W generalizing q n D with
  | stop => cases x; exact (size_suf s).trans (by omega)
  | call c j ih =>
    obtain ⟨b1, b⟩ := b
    cases x with
    | old e x => exact (ih _ (b _) K x).trans (by omega)
    | @new _ _ v _ _ _ e x =>
      have := ih _ (b _) (K.ends (P := .call c .ret) (.new e .ret)) x
      have := size_cons_le (S := S) (D := D) (c, v)
      omega
  | check u Rs j ih =>
    obtain ⟨b1, b⟩ := b
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b1.ne'
    rw [Nat.succ_mul]
    rcases x.of_bind with x | ⟨o, D1, x, y⟩
    · obtain ⟨_, e, -⟩ := x.of_try; cases e
    obtain ⟨_, -, x⟩ := x.of_try
    rcases List.suffix_or_suffix_of_suffix s y.suf with c | c
    · have := cell_count H K a x c f; omega
    · have := cell_count H K a x List.suffix_rfl ((suffix_tail c).elim (fun e => e ▸ f) fun e => (f.suffix e).suffix (List.tail_suffix _))
      have := ih _ (b _) (K.ends x) y
      simp only [Nat.succ_sub_one] at this
      omega

/-- If Q bounds the entries up to the first event and none shows among Q entries, none shows. -/
theorem free_of_bound {Q} (b : ∀ D, D <:+ E → Free S.Ev D.tail → S.size D ≤ Q)
    (n : ¬ ∃ D, D <:+ E ∧ S.size D ≤ Q ∧ ¬ Free S.Ev D) : Free S.Ev E := by
  suffices ∀ D, D <:+ E → Free S.Ev D from this E List.suffix_rfl
  intro D s
  induction D with
  | nil => trivial
  | cons p D ih => exact by_contra fun x => n ⟨_, s, b _ s (ih ((List.suffix_cons _ _).trans s)), x⟩
end Sys
end LazyTwins

import Refine.ChainStreams.Proof.Drawn
/-! # What a holder sends -/
namespace Refine.ChainStreams.Spec
open Common (Bytes)
variable {B : ℕ} {P : Type} [LinearOrder P]

theorem agrees : Holds Agrees := fun _ _ _ s xs _ _ _ => by simp only [Agrees, run_log]

theorem serves : Holds Serves := by
  intro P _ B s xs _ _ _ x hx p n d a e hn
  cases xs with
  | nil => simp [run] at hx
  | cons y xs =>
    obtain rfl : (y, (step s y).2) = x := by simpa [run] using hx
    dsimp only at e
    subst e
    obtain ⟨fresh, rep, a1, a2, a3, a4, a5, a6⟩ := Streams.draw_form n d (s.earned + saved) (s.mark p n) a.place (min 16 a.count) 0
      a.again (s.mark p n) (s.debt p) le_rfl (le_max_left ..)
    rw [Nat.zero_mul, Nat.add_zero, or_mark _ hn] at a3
    refine ⟨fresh, rep, a1, a2, ?_, fun j hj => by simpa using (a4 j hj).2, fun j => by simpa using a5 j,
      fun c g q r => a6 (by omega) g (by simpa using q) (by simpa using r)⟩
    simp only [step, Streams.serve, a3, List.map_append, List.map_map]
    rfl

omit [LinearOrder P] in
theorem Streams.each_wants (s : Streams P) (f : P → Lane → Lane × List Message)
    (hf : ∀ p l, ∀ m ∈ (f p l).2, ∃ n a, m = .want n a) : ∀ m ∈ (s.each f).2, ∃ n a, m.2 = .want n a := by
  intro m hm
  obtain ⟨x, -, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
  exact hf _ _ m' hm'

theorem Streams.wants_rest (w : Wanted P) (s : Streams P) : (w.foldl Streams.want s).served = s.served ∧
    (w.foldl Streams.want s).spent = s.spent ∧ (w.foldl Streams.want s).ticks = s.ticks := by
  induction w generalizing s with
  | nil => simp
  | cons x w ih => exact ih (s.want x)

/-- Only serve sends chunks. Of the other calls, only forget and renew change `served`, and only close changes `spent`. -/
theorem step_reader (s : Streams P) (x : Call P) :
    (∃ q m d a, x = .serve q m d a) ∨ ((∀ m ∈ (step s x).2.1, ∃ n a, m.2 = .want n a) ∧
      ((∃ held, x = .forget held) ∨ (∃ m, x = .renew m) ∨ (step s x).1.served = s.served) ∧
      (x = .close ∨ (step s x).1.spent = s.spent)) := by
  cases x with
  | keep w =>
    have a := Streams.wants_rest w (s.pruned w)
    refine .inr ⟨fun m hm => ?_, .inr (.inr a.1), .inr a.2.1⟩
    rcases List.mem_append.1 hm with hm | hm
    · refine Streams.each_wants _ _ (fun p l m hm => ?_) m hm
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hm; exact ⟨_, _, rfl⟩
    · exact Streams.each_wants _ _ (fun p l => l.fill_wants _ _ _) m hm
  | tick =>
    exact .inr ⟨Streams.each_wants { s with ticks := s.ticks + 1 }
      (fun p l => l.tick (s.ticks + 1) s.window ((look s.busy p).getD 0)) fun p l => l.tick_wants _ _ _, .inr (.inr rfl), .inr rfl⟩
  | take q m total place b =>
    right
    simp only [step, Streams.take]
    split
    · simp
    · refine ⟨fun y hy => ?_, .inr (.inr rfl), .inr rfl⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact Lane.take_wants _ _ _ _ _ _ _ _ z hz
  | serve q m d a => exact .inl ⟨_, _, _, _, rfl⟩
  | forget held => exact .inr ⟨by simp [step], .inl ⟨_, rfl⟩, .inr rfl⟩
  | renew m => exact .inr ⟨by simp [step], .inr (.inl ⟨_, rfl⟩), .inr rfl⟩
  | close => exact .inr ⟨by simp [step], .inr (.inr rfl), .inl rfl⟩

/-! ## Each byte once -/
theorem sent_cons (p : P) (n : Name) (x : Call P × Out P) (log : List (Call P × Out P)) : sent p n (x :: log) =
    (x.2.1.filterMap fun m => if m.1 = p then spanOf n m.2 else none) ++ sent p n log := by
  simp only [sent, List.flatMap_cons]
  congr 2
  funext ⟨q, m⟩
  cases m <;> by_cases c : q = p <;> simp [spanOf, c]

theorem step_fresh (s : Streams P) (x : Call P) (p : P) (n : Name) (hn : n.kind < 128)
    (hx : x ≠ .renew n ∧ ∀ held, x = .forget held → held n.piece) :
    let l := (step s x).2.1.filterMap fun m => if m.1 = p then spanOf n m.2 else none
    s.mark p n ≤ (step s x).1.mark p n ∧ (∀ y ∈ l, s.mark p n ≤ y.1 ∧ y.1 + y.2 ≤ (step s x).1.mark p n) ∧
      l.Pairwise fun y z => y.1 + y.2 ≤ z.1 := by
  intro l
  rcases step_reader s x with ⟨q, m, d, a, rfl⟩ | ⟨a, b, -⟩
  · by_cases c : q = p ∧ m = n
    · obtain ⟨rfl, rfl⟩ := c
      have := Streams.draw_fresh m hn d (s.earned + saved) (min 16 a.count) a.place a.again (s.mark q m) (s.debt q)
      have e : l = (s.serve q m d a).2.filterMap (spanOf m) := by simp [l, step, List.filterMap_map, Function.comp_def]
      have f : (step s (.serve q m d a)).1.mark q m = (Streams.draw m d (s.earned + saved) (min 16 a.count) a.place a.again
          (s.mark q m) (s.debt q)).2.1 := by simp [step, Streams.serve, Streams.mark, look_put]
      rw [e, f]
      exact ⟨this.1, this.2.1, this.2.2.1⟩
    · have e : l = [] := by
        by_cases d : q = p
        · subst d
          simpa [l, step, List.filterMap_map, Function.comp_def, Streams.serve] using
            Streams.draw_other m n hn (fun e => c ⟨rfl, e⟩) _ _ _ _ _ _ _
        · simp [l, step, List.filterMap_map, Function.comp_def, d]
      have f : (step s (.serve q m d a)).1.mark p n = s.mark p n := by
        have : toLex (p, n) ≠ toLex (q, m) := fun e => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (toLex.injective e); exact c ⟨rfl, rfl⟩
        simp only [step, Streams.serve, Streams.mark, look_put, if_neg this]
      simp [e, f]
  · have e : l = [] := List.filterMap_eq_nil_iff.2 fun m hm => by
      obtain ⟨k, y, h⟩ := a m hm
      simp [h, spanOf]
    have f : (step s x).1.mark p n = s.mark p n := by
      rcases b with ⟨held, rfl⟩ | ⟨m, rfl⟩ | b
      · have := look_filter (fun k : P ×ₗ Name => held (ofLex k).2.piece) s.served (toLex (p, n))
        simp only [step, Streams.forget, Streams.mark, this, ofLex_toLex, hx.2 held rfl, if_true]
      · have := look_filter (fun k : P ×ₗ Name => decide ((ofLex k).2 ≠ m)) s.served (toLex (p, n))
        have ne : n ≠ m := fun e => hx.1 (by rw [e])
        simp only [step, Streams.renew, Streams.mark, this]
        simp [ne]
      · simp only [Streams.mark, b]
    simp [e, f]

theorem run_fresh (s : Streams P) (xs : List (Call P)) (p : P) (n : Name) (hn : n.kind < 128)
    (hx : ∀ x ∈ (run s xs).2, x.1 ≠ .renew n ∧ ∀ held, x.1 = .forget held → held n.piece) :
    (∀ x ∈ sent p n (run s xs).2, s.mark p n ≤ x.1) ∧ (sent p n (run s xs).2).Pairwise fun x y => x.1 + x.2 ≤ y.1 := by
  induction xs generalizing s with
  | nil => simp [run, sent]
  | cons x xs ih =>
    have a := step_fresh s x p n hn (hx _ List.mem_cons_self)
    have b := ih (step s x).1 fun y hy => hx y (List.mem_cons_of_mem _ hy)
    rw [run, sent_cons]
    refine ⟨fun y hy => ?_, List.pairwise_append.2 ⟨a.2.2, b.2, fun y hy z hz => le_trans (a.2.1 y hy).2 (b.1 z hz)⟩⟩
    rcases List.mem_append.1 hy with hy | hy
    exacts [(a.2.1 y hy).1, le_trans a.1 (b.1 y hy)]

theorem fresh : Holds Fresh := fun _ _ _ s xs _ _ _ p n hn hx => run_fresh s xs p n hn hx

/-! ## The allowance -/
theorem repeats_cons (p : P) (x : Call P × Out P) (log : List (Call P × Out P)) : repeats p (x :: log) =
    (x.2.1.map fun m => if m.1 = p then costOf m.2 else 0).sum + repeats p log := by
  simp only [repeats, List.flatMap_cons, List.sum_append]
  congr 3
  funext ⟨q, m⟩
  cases m <;> by_cases c : q = p <;> simp [costOf, c]

omit [LinearOrder P] in
theorem Streams.earned_eq (s : Streams P) : s.earned = s.ticks * 2 ^ 16 := by
  rw [Streams.earned, show 16 * chunk = 2 ^ 16 * refill from rfl, ← Nat.mul_assoc]
  exact Nat.mul_div_cancel _ (by decide)

theorem step_debt {s : Streams P} (h : s.Good B) {x : Call P} (hx : x.Fits B) (p : P)
    (hk : ∀ q n d a, x = .serve q n d a → n.kind < 128) :
    s.debt p + ((step s x).2.1.map fun m => if m.1 = p then costOf m.2 else 0).sum ≤ (step s x).1.debt p := by
  have t : s.earned ≤ (step s x).1.earned := by
    rw [Streams.earned_eq, Streams.earned_eq, (step_good h hx).2.2.1]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  rcases step_reader s x with ⟨q, m, d, a, rfl⟩ | ⟨a, -, b⟩
  · by_cases c : q = p
    · subst c
      have := (Streams.draw_fresh m (hk _ _ _ _ rfl) d (s.earned + saved) (min 16 a.count) a.place a.again (s.mark q m)
        (s.debt q)).2.2.2
      refine le_trans (le_of_eq ?_) (le_max_right ..)
      simp [step, Streams.serve, look_put, this, Function.comp_def]
    · simp [step, Streams.serve, Streams.debt, Streams.earned, look_put, c, Ne.symm c, Function.comp_def]
  · have e : ((step s x).2.1.map fun m => if m.1 = p then costOf m.2 else 0).sum = 0 := List.sum_eq_zero fun v hv => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hv
      obtain ⟨k, y, h⟩ := a m hm
      simp [h, costOf]
    rw [e, Nat.add_zero]
    rcases b with rfl | b
    · unfold Streams.debt
      cases e : look s.spent p with
      | none => simpa using .inl t
      | some v =>
        by_cases c : s.earned < v
        · have : look (step s .close).1.spent p = some v :=
            look_of_mem (h.maps.2.1.filter _) (List.mem_filter.2 ⟨mem_of_look e, by simpa using c⟩)
          rw [this]; exact max_le_max_right _ t
        · simp only [Option.getD_some]; omega
    · unfold Streams.debt; rw [b]; exact max_le_max_right _ t

theorem run_debt {s : Streams P} (h : s.Good B) {xs : List (Call P)} (hx : ∀ x ∈ xs, x.Fits B) (p : P)
    (hk : ∀ x ∈ (run s xs).2, ∀ q n d a, x.1 = .serve q n d a → n.kind < 128) :
    s.debt p + repeats p (run s xs).2 ≤ (run s xs).1.debt p := by
  induction xs generalizing s with
  | nil => simp [run, repeats]
  | cons x xs ih =>
    have a := step_debt h (hx x (by simp)) p (hk _ List.mem_cons_self)
    have b := ih (step_good h (hx x (by simp))).1 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
      fun y hy => hk y (List.mem_cons_of_mem _ hy)
    rw [run, repeats_cons]
    dsimp only; omega

theorem allowance : Holds Allowance := by
  intro P _ B s xs h _ hx hk p
  have a := run_debt h hx p hk
  have g := run_good h hx
  have b := Streams.debt_le g.1 p
  have c : s.earned ≤ s.debt p := le_max_left ..
  have d : saved = 2 ^ 22 := rfl
  rw [Streams.earned_eq] at b c
  rw [g.2.2.1, Nat.add_mul] at b
  rw [g.2.2.1, Nat.add_sub_cancel_left]
  omega

end Refine.ChainStreams.Spec

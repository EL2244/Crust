import ExactSeeds.Robust.Proof.SchedGot
/-! The rounds that lie before a commit, and before a reply that refuses an attempt. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Sched
open Classical Finset Function Common Engine Relation Setup
open Shares (Rg Seat Place Product Wire)
open SeedEngine (Meets)
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g g' : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}
  {w : List Reply} {r : Request X.Γ} {l : List (Refusal X.Γ)} {s : Step}

/-- The round `n` of the step at shorter replies lies before the view. -/
theorem step_before (h : X.First u₀) (p : X.After u₀ v) {n : ℕ} (q : w <+: v.view) (lt : w.length < v.view.length)
    (e : stepOn v w = s) (k : skipOf v s = []) (l : n ≤ lastOf v s) :
    ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.step X.t = s ∧ u.sub = n := by
  subst e
  obtain ⟨u, a, b, -, c, d⟩ := reach h p q k l (.inl lt)
  exact ⟨u, a, b, d, c⟩
theorem side_of (P : Part) : ∃ side, OnSide side P := ⟨decide (P ≠ .low), by simp [OnSide]⟩
/-- The number of replies before the round of a place on bits or modulo `p`. -/
def early : (c : Rg) → Place X.Γ.σ c → ℕ
  | .two, .top .. => 0
  | .short, .fetch x _ | .short, .shift x => if x.1 = .low then 1 else 3
  | .two, .mark x => if x.1 = .low then 2 else 4
  | .long, _ => 5
/-- The first replies of a view of a run have the forms that the schedule asks for. -/
def Formed (r : Request X.Γ) (w : List Reply) : Prop :=
  ∃ w1 s φ s', (w.take 4 <+: [.tops w1, .shifts s, .marks φ, .shifts s']) ∧ (3 ≤ w.length → ∃ a < r.attempts.length, φ a = 0)
theorem formed_step (f : Formed r w) {E} (n : ℕ) (l : n ≤ w.length) (m : n < 5) :
    r.step E (w.take n) = [.top, .shift false, .mark false, .shift true, .mark true].getD n .stop := by
  obtain ⟨w1, s, φ, s', p, z⟩ := f
  have : w.take n = [.tops w1, .shifts s, .marks φ, .shifts s'].take n := by
    obtain ⟨t, p⟩ := p
    rw [← p, List.take_append_of_le_length (by simp; omega), List.take_take, min_eq_left (by omega)]
  rw [this]
  interval_cases n
  exacts [rfl, rfl, rfl, step_shift_true.2 ⟨w1, s, φ, rfl, z l⟩, step_mark_true.2 ⟨w1, s, φ, s', rfl, z (by omega)⟩]
/-- A place on bits or modulo `p` of an attempt with no mark stands before each view with more replies. -/
theorem early_before (h : X.First u₀) (p : X.After u₀ v) (q : v.key = .inl r) (f : Formed r v.view) (A : v.Active a) {x} (n : c ≠ .long)
    (l : early c x < v.view.length) : ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.Holds X.t a (.plain c x) := by
  have act {u : X.G.Sight} (b : TransGen X.Follows u v) : u.Active a := active_back b.to_reflTransGen A
  have back {i n s} (l : i < v.view.length) (m : i < 5) (e : [.top, .shift false, .mark false, .shift true, .mark true].getD i .stop = s)
      (k : skipOf v s = []) (j : n ≤ lastOf v s) : ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.step X.t = s ∧ u.sub = n :=
    step_before h p (List.take_prefix i _) (by simp; omega) ((on_run q).trans ((formed_step f i l.le m).trans e)) k j
  have side (P : Part) (i : ℕ) : ∃ b, OnSide b P ∧ (if P = .low then i else i + 2) = if b then i + 2 else i := by
    by_cases o : P = .low
    exacts [⟨false, by simp [OnSide, o]⟩, ⟨true, by simp [OnSide, o]⟩]
  cases c <;> cases x <;> try exact (n rfl).elim
  · obtain ⟨u, a, b, c, -⟩ := back (n := 0) l (by simp [early]) rfl rfl le_rfl
    exact ⟨u, a, b, c, act b⟩
  · rename_i x
    obtain ⟨side, o, j⟩ := side x.1 2
    obtain ⟨u, a, b, c, -⟩ := back (n := 0) (s := .mark side) (j.symm.trans_lt l) (by split <;> omega) (by cases side <;> rfl) rfl le_rfl
    exact ⟨u, a, b, act b, side, c, o⟩
  · rename_i x _
    obtain ⟨side, o, j⟩ := side x.1 1
    obtain ⟨u, a, b, c, d⟩ := back (s := .shift side) (j.symm.trans_lt l) (by split <;> omega) (by cases side <;> rfl) rfl (Nat.zero_le _)
    exact ⟨u, a, b, act b, .inr d, side, c, o⟩
  · rename_i x
    obtain ⟨side, o, j⟩ := side x.1 1
    obtain ⟨u, a, b, c, d⟩ := back (s := .shift side) (j.symm.trans_lt l) (by split <;> omega) (by cases side <;> rfl) rfl le_rfl
    refine ⟨u, a, b, act b, ?_, side, c, o⟩
    rw [← (task_eq (after_task b.to_reflTransGen)).2.2.1, d]
    cases k : v.full <;> simp [lastOf, k]
theorem early_le {x : Place X.Γ.σ c} (n : c ≠ .long) : early c x ≤ 4 := by
  cases c <;> cases x <;> first | exact (n rfl).elim | (simp only [early]; first | omega | split <;> omega)
theorem shape_formed (h : Shape r w a g) : Formed r w :=
  let ⟨w1, s, φ, s', _, _, e, _, l, z, _⟩ := h; ⟨w1, s, φ, s', by simp [e], fun _ => ⟨a, l, z⟩⟩
theorem mark_formed {E side} (h : r.step E w = .mark side) : Formed r w := by
  cases side
  · obtain ⟨w1, s, rfl⟩ := step_mark_false.1 h
    exact ⟨w1, s, 0, 0, by simp, by simp⟩
  · obtain ⟨w1, s, φ, s', rfl, z⟩ := step_mark_true.1 h
    exact ⟨w1, s, φ, s', by simp, fun _ => z⟩
/-- A place on bits or modulo `p` stands before each step on its attempt and a gate. -/
theorem spot_before (h : X.First u₀) (p : X.After u₀ v) (q : v.key = .inl r) (s : spot (v.step X.t) = some (a, g)) {x} (n : c ≠ .long) :
    ∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.Holds X.t a (.plain c x) :=
  have S := spot_shape q s
  early_before h p q (shape_formed S) (shape_active q S) n ((early_le n).trans_lt S.length)
/-- A place of Band that is not in doubt stands in no round. -/
theorem band_out (h : X.First u₀) (p : X.After u₀ v) {i} (m : i ∉ (v.seen a).doubt) (d : X.After u₀ u) (b : X.After u v) :
    ¬ u.Holds X.t a (.plain .long (.band i)) := fun ⟨g, D, c, d'⟩ => m <| by
  rwa [doubt_of (grown_of h p) (after_view b) ((step_on (grown_of h d) b).symm.trans c)]
theorem covered (h : X.Opening u₀) (p : X.After u₀ v) (q : v.check X.t = some (v.test k a)) {x} (o : (v.test k a).covers 0 c x) :
    (∃ u, X.After u₀ u ∧ TransGen X.Follows u v ∧ u.Holds X.t a (.plain c x)) ∨
      ∃ i, (.plain c x : X.G.Spot) = .plain .long (.band i) ∧ i ∉ (v.seen a).doubt ∧
        ∀ u, X.After u₀ u → X.After u v → ¬ u.Holds X.t a (.plain c x) := by
  obtain ⟨r, n, -⟩ := open_run h
  have n := (after_key p).trans n
  have f : X.First u₀ := .inl h
  obtain ⟨k, C, e⟩ := check_at (grown_open h p) n q
  rw [e, test_covers, cov_run n] at o
  replace o := o.2
  by_cases l : c = .long
  swap
  · rcases C with ⟨g, s⟩ | ⟨s, j, j', rfl, rfl⟩
    · exact .inl (spot_before (g := g) f p n (by rw [s]; rfl) l)
    · refine .inl (early_before f p n (mark_formed ((step_run n).symm.trans s)) (mark_active s j') l ?_)
      rw [show v.view.length = 4 from mark_length s]
      cases c <;> cases x <;> first | exact (l rfl).elim | simp only [early]
      · omega
      · rw [if_pos (show _ = Part.low from o)]; omega
      all_goals split <;> omega
  subst l
  cases x with
  | low i =>
    obtain rfl : k = .second := by cases k <;> first | rfl | exact o.elim
    obtain ⟨g, t⟩ := checks_commit C (by simp)
    obtain ⟨w, V, -, e, s, -⟩ := step_commit_second ((step_run n).symm.trans t)
    obtain ⟨u, a, b, c, -⟩ := step_before (w := w) (n := 0) f p (by simp [e]) (by simp [e]) ((on_run n).trans s) rfl le_rfl
    exact .inl ⟨u, a, b, g, c⟩
  | band i =>
    obtain rfl : k = .third := by cases k <;> first | rfl | exact o.elim
    by_cases m : i ∈ (v.seen a).doubt
    · obtain ⟨g, t⟩ := checks_commit C (by simp)
      obtain ⟨w, D, x, e, s⟩ := third_back t
      obtain ⟨u, a, b, c, -⟩ := step_before (w := w) (n := 0) f p (by simp [e]) (by simp [e]) s rfl le_rfl
      exact .inl ⟨u, a, b, g, _, c, doubt_of (grown_of f p) (by simp [e]) s ▸ m⟩
    · exact .inr ⟨i, rfl, m, fun u => band_out f p m⟩
  | release i => cases k <;> exact o.elim
theorem covered_left (h : X.Opening u₀) (p : X.After u₀ u) (t : X.Takes u e y) {s : X.Shut} (q : X.Shuts u e y s) {x} (o : s.1.Left c x) :
    (∃ u', X.After u₀ u' ∧ X.After u' u ∧ u'.Holds X.t s.1.a (.plain c x)) ∨
      ∃ i, (.plain c x : X.G.Spot) = .plain .long (.band i) ∧ i ∉ s.2.2.doubt ∧
        ∀ u', X.After u₀ u' → X.After u' u → ¬ u'.Holds X.t s.1.a (.plain c x) := by
  obtain ⟨r, a, n, l, -, R, rfl⟩ := q
  have f : X.First u₀ := .inl h
  have F : X.Follows u (X.next u e y) := ⟨e, y, t, rfl⟩
  have so := (step_on (grown_open h p) (.single F)).trans (on_run (next_key.trans n))
  have up {x : Place X.Γ.σ c} (b : ∃ u', X.After u₀ u' ∧ TransGen X.Follows u' u ∧ u'.Holds X.t a (.plain c x)) :
      ∃ u', X.After u₀ u' ∧ X.After u' u ∧ u'.Holds X.t a (.plain c x) := let ⟨u', i, j, k⟩ := b; ⟨u', i, j.to_reflTransGen, k⟩
  simp only [Refusal.Left, List.getLast?_concat, List.length_append, List.length_singleton] at o
  obtain ⟨side, φ, s, j⟩ | ⟨g, V, s, j⟩ | ⟨g, D, m, s, j⟩ := refuses_step R <;> rw [j] at o R <;> have s' := so.trans s
  · have A : u.Active a := (active_iff n).2 ⟨l, ((refuses_mark s).1 R).2⟩
    have L : u.view.length = _ := mark_length s'
    have lo : c ≠ .long ∧ early c x ≤ u.view.length := by
      cases side <;> simp only [L, if_true, Bool.false_eq_true, if_false, Nat.reduceAdd, Nat.reduceEqDiff] at o ⊢
      · cases c <;> cases x <;> first | exact o.elim | simp [early, show _ = Part.low from o] | simp [early]
      · have : c ≠ .long := by rintro rfl; cases x <;> exact o.elim
        exact ⟨this, early_le this⟩
    rcases lo.2.lt_or_eq with j | j
    · exact .inl (up (early_before f p n (mark_formed s) A lo.1 j))
    · refine .inl ⟨u, p, .refl, ?_⟩
      rw [L] at j
      cases c <;> cases x <;> first | exact (lo.1 rfl).elim | simp only [early] at j
      · split at j <;> omega
      · refine ⟨A, side, s', ?_⟩
        clear * - j
        cases side <;> split at j <;> simp_all [OnSide]
      all_goals split at j <;> split at j <;> omega
  · by_cases l : c = .long
    · subst l
      cases x <;> first | exact .inl ⟨u, p, .refl, g, s'⟩ | exact o.elim
    · exact .inl (up (spot_before (g := g) f p n (by rw [s']; rfl) l))
  · obtain ⟨i, rfl, rfl⟩ : ∃ i, (⟨c, x⟩ : (c : Rg) × Place X.Γ.σ c) = ⟨.long, .band i⟩ := by
      cases c <;> cases x <;> first | exact ⟨_, rfl⟩ | exact o.elim
    by_cases m : i ∈ D
    · exact .inl ⟨u, p, .refl, g, D, s', m⟩
    · have d := doubt_of (grown_open h (p.tail F)) (after_view (.single F)) ((on_run (next_key.trans n)).trans s)
      exact .inr ⟨i, rfl, d ▸ m, fun u' j j' => band_out f (p.tail F) (d ▸ m) j (j'.tail F)⟩
end ExactSeeds.Robust.Proof.Sched

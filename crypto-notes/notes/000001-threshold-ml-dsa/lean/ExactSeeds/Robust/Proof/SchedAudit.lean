import ExactSeeds.Robust.Proof.SchedOnce
/-! The attempts of a view, the first view of an audit, and the rounds that hold the commit of a check. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Sched
open Classical Finset Function Common Engine Relation Setup
open Shares (Rg Seat Place Product Wire)
open SeedEngine (Meets)
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g g' : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}
  {w : List Reply} {r : Request X.Γ} {l : List (Refusal X.Γ)} {s : Step}

/-! ## The attempts of a run -/

theorem grown_first (h : X.Grown u) (q : u.key = .inl r) :
    ∃ (m : X.Mem) (l : _) (g : _), r.attempts.length ≤ X.G.most ∧ r.attempts.Nodup ∧ X.After (m.first r l g) u := by
  obtain ⟨u₀, f, p⟩ := h
  have q₀ := (after_key p).symm.trans q
  obtain ⟨m, r', l, a, b, e⟩ := first_run f (run_au q₀)
  obtain rfl : r' = r := by rw [e] at q₀; exact Sum.inl.inj q₀
  exact ⟨m, l, _, a, b, e ▸ p⟩
theorem name_run (h : X.Grown u) (q : u.key = .inl r) (n : a < r.attempts.length) : r.attempts[a]? = some (u.seen a).name := by
  obtain ⟨m, l, g, -, -, p⟩ := grown_first h q
  rw [(after_names p a).1]
  simp [Mem.first, n]
theorem slot_run (h : X.Grown u) (q : u.key = .inl r) (a : ℕ) : (u.seen a).slot = r.slot a :=
  let ⟨_, _, _, _, _, p⟩ := grown_first h q; (after_names p a).2.2.2.2.2

/-! ## The first view of an audit -/

/-- A path from a first view of a run leaves the entry. -/
def Entry (w : X.Shut) : Prop := ∃ u₀ u' e y, X.Opening u₀ ∧ X.After u₀ u' ∧ X.Takes u' e y ∧ X.Shuts u' e y w
theorem entry_name {w : X.Shut} (h : Entry w) : w.2.2.name = w.1.name := by
  obtain ⟨u₀, u, e, y, o, p, t, r, a, q, n, -, -, rfl⟩ := h
  have := name_run (grown_next (grown_open o p) t) q n
  simp [Refusal.name, Request.name, this]
theorem entry_most {w : X.Shut} (h : Entry w) : 0 < X.G.most := by
  obtain ⟨u₀, u, e, y, o, p, t, r, a, q, n, -⟩ := h
  obtain ⟨_, _, _, m, -⟩ := grown_first (grown_open o p) q
  omega
theorem entry_got {w : X.Shut} (h : Entry w) (n : ∀ u : X.G.Sight, u.au = false → ∀ a, ¬ u.Holds X.t a z) : w.2.2.got z = 0 := by
  obtain ⟨u₀, u, e, y, o, p, t, r, a, q, -, -, -, rfl⟩ := h
  refine (got_stays (p.tail ⟨e, y, t, rfl⟩) fun w _ b => n w ?_ a).trans (by rw [open_got o]; rfl)
  exact (after_au b.to_reflTransGen).symm.trans (run_au q)
theorem first_audit (h : X.First u) (q : u.key = .inr l) : ∃ z zs g, u = auditing X.t z zs g ∧ l = (z :: zs).map (·.1) ∧
    X.Listed (z :: zs) ∧ ∀ w ∈ z :: zs, Entry w := by
  rcases h with h | ⟨z, zs, g, rfl, a, b⟩
  · obtain ⟨r, k, -⟩ := open_run h
    cases q.symm.trans k
  · exact ⟨z, zs, g, rfl, (Sum.inr.inj q).symm, a, b⟩
theorem getD_mem {α : Type} (z : α) (zs : List α) (a : ℕ) : (z :: zs).getD a z ∈ z :: zs := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : (z :: zs)[a]? with _ | w
  exacts [List.mem_cons_self, List.mem_of_getElem? h]
theorem first_got (h : X.First u) (q : u.au = true) (a : ℕ) : (∀ c n m, (u.seen a).got (.level true c n m) = 0) ∧
    ∀ c s, (u.seen a).got (.opened true c s) = 0 := by
  obtain ⟨l, q⟩ := au_iff.1 q
  obtain ⟨z, zs, g, rfl, -, -, E⟩ := first_audit h q
  exact ⟨fun c n m => entry_got (E _ (getD_mem z zs a)) fun u f a p => by simpa [f] using p.1,
    fun c s => entry_got (E _ (getD_mem z zs a)) fun u f a p => by simpa [f] using p.1⟩
theorem listed (h : X.Grown u) (q : u.key = .inr l) {w} (p : l[a]? = some w) : (u.seen a).name = w.name := by
  obtain ⟨u₀, f, b⟩ := h
  obtain ⟨z, zs, g, rfl, rfl, -, E⟩ := first_audit f ((after_key b).symm.trans q)
  rw [List.getElem?_map, Option.map_eq_some_iff] at p
  obtain ⟨w, p, rfl⟩ := p
  rw [(after_names b a).1, ← entry_name (E w (List.mem_of_getElem? p))]
  change ((z :: zs).getD a z).2.2.name = _
  rw [List.getD_eq_getElem?_getD, p]; rfl
theorem grown_audit (h : X.Grown u) (q : u.key = .inr l) : 0 < l.length ∧ 0 < X.G.most ∧ (l.map (·.name)).Nodup := by
  obtain ⟨u₀, f, b⟩ := h
  obtain ⟨z, zs, g, rfl, rfl, L, E⟩ := first_audit f ((after_key b).symm.trans q)
  exact ⟨by simp, entry_most (E z List.mem_cons_self), by rw [List.map_map]; exact L.2.1⟩
theorem name_inj (h : X.Grown u) (n : a < u.count) (n' : a' < u.count) (e : (u.seen a).name = (u.seen a').name) : a = a' := by
  rcases q : u.key with r | l
  · rw [run_count q] at n n'
    obtain ⟨_, _, _, -, d, -⟩ := grown_first h q
    exact (List.getElem?_inj n d).1 (by rw [name_run h q n, name_run h q n', e])
  · rw [audit_count q] at n n'
    refine (List.getElem?_inj (by simpa using n) (grown_audit h q).2.2).1 ?_
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem n, List.getElem?_eq_getElem n', Option.map_some, Option.map_some,
      ← listed h q (List.getElem?_eq_getElem n), ← listed h q (List.getElem?_eq_getElem n'), e]
theorem active_lt (p : u.Active a) : a < u.count := let ⟨_, q⟩ := active_run p; run_count q ▸ ((active_iff q).1 p).1
theorem holds_lt (h : X.Grown u) (p : u.Holds X.t a z) : a < u.count ∧ a < X.G.most ∧ (u.au = false → u.Active a) ∧
    (u.au = true → a = 0 ∧ X.Masked z ∧ ∀ c x, z ≠ .plain c x) := by
  rcases q : u.key with r | l
  · have A := holds_active q p
    obtain ⟨_, _, _, m, -⟩ := grown_first h q
    exact ⟨active_lt A, ((active_iff q).1 A).1.trans_le m, fun _ => A, by simp [run_au q]⟩
  · have A := holds_audit q p
    have B := grown_audit h q
    exact ⟨by rw [audit_count q, A.1]; exact B.1, A.1 ▸ B.2.1, by simp [audit_au q], fun _ => A⟩
theorem first_not_reveals (h : X.First u) : ¬ u.Reveals X.t := by
  rintro ⟨k, a, g, s⟩
  rcases q : u.key with r | l
  · rw [step_nil q (open_view (first_run h (run_au q)))] at s
    cases s
  · have := (audit_reveal.1 ((step_audit q).symm.trans s)).1
    rw [first_view h] at this
    rcases skip_cases (u := u) (stepOn u []) with j | ⟨-, j, -⟩ <;> simp [j] at this

/-! ## Commits -/

/-- The round holds the commit of the check `k` on the attempt at position `a`. -/
def Checks (u : X.G.Sight) (k : Check) (a : ℕ) : Prop :=
  (∃ g, u.step X.t = .commit k a g) ∨ (u.step X.t = .mark true ∧ u.full = true ∧ u.mode = .one ∧ k = .early ∧ a = 0)
theorem checks_iff {x} : u.check X.t = some x ↔ ∃ k a, Checks u k a ∧ x = u.test k a := by
  rw [check_iff]
  constructor
  · rintro (⟨k, a, g, s, e⟩ | ⟨s, f, o, e⟩)
    exacts [⟨k, a, .inl ⟨g, s⟩, e⟩, ⟨_, _, .inr ⟨s, f, o, rfl, rfl⟩, e⟩]
  · rintro ⟨k, a, ⟨g, s⟩ | ⟨s, f, o, rfl, rfl⟩, e⟩
    exacts [.inl ⟨k, a, g, s, e⟩, .inr ⟨s, f, o, e⟩]
theorem checks_active (q : u.key = .inl r) (p : Checks u k a) : u.Active a := by
  rcases p with ⟨g, s⟩ | ⟨s, -, o, -, rfl⟩
  exacts [spot_active (g := g) q (by rw [s]; rfl), mark_active s o]
theorem checks_audit (q : u.key = .inr l) (p : Checks u k a) : u.view.length = 1 ∧ k = .first ∧ a = 0 := by
  rcases p with ⟨g, s⟩ | ⟨s, -⟩
  · have := audit_commit.1 ((step_audit q).symm.trans s)
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  · obtain ⟨r, k, -⟩ := step_own s trivial
    cases q.symm.trans k
theorem checks_commit (p : Checks u k a) (n : k ≠ .early) : ∃ g, u.step X.t = .commit k a g := p.resolve_right fun q => n q.2.2.2.1
theorem not_early : u.step X.t ≠ .commit .early a g := fun s => let ⟨_, _, s⟩ := step_own s trivial; step_commit_early s
/-- A view of a run with a commit holds the replies up to Shift on the nonce. -/
theorem checks_four (q : v.key = .inl r) (p : Checks v k a) :
    ∃ w s φ s' rest, v.view = .tops w :: .shifts s :: .marks φ :: .shifts s' :: rest ∧ ∃ a < r.attempts.length, φ a = 0 := by
  rcases p with ⟨g, p⟩ | ⟨p, -⟩
  · obtain ⟨w, s, φ, s', φ', rest, e, -, l, z, -⟩ := spot_shape (a := a) (g := g) q (by rw [p]; rfl)
    exact ⟨w, s, φ, s', _, e, a, l, z⟩
  · obtain ⟨w, s, φ, s', e, z⟩ := step_mark_true.1 ((step_run q).symm.trans p)
    exact ⟨w, s, φ, s', _, e, z⟩
/-- In a run, the test of a commit names the position of its attempt. -/
theorem check_at (h : X.Grown v) (q : v.key = .inl r) (p : v.check X.t = some (v.test k a)) :
    ∃ k', Checks v k' a ∧ v.test k a = v.test k' a := by
  obtain ⟨k', a', p, e⟩ := checks_iff.1 p
  have s : v.seen a = v.seen a' := by rw [← seen_run (k := k) q 0, e, seen_run q]
  have n' := active_lt (checks_active q p)
  by_cases n : a < v.count
  · obtain rfl := name_inj h n n' (by rw [s])
    exact ⟨k', p, e⟩
  obtain ⟨w, _, _, _, _, f, -⟩ := checks_four q p
  have := (chal h q a).symm.trans (s ▸ chal h q a')
  rw [run_count q] at n n'
  simp only [f, List.head?_cons, chalOf, if_neg n, if_pos n', Prod.mk.injEq] at this
  have := congrArg List.length this.1
  simp only [take, List.length_take, List.length_ofFn, List.length_nil] at this
  omega
theorem left_some (y : Refusal X.Γ) : ∃ c x, y.Left c x := by
  unfold Refusal.Left
  rcases y.view.getLast? with _ | _ | _ | _ | _ | _ | _ | _ <;> dsimp only <;>
    first | exact ⟨.long, .low 0, trivial⟩ | exact ⟨.long, .band 0, trivial⟩ | split <;> exact ⟨.two, .top 0 0, trivial⟩
theorem check_lt {x} (h : X.Grown u) (p : u.check X.t = some x) : (∃ c, x.Uses c) ∧ ∃ k a, a < u.count ∧ x = u.test k a ∧
    (u.au = true → a = 0 ∧ k = .first) ∧ (u.au = false → u.Active a) := by
  rw [checks_iff] at p
  obtain ⟨k, a, p, rfl⟩ := p
  simp only [Test.Uses, test_covers]
  rcases q : u.key with r | l
  · have A := checks_active q p
    refine ⟨?_, k, a, active_lt A, rfl, by simp [run_au q], fun _ => A⟩
    simp only [cov_run q]
    cases k
    exacts [⟨.two, _, .top 0 0, rfl, trivial⟩, ⟨.two, _, .top 0 0, rfl, trivial⟩, ⟨.long, _, .low 0, rfl, trivial⟩,
      ⟨.long, _, .band 0, rfl, trivial⟩]
  · obtain ⟨-, rfl, rfl⟩ := checks_audit q p
    have n := (grown_audit h q).1
    obtain ⟨c, x, o⟩ := left_some l[0]
    exact ⟨⟨c, 0, x, (cov_audit q).2 ⟨_, List.getElem?_eq_getElem n, o⟩⟩, _, _, audit_count q ▸ n, rfl, fun _ => ⟨rfl, rfl⟩,
      by simp [audit_au q]⟩
theorem test_seen (n : a < u.count) {i x} (p : (u.test k a).covers i c x) :
    ∃ b < u.count, (u.test k a).seen i = u.seen b ∧ (u.au = false → b = a ∧ i = 0) ∧ (u.au = true → b = i.val) := by
  rw [test_covers] at p
  rcases q : u.key with r | l
  · exact ⟨a, n, seen_run q i, fun _ => ⟨rfl, ((cov_run q).1 p).1⟩, by simp [run_au q]⟩
  · obtain ⟨y, m, -⟩ := (cov_audit q).1 p
    exact ⟨i, audit_count q ▸ (List.getElem?_eq_some_iff.1 m).1, seen_audit q i, by simp [audit_au q], fun _ => rfl⟩
theorem use_three {x} (p : u.check X.t = some x) : x.use = 3 ↔ u.au = true := by
  obtain ⟨k, a, -, rfl⟩ := checks_iff.1 p
  rcases q : u.key with r | l
  · rw [use_run q, run_au q]
    cases k <;> decide
  · simp [use_audit q, audit_au q]
theorem checks_sub (h : X.Grown u) (p : Checks u k a) : u.sub = 0 := by
  rcases p with ⟨g, s⟩ | ⟨s, -⟩ <;> exact sub_zero h s rfl
theorem check_once {x x'} (h : X.Grown u) (p : X.After u v) (q : u.check X.t = some x) (q' : v.check X.t = some x')
    (e : (x.seen 0).name = (x'.seen 0).name ∧ x.use = x'.use) : u = v := by
  have G := grown_after h p
  rw [checks_iff] at q q'
  obtain ⟨k, a, q, rfl⟩ := q
  obtain ⟨k', a', q', rfl⟩ := q'
  refine same p ?_ (by rw [checks_sub G q']; exact Nat.zero_le _)
  rcases n : u.key with r | l <;> have n' := (after_key p).trans n
  swap
  · rw [(checks_audit n q).1, (checks_audit n' q').1]
  rw [seen_run n, seen_run n', use_run n, use_run n', ← (after_names p a).1] at e
  obtain rfl := name_inj G ((task_eq (after_task p)).2.2.2.2.2.1 ▸ active_lt (checks_active n q)) (active_lt (checks_active n' q')) e.1
  rcases q with ⟨g, s⟩ | ⟨s, f, o, rfl, rfl⟩ <;> rcases q' with ⟨g', s'⟩ | ⟨s', -⟩
  · obtain rfl : k = k' := by
      cases k <;> cases k' <;> first | rfl | exact absurd s not_early | exact absurd s' not_early | exact absurd e.2 (by decide)
    rw [on_commit_unique ((step_on h p).symm.trans s) s' (after_view p) List.prefix_rfl]
  · exact (spot_not_mark (a := a) (g := g) p (by rw [s]; rfl) s').elim
  · cases k' <;> first | exact absurd s' not_early | exact absurd e.2 (by decide) | skip
    have := (step_commit_first ((step_run n').symm.trans s')).1
    rw [(run_short n).2 ⟨f, o⟩] at this
    cases this
  · rw [mark_length s', mark_length s]
/-- No round at or after a commit has a clock on the attempt in a ring that folds. -/
theorem clock_end (h : X.Grown u) (p : X.After u v) (q : u.check X.t = some (u.test k a)) (f : Fold v c) (i) :
    v.clock X.t ≠ some (a, i) := fun t => by
  rcases n : u.key with r | l <;> have n' := (after_key p).trans n
  · obtain ⟨k', ⟨g, s⟩ | ⟨-, b, -⟩, -⟩ := check_at h n q
    · rcases clock_iff.1 t with ⟨s', -⟩ | ⟨g', s', -⟩
      · exact spot_not_mark (a := a) (g := g) p (by rw [s]; rfl) s'
      · have sp : stepOn v u.view = .commit k' a g := (step_on h p).symm.trans s
        have l := levels_first s' (by rw [sp]; rfl) List.prefix_rfl (after_view p)
        rw [← l.eq_of_length_le (after_view p).length_le, stepOn_self, s'] at sp
        cases sp
    · rw [← (task_eq (after_task p)).2.2.1, f.1] at b
      cases b
  · obtain ⟨k', a', q, -⟩ := checks_iff.1 q
    have := (after_view p).length_le
    rw [(checks_audit n q).1, (clock_audit n' t).2] at this
    simp at this
theorem fold_end (h : X.Grown u) (p : X.After u v) (q : u.check X.t = some (u.test k a)) (n : ∀ c x, z ≠ .plain c x) :
    ¬ v.Holds X.t a z := fun q' => let ⟨⟨i, t⟩, _, f⟩ := holds_clock q' n; clock_end h p q f i t
end ExactSeeds.Robust.Proof.Sched

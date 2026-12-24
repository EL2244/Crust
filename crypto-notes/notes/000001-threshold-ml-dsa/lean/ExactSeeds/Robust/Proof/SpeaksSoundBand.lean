import ExactSeeds.Robust.Proof.SpeaksPath
/-! A place of Band that has completed lies on the path before a check or a refusal on its attempt. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st : X.St} {y : X.Party} {L : X.BoxLog} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {z : X.G.Spot} {k : Check} {c : Rg} {q : X.G.Test} {r : Request X.Γ}
  {tr : X.G.H → List X.G.Said} {s : X.G.tallies.State} {τ : X.G.Msg} {d : X.G.Packet}

theorem act_opening (h : X.First u) (e : u.au = false) : X.Opening u := by
  rcases h with h | ⟨w, ws, g, rfl, -⟩
  · exact h
  · simp [auditing, Sight.arm, Sight.au, Sight.mode] at e
theorem act_round_zero (h : X.Opening u) : u.round = 0 := by
  obtain ⟨m, r, l, -, -, e⟩ := h
  rw [e]; rfl
theorem act_grown (h : X.Grown u) (t : X.After u v) : X.Grown v := let ⟨w, f, q⟩ := h; ⟨w, f, q.trans t⟩
theorem act_hints (h : X.Grown u) (e : u.key = .inl r) : u.hints X.t = hintOf X.H X.pk r u.view.head? := by
  funext b
  rw [Sight.hints, hintOf, ← h.chal e b]
theorem act_head {α : Type} {l l' : List α} (h : l <+: l') (n : l ≠ []) : l'.head? = l.head? := by
  obtain ⟨w, rfl⟩ := h
  cases l
  exacts [(n rfl).elim, rfl]
/-- The step of a commit. -/
theorem act_third (g : X.Grown v) (h : v.check X.t = some (v.test k a)) (l : a < v.count) (e : v.key = .inl r) {b}
    (o : (v.test k a).covers 0 .long (.band b)) : ∃ g, v.step X.t = .commit .third a g := by
  have cov (k' a') : (v.test k' a').covers 0 .long (.band b) → k' = .third := by
    unfold Sight.test
    unfold Sight.key at e
    cases t : v.task with
    | audit => simp [t] at e
    | run r' l' => cases k' <;> simp [Covers]
  unfold Sight.check at h
  split at h
  · rename_i k' a' g' s
    have eq := Option.some.inj h
    obtain rfl := cov k' a' (eq ▸ o)
    have sh := step_tail (a := a') (g := g') (congrArg spot ((g.step e).symm.trans s))
    have l' : a' < v.count := by
      obtain ⟨_, _, _, _, _, _, -, -, l', -⟩ := sh
      simpa [Sight.count, e] using l'
    have sn : (v.test .third a').seen 0 = (v.test k a).seen 0 := by rw [eq]
    obtain rfl : a' = a := by
      refine g.name_inj l' l (congrArg Seen.name ?_)
      unfold Sight.test at sn
      unfold Sight.key at e
      cases t : v.task with
      | audit => simp [t] at e
      | run r' l' => simpa [t] using sn
    exact ⟨g', s⟩
  · split_ifs at h
    cases cov .early 0 (Option.some.inj h ▸ o)
  · cases h
/-- Band comes once for an attempt on a path. -/
theorem act_band_far (h : X.Grown u) (e : u.key = .inl r) {g g' D D'} (s : u.step X.t = .band a g D) {w : List Reply} (t : w <+: u.view)
    (l : w.length < u.view.length) (s' : r.step (hintOf X.H X.pk r u.view.head?) w = .band a g' D') : False := by
  have := (band_unique s' ((h.step e).symm.trans s) t List.prefix_rfl (.inl rfl)).1
  rw [this] at l
  exact lt_irrefl _ l
/-- A refusal that leaves a row of Band to its audit came at Band. -/
theorem act_shut_band (h : X.Grown u) {e y} (t : X.Takes u e y) {w : X.Shut} (q : X.Shuts u e y w) {b} (o : w.1.Left .long (.band b)) :
    ∃ g D, u.step X.t = .band w.1.a g D := by
  obtain ⟨r, a, key, -, -, rf, rfl⟩ := q
  have af : X.After u (X.next u e y) := .single ⟨e, y, t, rfl⟩
  rcases refuses_step rf with ⟨side, φ, -, k⟩ | ⟨g, V, -, k⟩ | ⟨g, D, m, s, -⟩
  · simp only [Refusal.Left, k, List.getLast?_concat] at o
    split_ifs at o <;> exact o.elim
  · simp only [Refusal.Left, k, List.getLast?_concat] at o
    exact o.elim
  · have ne : u.view ≠ [] := fun k => by rw [k] at s; cases s
    rw [act_hints (act_grown h af) ((after_key af).1.trans key), act_head (after_view af) ne] at s
    exact ⟨g, D, (h.step key).trans s⟩
/-- A place of Band that completed on an attempt lies on one path with each view of a run on this attempt on which all have sent. -/
theorem act_band_path (o : Order p pend) (w : p.Whole v) (e : v.au = false) (nr : ¬ v.Reveals X.t) (l : a < v.count) {b}
    (d : p.Done u a' (.plain .long (.band b))) (nm : (u.seen a').name = (v.seen a).name) :
    a' = a ∧ (ReflTransGen (X.Steps p.T) u v ∨ TransGen (X.Steps p.T) v u) := by
  obtain ⟨j, sj⟩ := d.2.2.1
  obtain ⟨-, -, -, ns, came⟩ := o.of_said d.1 sj
  have gu := Leads.grown d.1
  obtain ⟨lt, -, -, au⟩ := gu.holds_lt d.2.1
  have ru : u.au = false := Bool.eq_false_iff.2 fun k => (au k).2.2 _ _ rfl
  obtain ⟨g, D, su, -⟩ := d.2.1
  rcases Leads.back d.1 with z | ⟨z, lz, sz⟩
  · have := (act_opening (gu.first z) ru).step.2
    rw [su] at this; cases this
  have fz := act_follows sz
  have rv := after_check (Leads.grown lz) fz (.inr (.inl ⟨_, _, _, su⟩))
  have wz := ((came z lz (.inl sz)).2 rv).1
  have ky := after_key (.single fz)
  obtain ⟨rfl, t | t⟩ := o.onePath wz w ((ky.2.2.2.2.1.symm.trans ru).trans e.symm) (ky.2.2.2.2.2 ▸ lt) l
    ((after_names (.single fz) a').1.symm.trans nm)
  · refine ⟨rfl, .inl ?_⟩
    rcases t.cases_head with rfl | ⟨z', s', t⟩
    · exact (nr rv).elim
    have n : z'.step X.t ≠ .stop := by
      rcases t.cases_head with rfl | ⟨_, ⟨_, _, s'', -⟩, -⟩
      · obtain ⟨j, hj⟩ := honest w.2.1
        exact (o.of_said w.1 (w.2.2 j hj)).2.2.2.1
      · exact s''.1.1
    obtain rfl := Steps.forced (Leads.grown lz) (.inr rv) s' sz n ns
    exact t
  · exact ⟨rfl, .inr (TransGen.tail' t sz)⟩
/-- Two views of the table before one view, of which the first opens a run, lie on one path. -/
theorem act_from (o : Order p pend) (f : X.Opening u₀) (l₀ : p.Leads u₀) (l : p.Leads u) (s₀ : ReflTransGen (X.Steps p.T) u₀ v)
    (s : ReflTransGen (X.Steps p.T) u v) : X.After u₀ u := by
  rcases Leads.line o.tidy l₀ l s₀ s with t | t
  · exact path_after t
  · rcases reflTransGen_iff_eq_or_transGen.1 t with rfl | t
    · exact .refl
    · have := act_round (act_trans t)
      rw [act_round_zero f] at this
      omega
end ExactSeeds.Robust.Proof.Setup

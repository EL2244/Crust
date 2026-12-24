import ExactSeeds.Robust.Proof.ProgressLogic
import ExactSeeds.Robust.Proof.ProgressCourseSteps
/-! Progress: paths of views on the course of one message, and what the coordinator notes. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
variable {Y : Scene} {J : Turn Y} {m m' : Y.X.Mem} {w w' : Desk Y} {u u' v : Y.G.Sight} {e : Y.G.Msg} {y : Y.G.Dg × Y.G.Coins}
  {o o' : Y.G.H → Y.G.Answer Y.ρ} {h h' : Pledge Y} {x : Y.G.Test} {j : Y.G.H}
theorem Base.tidy (b : Base m w) : Y.X.Tidy m Y.T := by
  have dg (z : Y.G.Hash) (y : z.Ans) (d) (e : gives (X := Y.X) z y = some d) : digestOf (X := Y.X) z y = d := by
    cases z <;> first | exact Option.some.inj e | cases e
  exact ⟨fun z z' y y' d e e' g g' => Y.calm.apart z z' y y' e e' ((dg _ _ _ g).trans (dg _ _ _ g').symm), b.single,
    fun _ g _ _ e => by rw [b.offers g] at e; cases e⟩
theorem Turn.Gives.steps (g : J.Gives m u e y) : Y.X.Steps Y.T u (Y.X.next u e y) := ⟨e, y, g.1, g.2.1, rfl⟩
theorem lift_path {α : Type} {r r' : α → α → Prop} (k : ∀ a b, r a b → r' a b) {a b} (p : ReflTransGen r a b) : ReflTransGen r' a b := by
  induction p with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (k _ _ s)
theorem Turn.Hop.steps (g : J.Hop m u v) : Y.X.Steps Y.T u v := let ⟨_, _, g, e⟩ := g; e ▸ g.steps
theorem Turn.Hop.follows (g : J.Hop m u v) : Y.X.Follows u v := let ⟨e, y, g, k⟩ := g; ⟨e, y, g.1, k⟩
theorem hops_after (p : ReflTransGen (J.Hop m) u v) : Y.X.After u v := lift_path (fun _ _ => Turn.Hop.follows) p
theorem Turn.Ran.inRun (c : J.Ran m u) (n : Y.X.Named m J.r) : Y.X.InRun m Y.T u :=
  let ⟨g, e, p⟩ := c; ⟨_, _, g, n, e, lift_path (fun _ _ => Turn.Hop.steps) p⟩
theorem Turn.Ran.facts (c : J.Ran m u) : u.task = .run J.r [J.lay] ∧ (u.seen 0).name = (J.b, 0) ∧ (u.seen 0).tag = m.tag (J.b, 0) := by
  obtain ⟨g, -, p⟩ := c
  have p := hops_after p
  refine ⟨after_task p, (after_names p 0).1.trans ?_, (after_names p 0).2.2.2.1.trans ?_⟩ <;> simp [Mem.first, J.attempts]
theorem Turn.Ran.key (c : J.Ran m u) : u.key = .inl J.r := Sched.key_inl.2 ⟨_, c.facts.1⟩
/-- The entry that a round of the run leaves is on its one attempt. -/
theorem Turn.Ran.shut (c : J.Ran m u) {s} (k : Y.X.Shuts u e y s) :
    s = (⟨J.r, u.view ++ [u.said Y.X.t e], 0⟩, y.1, (Y.X.next u e y).seen 0) := by
  obtain ⟨r, a, q, lt, -, -, rfl⟩ := k
  cases c.key.symm.trans q
  rw [J.attempts] at lt
  obtain rfl : a = 0 := by simpa using lt
  rfl
theorem Turn.Course.leads (c : J.Course m u) (n : Y.X.Named m J.r) : Y.X.Leads m Y.T u := by
  obtain c | ⟨u₁, e, y, s, g, c, gv, sh, t, p⟩ := c
  · exact .inl (c.inRun n)
  · refine .inr ⟨s, [], g, ⟨⟨by simp, by simp, by simp⟩, ?_⟩, t, lift_path (fun _ _ => Turn.Hop.steps) p⟩
    simpa using ⟨u₁, c.inRun n, e, y, gv.1, gv.2.1, sh⟩
theorem Turn.Course.facts (c : J.Course m u) (n : Y.X.Named m J.r) : u.O = J.r.O ∧ Fit u ∧ u.count = 1 ∧ (u.seen 0).name = (J.b, 0) ∧
    (u.seen 0).tag = m.tag (J.b, 0) ∧ u.mode = (if u.au then .audit else .one) ∧
    (u.au = false → u.task = .run J.r [J.lay] ∧ u.key = .inl J.r ∧ J.Ran m u) ∧
    (u.au = true → ∃ s : Refusal Y.Γ, u.task = .audit [s] ∧ u.key = .inr [s] ∧ s.name = (J.b, 0)) := by
  obtain c | ⟨u₁, e, y, s, g, c, gv, sh, t, p⟩ := c
  · have q := c.key
    have o := Sched.run_O q
    have au := Sched.run_au q
    refine ⟨o, show _ ≤ _ from o ▸ J.large, by rw [Sched.run_count q, J.attempts]; rfl, c.facts.2.1, c.facts.2.2, ?_,
      fun _ => ⟨c.facts.1, q, c⟩, fun k => by rw [au] at k; cases k⟩
    rw [au]
    exact (Sched.run_one q).2 (by rw [J.attempts]; rfl)
  · obtain rfl := c.shut sh
    have p := hops_after p
    have tk := after_task p
    have q := Sched.key_inr.2 tk
    have o : u.O = J.r.O := (after_key p).2.1
    have au := Sched.audit_au q
    refine ⟨o, show _ ≤ _ from o ▸ J.large, Sched.audit_count q, (after_names p 0).1.trans c.facts.2.1,
      (after_names p 0).2.2.2.1.trans c.facts.2.2, ?_, fun k => absurd (au.symm.trans k) nofun, fun _ => ⟨_, tk, q, ?_⟩⟩
    · rw [au]; exact Sched.audit_mode q
    · simp [Refusal.name, Request.name, J.attempts]
theorem Turn.Course.keyed (c : J.Course m u) : J.Keyed u := by
  have ran {u} (c : J.Ran m u) : u.key = .inl J.r := by
    obtain ⟨g, -, p⟩ := c
    induction p with
    | refl => rfl
    | tail _ s ih => obtain ⟨e, y, g, rfl⟩ := s; exact (after_key (.single ⟨e, y, g.1, rfl⟩)).1.trans ih
  rcases c with c | ⟨u₁, e, y, s, g, c, -, ⟨r, a, k, -, -, -, es⟩, -, p⟩
  · exact .inl (ran c)
  refine .inr ⟨s.1, ?_, by rw [es]; exact Sum.inl.inj (k.symm.trans (ran c))⟩
  induction p with
  | refl => rfl
  | tail _ s ih => obtain ⟨e, y, g, rfl⟩ := s; exact (after_key (.single ⟨e, y, g.1, rfl⟩)).1.trans ih
theorem Turn.Course.next (c : J.Course m u) (g : J.Gives m u e y) : J.Course m (Y.X.next u e y) := by
  obtain ⟨d, t, p⟩ | ⟨u₁, e₁, y₁, s, d, c, gv, sh, t, p⟩ := c
  exacts [.inl ⟨d, t, p.tail ⟨e, y, g, rfl⟩⟩, .inr ⟨u₁, e₁, y₁, s, d, c, gv, sh, t, p.tail ⟨e, y, g, rfl⟩⟩]
/-- The coordinator's memory keeps batches and noted messages. -/
def Keeps (m m' : Y.X.Mem) : Prop := m'.reqs = m.reqs ∧ m'.digest = m.digest ∧ m'.offers = m.offers ∧
  ∀ j, ∀ z ∈ m.trail j, ∃ z' ∈ m'.trail j, z'.u = z.u ∧ z'.msg = z.msg
/-- The mark of a revealed entry on the round of its commit. -/
def marked (n : ℕ) (u : Y.G.Sight) (s : Y.G.tallies.Entry) (z : Y.G.Said) : Y.G.Said :=
  if z.n = n ∧ z.u.au = u.au ∧ z.u.round + 1 = u.round then { z with entry := some s } else z
theorem marked_eq {n s} {z : Y.G.Said} : (marked n u s z).u = z.u ∧ (marked n u s z).n = z.n ∧ (marked n u s z).msg = z.msg := by
  unfold marked; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
theorem note_cases (j) : (m.note u o).trail j = m.trail j ∨ (∃ k, (m.note u o).trail j = m.trail j ++ [⟨newest m u.au j, u, k, none⟩]) ∨
    ∃ s, (m.note u o).trail j = (m.trail j).map (marked (newest m u.au j) u s) ++ [⟨newest m u.au j, u, 0, none⟩] := by
  unfold Mem.note
  dsimp only
  split_ifs
  · split
    exacts [.inr (.inl ⟨_, rfl⟩), .inr (.inr ⟨_, rfl⟩), .inl rfl]
  · exact .inl rfl
theorem note_revealed (hj : j ∈ u.O) {s} (e : o j = .revealed s) :
    (m.note u o).trail j = (m.trail j).map (marked (newest m u.au j) u s.1) ++ [⟨newest m u.au j, u, 0, none⟩] := by
  unfold Mem.note
  dsimp only
  rw [if_neg (not_not.2 hj), e]
  rfl
theorem note_sent (hj : j ∈ u.O) {k d} (e : o j = .sent k d) : (m.note u o).trail j = m.trail j ++ [⟨newest m u.au j, u, k, none⟩] := by
  unfold Mem.note
  dsimp only
  rw [if_neg (not_not.2 hj), e]
theorem mem_note {z} (hz : z ∈ (m.note u o).trail j) :
    (∃ z₀ ∈ m.trail j, z.u = z₀.u ∧ z.n = z₀.n) ∨ (z.u = u ∧ z.n = newest m u.au j) := by
  obtain e | ⟨k, e⟩ | ⟨s, e⟩ := note_cases (m := m) (u := u) (o := o) j <;> rw [e] at hz
  · exact .inl ⟨z, hz, rfl, rfl⟩
  · rcases List.mem_append.1 hz with hz | hz
    exacts [.inl ⟨z, hz, rfl, rfl⟩, .inr (by rw [List.mem_singleton.1 hz]; exact ⟨rfl, rfl⟩)]
  · rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨z₀, h₀, rfl⟩ := List.mem_map.1 hz
      exact .inl ⟨z₀, h₀, marked_eq.1, marked_eq.2.1⟩
    · exact .inr (by rw [List.mem_singleton.1 hz]; exact ⟨rfl, rfl⟩)
theorem count_note (p : Y.G.Sight → Bool) : ((m.note u o).trail j).countP (fun z => p z.u) ≤ (m.trail j).countP (fun z => p z.u) + 1 := by
  obtain e | ⟨k, e⟩ | ⟨s, e⟩ := note_cases (m := m) (u := u) (o := o) j <;> rw [e]
  · omega
  · rw [List.countP_append]
    exact Nat.add_le_add_left List.countP_le_length _
  · rw [List.countP_append, List.countP_map]
    refine Nat.add_le_add (le_of_eq (List.countP_congr fun z _ => ?_)) List.countP_le_length
    simp only [comp, marked_eq.1]
theorem pairwise_note {R : Y.G.Sight → Y.G.Sight → Prop} (p : (m.trail j).Pairwise fun z z' => R z.u z'.u) (k : ∀ z ∈ m.trail j, R z.u u) :
    ((m.note u o).trail j).Pairwise fun z z' => R z.u z'.u := by
  obtain e | ⟨_, e⟩ | ⟨s, e⟩ := note_cases (m := m) (u := u) (o := o) j <;> rw [e]
  · exact p
  · exact List.pairwise_append.2 ⟨p, List.pairwise_singleton _ _, fun z hz z' hz' => by rw [List.mem_singleton.1 hz']; exact k z hz⟩
  · refine List.pairwise_append.2 ⟨List.pairwise_map.2 (p.imp fun q => by rwa [marked_eq.1, marked_eq.1]), List.pairwise_singleton _ _,
      fun z hz z' hz' => ?_⟩
    obtain ⟨z₀, h₀, rfl⟩ := List.mem_map.1 hz
    rw [List.mem_singleton.1 hz', marked_eq.1]
    exact k z₀ h₀
theorem keeps_note : Keeps m (m.note u o) := by
  refine ⟨rfl, rfl, rfl, fun j z hz => ?_⟩
  obtain e | ⟨k, e⟩ | ⟨s, e⟩ := note_cases (m := m) (u := u) (o := o) j <;> rw [e]
  · exact ⟨z, hz, rfl, rfl⟩
  · exact ⟨z, List.mem_append_left _ hz, rfl, rfl⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hz), marked_eq.1, marked_eq.2.2⟩
theorem fold_add (au) (l : List Y.G.H) (d : l.Nodup) (m : Y.X.Mem) : ∃ t, l.foldl (fun m j => m.add au j) m = { m with tasks := t } ∧
    ∀ au' j, (t au' j).length = (m.tasks au' j).length + if au' = au ∧ j ∈ l then 1 else 0 := by
  induction l generalizing m with
  | nil => exact ⟨m.tasks, rfl, by simp⟩
  | cons i l ih =>
    obtain ⟨t, e, k⟩ := ih (List.nodup_cons.1 d).2 (m.add au i)
    refine ⟨t, e, fun au' j => ?_⟩
    rw [k]
    have := (List.nodup_cons.1 d).1
    by_cases a : au' = au
    · subst a
      by_cases b : j = i
      · subst b; simp [Mem.add, this]
      · simp [Mem.add, b]
    · simp [Mem.add, a]
theorem keeps_open (au O) : Keeps m (openAll au O m) ∧ (openAll au O m).trail = m.trail ∧ ∀ au' j,
    ((openAll au O m).tasks au' j).length = (m.tasks au' j).length + if au' = au ∧ j ∈ O then 1 else 0 := by
  obtain ⟨t, e, k⟩ := fold_add au O.toList (nodup_toList O) m
  unfold openAll
  rw [e]
  exact ⟨⟨rfl, rfl, rfl, fun _ z hz => ⟨z, hz, rfl, rfl⟩⟩, rfl, by simpa only [mem_toList] using k⟩
theorem Turn.Gives.mono (g : J.Gives m u e y) (k : Keeps m m') : J.Gives m' u e y :=
  ⟨g.1, g.2.1, fun n => let ⟨d, e, h⟩ := g.2.2 n; ⟨d, e, fun j hj =>
    let ⟨z, hz, a, b⟩ := h j hj; let ⟨z', hz', a', b'⟩ := k.2.2.2 j z hz; ⟨z', hz', a'.trans a, b'.trans b⟩⟩⟩
theorem Turn.Hop.mono (g : J.Hop m u v) (k : Keeps m m') : J.Hop m' u v := let ⟨e, y, g, q⟩ := g; ⟨e, y, g.mono k, q⟩
theorem Keeps.first (k : Keeps m m') (r l) : m'.naming r l = m.naming r l ∧ m'.first r l = m.first r l := by
  have : m'.tag = m.tag := funext fun x => by simp only [Mem.tag, k.2.1]
  exact ⟨by simp only [Mem.naming, this], funext fun g => by simp only [Mem.first, this, k.1]⟩
theorem Turn.Ran.mono (c : J.Ran m u) (k : Keeps m m') : J.Ran m' u :=
  let ⟨g, e, p⟩ := c; ⟨g, (k.first _ _).1 ▸ e, (k.first _ _).2 ▸ lift_path (fun _ _ h => h.mono k) p⟩
theorem Turn.Course.mono (c : J.Course m u) (k : Keeps m m') : J.Course m' u :=
  c.imp (·.mono k) fun ⟨u₁, e, y, s, g, c, gv, sh, t, p⟩ => ⟨u₁, e, y, s, g, c.mono k, gv.mono k, sh, t, lift_path (fun _ _ h => h.mono k) p⟩
theorem Base.mono (b : Base m w) (k : Keeps m m') : Base m' w :=
  { b with
    reqs := b.reqs.trans k.1.symm
    digest := b.digest.trans k.2.1.symm
    offers := k.2.2.1 ▸ b.offers
    drawn := by rw [k.1, k.2.1]; exact b.drawn
    single := by rw [k.2.1]; exact b.single
    started := by rw [k.1]; exact b.started
    joined := by rw [k.1]; exact b.joined }
theorem leads_mono (l : Y.X.Leads m Y.T u) (k : Keeps m m') : Y.X.Leads m' Y.T u :=
  l.mono (fun _ _ _ e => e) (fun _ _ e => k.2.1 ▸ e) fun _ _ => by rw [k.1]
end ExactSeeds.Robust.Proof.Progress

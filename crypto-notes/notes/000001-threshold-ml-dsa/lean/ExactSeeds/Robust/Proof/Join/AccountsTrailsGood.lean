import ExactSeeds.Robust.Proof.AccountsViews
/-! The invariant on the rounds, tasks and refused attempts of one party with one store. -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Acc.One
open Classical Finset Function Common Engine
open ExactSeeds.Robust.Proof ExactSeeds.Robust.Proof.Setup ExactSeeds.Robust.Proof.Acc
open Shares (Rg Place Wire)

variable {X : Robust.Proof.Setup} (ok : ℕ → Prop) (ok' : X.G.Dg → Prop)
/-- The names that a refused attempt reads are admitted. -/
def Shelf (z : X.Shut) : Prop := (∀ x ∈ z.2.2.name :: z.2.2.kept :: z.2.2.fresh :: z.1.req.gates, ok x.1) ∧ ok' z.2.2.tag.1
/-- The names that a view reads are admitted. -/
def Names (u : X.G.Sight) : Prop :=
  ∀ a < u.count, (∀ x ∈ (u.seen a).name :: (u.seen a).kept :: (u.seen a).fresh :: gates u a, ok x.1) ∧ ok' (u.seen a).tag.1
variable (fine : Prop) (i : X.G.H) (h : X.G.Store)
/-- The invariant for party i with the store h. -/
structure Good (m : X.Mem) (tl : X.G.tallies.State) : Prop where
  trail : ∀ z ∈ m.trail i, fine ∧ X.Grown z.u ∧ Names ok ok' z.u ∧ Carries i h z
  count : ∀ z ∈ m.trail i, z.n < (m.tasks z.u.au i).length
  tasks : ∀ au (n : ℕ) u, (m.tasks au i)[n]? = some (some u) → fine ∧ X.Grown u ∧ Names ok ok' u ∧ u.au = au ∧
    u.Goes X.t ∧ Seats tl i h u ∧ ∀ z ∈ m.trail i, z.n = n → z.u.au = au → z.u.round ≤ u.round ∧ (z.u.round = u.round → z.u = u)
  ended : ∀ z ∈ m.ended i, fine ∧ Shelf ok ok' z ∧ ∃ u₀ u e y, X.Opening u₀ ∧ X.After u₀ u ∧ X.Takes u e y ∧ X.Shuts u e y z
/-- The party is about to send on the view v for its task n. -/
structure Pend (m : X.Mem) (tl : X.G.tallies.State) (n : ℕ) (v : X.G.Sight) : Prop where
  fine : fine
  grown : X.Grown v
  names : Names ok ok' v
  count : n < (m.tasks v.au i).length
  line : ∀ z ∈ m.trail i, z.n = n → z.u.au = v.au → z.u.round < v.round ∧ (z.u.round + 1 = v.round → z.u.g = v.prev ∧ Seats tl i h z.u)
variable {ok ok' fine i h} {m m' : X.Mem} {tl tl' : X.G.tallies.State} {n : ℕ} {u v : X.G.Sight}

theorem Good.tally (k : Good ok ok' fine i h m tl) (l : Lasts tl tl') : Good ok ok' fine i h m tl' :=
  ⟨k.trail, k.count, fun au n u e => let ⟨a, c, d, e, f, g, h⟩ := k.tasks au n u e; ⟨a, c, d, e, f, g.lasts l, h⟩, k.ended⟩
theorem Pend.tally (k : Pend ok ok' fine i h m tl n v) (l : Lasts tl tl') : Pend ok ok' fine i h m tl' n v :=
  ⟨k.fine, k.grown, k.names, k.count, fun z a b c => ⟨(k.line z a b c).1, fun e =>
    ⟨((k.line z a b c).2 e).1, ((k.line z a b c).2 e).2.lasts l⟩⟩⟩
/-- The store may move where no admitted view reads it. -/
theorem Good.moved {ok₂ ok₂' fine₂ h₂} (k : Good ok ok' fine i h m tl) (a : ∀ b, ok b → ok₂ b) (a' : ∀ g, ok' g → ok₂' g)
    (f : fine → fine₂) (s : fine → ∀ u, Names ok ok' u → Agree u h h₂) : Good ok₂ ok₂' fine₂ i h₂ m tl := by
  have up {u : X.G.Sight} (p : Names ok ok' u) : Names ok₂ ok₂' u := fun b l => ⟨fun x hx => a _ ((p b l).1 x hx), a' _ (p b l).2⟩
  refine ⟨fun z hz => ?_, k.count, fun au n u hu => ?_, fun z hz => ?_⟩
  · obtain ⟨c, d, p, q⟩ := k.trail z hz
    have g := s c _ p
    exact ⟨f c, d, up p, q.1.trans (message_congr d g), fun e he x hx => (q.2 e he x hx).trans (entry_congr d g hx).1⟩
  · obtain ⟨c, d, p, q, w, y, z⟩ := k.tasks au n u hu
    refine ⟨f c, d, up p, q, w, fun x hx => ?_, z⟩
    obtain ⟨t, h₁, h₂⟩ := y x hx
    exact ⟨t, h₁, h₂.trans (entry_congr d (s c _ p) hx).1⟩
  · obtain ⟨c, p, q⟩ := k.ended z hz
    exact ⟨f c, ⟨fun x hx => a _ (p.1 x hx), a' _ p.2⟩, q⟩
theorem Good.shut (k : Good ok ok' fine i h m tl) (au n) : Good ok ok' fine i h (m.put au i n none) tl :=
  ⟨k.trail, fun z hz => by rw [put_length]; exact k.count z hz,
    fun au' n' u e => (put_get e).elim (fun c => nomatch c.2.2.2) fun c => k.tasks au' n' u c.2, k.ended⟩
theorem Good.add (k : Good ok ok' fine i h m tl) (au) : Good ok ok' fine i h (m.add au i) tl := by
  refine ⟨k.trail, fun z hz => (k.count z hz).trans_le (add_length ..), fun au' n u e => k.tasks au' n u ?_, k.ended⟩
  by_cases a : au' = au
  · subst a
    simp only [Mem.add, update_self, List.getElem?_append] at e
    split at e
    · exact e
    · cases List.mem_singleton.1 (List.mem_of_getElem? e)
  · simpa [Mem.add, a] using e
theorem Good.restart (m : X.Mem) : Good ok ok' fine i h { m with
    tasks := fun au => update (m.tasks au) i ((m.tasks au i).map fun _ => none), ended := update m.ended i []
    trail := update m.trail i [] } tl :=
  ⟨fun z hz => by simp at hz, fun z hz => by simp at hz, fun au n u e => by simpa using List.mem_of_getElem? e, fun z hz => by simp at hz⟩
theorem Good.withEnded (k : Good ok ok' fine i h m tl) {l : List X.Shut} (hl : ∀ z ∈ l, fine ∧ Shelf ok ok' z ∧
    ∃ u₀ u e y, X.Opening u₀ ∧ X.After u₀ u ∧ X.Takes u e y ∧ X.Shuts u e y z) :
    Good ok ok' fine i h { m with ended := update m.ended i (l ++ m.ended i) } tl :=
  ⟨k.trail, k.count, k.tasks, fun z hz => (List.mem_append.1 (by simpa using hz)).elim (hl z) (k.ended z)⟩
/-- The party notes the round that it sends. -/
theorem Good.note (k : Good ok ok' fine i h m tl) (p : Pend ok ok' fine i h m tl n v) {x : Option X.G.Sight} {l : List X.G.Said}
    (hx : ∀ u, x = some u → u = v ∧ v.Goes X.t ∧ Seats tl i h v) (hl : ∀ z ∈ l, Carries i h z ∧ ∃ w ∈ m.trail i, z.n = w.n ∧ z.u = w.u) :
    Good ok ok' fine i h { m.put v.au i n x with trail := update m.trail i (l ++ [⟨n, v, v.message X.A X.t i h, none⟩]) } tl := by
  have cases {z} (hz : z ∈ update m.trail i (l ++ [⟨n, v, v.message X.A X.t i h, none⟩]) i) :
      (Carries i h z ∧ ∃ w ∈ m.trail i, z.n = w.n ∧ z.u = w.u) ∨ z = ⟨n, v, v.message X.A X.t i h, none⟩ :=
    (List.mem_append.1 (by simpa only [update_self] using hz)).imp (hl z) List.mem_singleton.1
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun au n' u e => ?_, k.ended⟩
  · rcases cases hz with ⟨c, w, hw, -, e⟩ | rfl
    · obtain ⟨a, d, q, -⟩ := k.trail w hw
      exact ⟨a, e ▸ d, e ▸ q, c⟩
    · exact ⟨p.fine, p.grown, p.names, rfl, nofun⟩
  · refine lt_of_lt_of_eq ?_ (put_length v.au i n x _ i).symm
    rcases cases hz with ⟨-, w, hw, e, e'⟩ | rfl
    · rw [e, e']; exact k.count w hw
    · exact p.count
  · rcases put_get e with ⟨rfl, -, rfl, c⟩ | ⟨c, e⟩
    · obtain ⟨rfl, g, s⟩ := hx u c
      refine ⟨p.fine, p.grown, p.names, rfl, g, s, fun z hz a b => ?_⟩
      rcases cases hz with ⟨-, w, hw, e, e'⟩ | rfl
      · have := (p.line w hw (e ▸ a) (e' ▸ b)).1
        rw [e']
        exact ⟨this.le, fun d => absurd d this.ne⟩
      · exact ⟨le_rfl, fun _ => rfl⟩
    · obtain ⟨a, d, q, w, y, s, z⟩ := k.tasks au n' u e
      refine ⟨a, d, q, w, y, s, fun z' hz e₁ e₂ => ?_⟩
      rcases cases hz with ⟨-, w, hw, e, e'⟩ | rfl
      · rw [e']; exact z w hw (e ▸ e₁) (e' ▸ e₂)
      · exact (c ⟨e₂.symm, rfl, e₁.symm⟩).elim
/-- A new task has no earlier round. -/
theorem Good.fresh (k : Good ok ok' fine i h m tl) {au} (e : v.au = au) (a : fine) (c : X.First v) (d : Names ok ok' v) :
    Pend ok ok' fine i h (m.add au i) tl (m.tasks au i).length v := by
  subst e
  refine ⟨a, ⟨v, c, .refl⟩, d, add_self .., fun z hz e₁ e₂ => ?_⟩
  have := k.count z hz
  rw [e₁, e₂] at this
  exact absurd this (lt_irrefl _)
/-- The view after a reply is one on which the party may send. -/
theorem Good.pend (k : Good ok ok' fine i h m tl) {au} (q : (m.tasks au i)[n]? = some (some u)) {e y} (t : X.Takes u e y) :
    Pend ok ok' fine i h m tl n (X.next u e y) := by
  obtain ⟨a, c, d, rfl, -, s, l⟩ := k.tasks au n u q
  refine ⟨a, Sched.grown_next c t, d, (List.getElem?_eq_some_iff.1 q).1, fun z hz e₁ e₂ => ?_⟩
  obtain ⟨l₁, l₂⟩ := l z hz e₁ e₂
  refine ⟨Nat.lt_succ_of_le l₁, fun o => ?_⟩
  rw [l₂ (Nat.succ_injective o)]
  exact ⟨rfl, s⟩
/-- The party notes the attempts that a reply refuses. -/
theorem Good.refuses (k : Good ok ok' fine i h m tl) (b : fine) (c : X.Grown u) {r e y} (q : u.key = .inl r) (t : X.Takes u e y)
    (p : Names ok ok' (X.next u e y)) : Good ok ok' fine i h { m with ended := update m.ended i ((((List.range r.attempts.length).filter fun a =>
      u.Ends X.t ∧ r.Refuses ((X.next u e y).hints X.t) u.view (u.said X.t e) a).map
        fun a => (⟨r, u.view ++ [u.said X.t e], a⟩, (X.next u e y).g, (X.next u e y).seen a)) ++ m.ended i) } tl := by
  obtain ⟨u₀, f, path⟩ := c
  have o := Sched.first_run f ((Sched.after_au path).symm.trans (Sched.run_au q))
  refine k.withEnded fun w hw => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
  obtain ⟨h₁, h₂⟩ := List.mem_filter.1 ha
  have h₁ := List.mem_range.1 h₁
  have h₂ := of_decide_eq_true h₂
  have p := p a (by rw [Sched.run_count (Sched.next_key.trans q)]; exact h₁)
  have g : gates (X.next u e y) a = r.gates := by rw [gates, Sched.next_key, q]; rfl
  exact ⟨b, ⟨g ▸ p.1, p.2⟩, u₀, u, e, y, o, path, t, r, a, q, h₁, h₂.1, h₂.2, rfl⟩
/-- The first view of an audit reads what its attempts read. -/
theorem names_audit {z : X.Shut} {zs g} (k : ∀ w ∈ z :: zs, Shelf ok ok' w) : Names ok ok' (auditing X.t z zs g) := fun a l => by
  have l : a < (z :: zs).length := by simpa [Sight.count, Sight.key, auditing, Sight.arm] using l
  have k := k _ (List.getElem_mem l)
  have e : (z :: zs).getD a z = (z :: zs)[a] := List.getD_eq_getElem _ _ l
  have e' : gates (auditing X.t z zs g) a = (z :: zs)[a].1.req.gates := by
    show ((((z :: zs).map (·.1))[a]?).map (·.req.gates)).getD [] = _
    rw [List.getElem?_map, List.getElem?_eq_getElem l]; rfl
  rw [e', ← e]
  rw [← e] at k
  exact k
end ExactSeeds.Robust.Join.Proof.Acc.One

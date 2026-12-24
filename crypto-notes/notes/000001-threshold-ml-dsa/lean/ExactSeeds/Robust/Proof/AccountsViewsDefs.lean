import ExactSeeds.Robust.Proof.AccountsBook
import ExactSeeds.Robust.Proof.SchedBase
/-! The invariant of the game on points, and the changes of memory that keep it. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Acc
open Classical Finset Function Common Engine Setup
open RobustTools (Quad Claim Checks Accounting Veiling Affine Lies veil)
open Shares (Rg Place Wire)
open RobustTools (Committing)

variable {X : Setup} (μ : X.G.Streams)
/-- A refused attempt reads fixed addresses only. -/
def Shelved (m : X.Mem) (z : X.Shut) : Prop := (∀ c w, (Shares.Wire.batch c w = none ∨
    ∃ x ∈ z.2.2.name :: z.2.2.kept :: z.2.2.fresh :: z.1.req.gates, Shares.Wire.batch c w = some x.1) ∧
    (∀ x, topName c w = some x → x = z.2.2.name) → m.Out c w) ∧ m.shown z.2.2.tag.1
/-- The seat of `j` under the digest of the view holds the entry that the view gives on the store `h`. -/
def Seats (tl : X.G.tallies.State) (j : X.G.H) (h : X.G.Store) (u : X.G.Sight) : Prop :=
  ∀ x, u.check X.t = some x → ∃ s, tl.seat u.g j = some s ∧ s.m = u.entry X.A x j h
/-- The invariant of the game on points. -/
structure Good (m : X.Mem) (st : X.St) (tl : X.G.tallies.State) : Prop where
  book : Book m st
  trail : ∀ j, ∀ z ∈ m.trail j, j ∉ X.C ∧ m.known ≠ none ∧ X.Grown z.u ∧ Pinned m z.u ∧ Carries j (held μ m st j) z
  count : ∀ j, ∀ z ∈ m.trail j, z.n < (m.tasks z.u.au j).length
  tasks : ∀ au j (n : ℕ) u, (m.tasks au j)[n]? = some (some u) → j ∉ X.C ∧ m.known ≠ none ∧ X.Grown u ∧ Pinned m u ∧ u.au = au ∧
    u.Goes X.t ∧ Seats tl j (held μ m st j) u ∧
    ∀ z ∈ m.trail j, z.n = n → z.u.au = au → z.u.round ≤ u.round ∧ (z.u.round = u.round → z.u = u)
  ended : ∀ j, ∀ z ∈ m.ended j, m.known ≠ none ∧ Shelved m z ∧
    ∃ u₀ u e y, X.Opening u₀ ∧ X.After u₀ u ∧ X.Takes u e y ∧ X.Shuts u e y z
/-- Party `i` is about to send on the view `v` for its task `n`. -/
structure Pend (m : X.Mem) (st : X.St) (tl : X.G.tallies.State) (i : X.G.H) (n : ℕ) (v : X.G.Sight) : Prop where
  honest : i ∉ X.C
  known : m.known ≠ none
  grown : X.Grown v
  pinned : Pinned m v
  count : n < (m.tasks v.au i).length
  line : ∀ z ∈ m.trail i, z.n = n → z.u.au = v.au → z.u.round < v.round ∧
    (z.u.round + 1 = v.round → z.u.g = v.prev ∧ Seats tl i (held μ m st i) z.u)
variable {μ} {m m' : X.Mem} {st st' : X.St} {tl tl' : X.G.tallies.State} {i j : X.G.H} {n : ℕ} {u v : X.G.Sight} {h : X.G.Store}

/-! ## Seats keep their entries -/

/-- Each seat stays, with its entry. -/
def Lasts (tl tl' : X.G.tallies.State) : Prop := ∀ g j s, tl.seat g j = some s → ∃ s', tl'.seat g j = some s' ∧ s'.m = s.m
theorem Lasts.refl : Lasts tl tl := fun _ _ s e => ⟨s, e, rfl⟩
theorem seat_put (g j s) : (tl.put g j s).seat g j = some s := by simp [Committing.State.put]
theorem lasts_put {g s'} (e : ∀ s, tl.seat g j = some s → s'.m = s.m) : Lasts tl (tl.put g j s') := by
  intro g' j' s hs
  by_cases a : g' = g
  · subst a
    by_cases b : j' = j
    · subst b; exact ⟨s', seat_put .., e s hs⟩
    · exact ⟨s, by simpa [Committing.State.put, b] using hs, rfl⟩
  · exact ⟨s, by simpa [Committing.State.put, a] using hs, rfl⟩
theorem lasts_reveal (g root) : Lasts tl (tl.reveal g j root).2 ∧
    ∀ z, (tl.reveal g j root).1 = some z → ∃ s, tl.seat g j = some s ∧ z.1 = s.m := by
  unfold Committing.State.reveal
  split
  · rename_i x e
    split
    · exact ⟨lasts_put fun s hs => by rw [e] at hs; cases hs; rfl, fun z hz => by cases hz; exact ⟨x, e, rfl⟩⟩
    · exact ⟨.refl, nofun⟩
  · exact ⟨.refl, nofun⟩
theorem Seats.lasts (k : Seats tl j h u) (l : Lasts tl tl') : Seats tl' j h u := fun x e =>
  let ⟨_, a, b⟩ := k x e; let ⟨s', a', b'⟩ := l _ _ _ a; ⟨s', a', b'.trans b⟩
theorem Good.tally (k : Good μ m st tl) (l : Lasts tl tl') : Good μ m st tl' :=
  ⟨k.book, k.trail, k.count, fun au j n u e => let ⟨a, b, c, d, e, f, g, h⟩ := k.tasks au j n u e; ⟨a, b, c, d, e, f, g.lasts l, h⟩, k.ended⟩
theorem Pend.tally (k : Pend μ m st tl i n v) (l : Lasts tl tl') : Pend μ m st tl' i n v :=
  ⟨k.honest, k.known, k.grown, k.pinned, k.count, fun z a b c => ⟨(k.line z a b c).1, fun e =>
    ⟨((k.line z a b c).2 e).1, ((k.line z a b c).2 e).2.lasts l⟩⟩⟩

/-! ## Changes of the state -/

theorem held_values (e : st'.values = st.values) : held μ m st' = held μ m st := by unfold held; rw [e]
theorem Good.values (k : Good μ m st tl) (b : Book m st') (e : st'.values = st.values) : Good μ m st' tl :=
  ⟨b, by rw [held_values e]; exact k.trail, k.count, by rw [held_values e]; exact k.tasks, k.ended⟩
theorem Pend.values (k : Pend μ m st tl i n v) (e : st'.values = st.values) : Pend μ m st' tl i n v :=
  ⟨k.honest, k.known, k.grown, k.pinned, k.count, by rw [held_values e]; exact k.line⟩
/-- An ask on streams, batches or items keeps the invariant. -/
theorem Good.moved (k : Good μ m st tl) (b : Book m' st') (s : Kept m st m' st') (e₁ : m'.tasks = m.tasks) (e₂ : m'.ended = m.ended)
    (e₃ : m'.trail = m.trail) : Good μ m' st' tl := by
  refine ⟨b, fun j z hz => ?_, by rw [e₁, e₃]; exact k.count, fun au j n u hu => ?_, fun j z hz => ?_⟩
  · obtain ⟨a, c, d, p, q⟩ := k.trail j z (e₃ ▸ hz)
    have g := ((s c).match (μ := μ) j).agree p
    exact ⟨a, (s c).known, d, (s c).pinned p, q.1.trans (message_congr d g), fun e he x hx => (q.2 e he x hx).trans (entry_congr d g hx).1⟩
  · obtain ⟨a, c, d, p, q, w, y, z⟩ := k.tasks au j n u (e₁ ▸ hu)
    refine ⟨a, (s c).known, d, (s c).pinned p, q, w, fun x hx => ?_, e₃ ▸ z⟩
    obtain ⟨t, h₁, h₂⟩ := y x hx
    exact ⟨t, h₁, h₂.trans (entry_congr d (((s c).match (μ := μ) j).agree p) hx).1⟩
  · obtain ⟨c, p, q⟩ := k.ended j z (e₂ ▸ hz)
    exact ⟨(s c).known, ⟨fun c' w r => ((s c).out c' w (p.1 c' w r)).1, ((s c).shown _ p.2).1⟩, q⟩

/-! ## Changes of tasks, trails and refused attempts -/

theorem put_length (au i n x au' j) : ((m.put au i n x).tasks au' j).length = (m.tasks au' j).length := by
  by_cases a : au' = au
  · subst a
    by_cases b : j = i
    · subst b; simp [Mem.put]
    · simp [Mem.put, b]
  · simp [Mem.put, a]
theorem put_get {au x au' n'} (e : ((m.put au i n x).tasks au' j)[n']? = some (some u)) :
    (au' = au ∧ j = i ∧ n' = n ∧ x = some u) ∨ (¬ (au' = au ∧ j = i ∧ n' = n) ∧ (m.tasks au' j)[n']? = some (some u)) := by
  by_cases a : au' = au
  · subst a
    by_cases b : j = i
    · subst b
      simp only [Mem.put, update_self] at e
      by_cases c : n = n'
      · subst c
        rw [List.getElem?_set_self'] at e
        obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e
        exact .inl ⟨rfl, rfl, rfl, e⟩
      · exact .inr ⟨fun d => c d.2.2.symm, by rwa [List.getElem?_set_ne c] at e⟩
    · exact .inr ⟨fun d => b d.2.1, by simpa [Mem.put, b] using e⟩
  · exact .inr ⟨fun d => a d.1, by simpa [Mem.put, a] using e⟩
theorem level_refl : Level m m := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Good.shut (k : Good μ m st tl) (au i n) : Good μ (m.put au i n none) st tl :=
  ⟨k.book.level level_refl, k.trail, fun j z hz => by rw [put_length]; exact k.count j z hz,
    fun au' j n' u e => (put_get e).elim (fun c => nomatch c.2.2.2) fun c => k.tasks au' j n' u c.2, k.ended⟩
theorem add_length (au i au' j) : (m.tasks au' j).length ≤ ((m.add au i).tasks au' j).length := by
  by_cases a : au' = au
  · subst a
    by_cases b : j = i
    · subst b; simp [Mem.add]
    · simp [Mem.add, b]
  · simp [Mem.add, a]
theorem add_self (au i) : (m.tasks au i).length < ((m.add au i).tasks au i).length := by simp [Mem.add]
theorem Good.add (k : Good μ m st tl) (au i) : Good μ (m.add au i) st tl := by
  refine ⟨k.book.level level_refl, k.trail, fun j z hz => (k.count j z hz).trans_le (add_length ..), fun au' j n u e => k.tasks au' j n u ?_,
    k.ended⟩
  by_cases a : au' = au
  · subst a
    by_cases b : j = i
    · subst b
      simp only [Mem.add, update_self, List.getElem?_append] at e
      split at e
      · exact e
      · cases List.mem_singleton.1 (List.mem_of_getElem? e)
    · simpa [Mem.add, b] using e
  · simpa [Mem.add, a] using e
theorem Good.restart (k : Good μ m st tl) (i) : Good μ { m with
    tasks := fun au => update (m.tasks au) i ((m.tasks au i).map fun _ => none), ended := update m.ended i []
    trail := update m.trail i [] } st tl := by
  have old {j z} (hz : z ∈ update m.trail i [] j) : j ≠ i ∧ z ∈ m.trail j := by
    by_cases b : j = i
    · subst b; simp at hz
    · exact ⟨b, by simpa [b] using hz⟩
  refine ⟨k.book.level level_refl, fun j z hz => k.trail j z (old hz).2, fun j z hz => ?_, fun au j n u e => ?_, fun j z hz => k.ended j z ?_⟩
  · simpa [(old hz).1] using k.count j z (old hz).2
  · have b : j ≠ i := by rintro rfl; simpa using List.mem_of_getElem? e
    obtain ⟨a, c, d, p, q, w, y, z⟩ := k.tasks au j n u (by simpa [b] using e)
    exact ⟨a, c, d, p, q, w, y, fun z' hz => z z' (old hz).2⟩
  · by_cases b : j = i
    · subst b; simp at hz
    · simpa [b] using hz
theorem Good.withEnded (k : Good μ m st tl) (i) {l : List X.Shut} (hl : ∀ z ∈ l, m.known ≠ none ∧ Shelved m z ∧
    ∃ u₀ u e y, X.Opening u₀ ∧ X.After u₀ u ∧ X.Takes u e y ∧ X.Shuts u e y z) :
    Good μ { m with ended := update m.ended i (l ++ m.ended i) } st tl := by
  refine ⟨k.book.level level_refl, k.trail, k.count, k.tasks, fun j z hz => ?_⟩
  by_cases b : j = i
  · subst b
    exact (List.mem_append.1 (by simpa using hz)).elim (hl z) (k.ended j z)
  · exact k.ended j z (by simpa [b] using hz)
/-- A party notes the round that it sends. Earlier rounds keep their numbers and views. -/
theorem Good.note (k : Good μ m st tl) (p : Pend μ m st tl i n v) {x : Option X.G.Sight} {l : List X.G.Said}
    (hx : ∀ u, x = some u → u = v ∧ v.Goes X.t ∧ Seats tl i (held μ m st i) v)
    (hl : ∀ z ∈ l, Carries i (held μ m st i) z ∧ ∃ w ∈ m.trail i, z.n = w.n ∧ z.u = w.u) :
    Good μ { m.put v.au i n x with trail := update m.trail i (l ++ [⟨n, v, v.message X.A X.t i (held μ m st i), none⟩]) } st tl := by
  have cases {j z} (hz : z ∈ update m.trail i (l ++ [⟨n, v, v.message X.A X.t i (held μ m st i), none⟩]) j) :
      (Carries j (held μ m st j) z ∧ ∃ w ∈ m.trail j, z.n = w.n ∧ z.u = w.u) ∨
        (j = i ∧ z = ⟨n, v, v.message X.A X.t i (held μ m st i), none⟩) := by
    by_cases b : j = i
    · subst b
      exact (List.mem_append.1 (by simpa only [update_self] using hz)).imp (hl z) fun c => ⟨rfl, List.mem_singleton.1 c⟩
    · have hz : z ∈ m.trail j := by simpa [b] using hz
      exact .inl ⟨(k.trail j z hz).2.2.2.2, z, hz, rfl, rfl⟩
  refine ⟨k.book.level level_refl, fun j z hz => ?_, fun j z hz => ?_, fun au j n' u e => ?_, k.ended⟩
  · rcases cases hz with ⟨c, w, hw, -, e⟩ | ⟨rfl, rfl⟩
    · obtain ⟨a, b, d, q, -⟩ := k.trail j w hw
      exact ⟨a, b, e ▸ d, e ▸ q, c⟩
    · exact ⟨p.honest, p.known, p.grown, p.pinned, rfl, nofun⟩
  · refine lt_of_lt_of_eq ?_ (put_length v.au i n x _ j).symm
    rcases cases hz with ⟨-, w, hw, e, e'⟩ | ⟨rfl, rfl⟩
    · rw [e, e']; exact k.count j w hw
    · exact p.count
  · rcases put_get e with ⟨rfl, rfl, rfl, c⟩ | ⟨c, e⟩
    · obtain ⟨rfl, g, s⟩ := hx u c
      refine ⟨p.honest, p.known, p.grown, p.pinned, rfl, g, s, fun z hz a b => ?_⟩
      rcases cases hz with ⟨-, w, hw, e, e'⟩ | ⟨-, rfl⟩
      · have := (p.line w hw (e ▸ a) (e' ▸ b)).1
        rw [e']
        exact ⟨this.le, fun d => absurd d this.ne⟩
      · exact ⟨le_rfl, fun _ => rfl⟩
    · obtain ⟨a, b, d, q, w, y, s, z⟩ := k.tasks au j n' u e
      refine ⟨a, b, d, q, w, y, s, fun z' hz e₁ e₂ => ?_⟩
      rcases cases hz with ⟨-, w, hw, e, e'⟩ | ⟨rfl, rfl⟩
      · rw [e']; exact z w hw (e ▸ e₁) (e' ▸ e₂)
      · exact (c ⟨e₂.symm, rfl, e₁.symm⟩).elim
end ExactSeeds.Robust.Proof.Acc

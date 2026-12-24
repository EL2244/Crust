import ExactSeeds.Robust.Proof.FactsBooks
/-! Steps that keep the order of acts while no party sends a new message. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
variable {X : Setup} {u u' v : X.G.Sight} {m m' : X.Mem} {T' : X.Tb} {st st' : X.St} {p p' : X.Pub} {pend pend' : X.Pend} {i j : X.G.H}
  {n : ℕ}

theorem Entered.mono (h : Entered st j u) (k : Keeps st st') : Entered st' j u := by
  unfold Entered at h ⊢
  rcases e : u.key with r | l <;> rw [e] at h
  exacts [HasSent.mono h k, k.audits h]
/-- A step in which no party sends a message of a round and no tally moves. -/
structure Mute (p p' : X.Pub) : Prop where
  later : Later p.m p.T p'.m p'.T
  keeps : Keeps p.st p'.st
  reach : Reach X.C X.cap (hintOf X.H X.pk) X.topOf p'.st
  books : Books p'.m p'.st
  said : p'.said = p.said
  tally : p'.tally = p.tally
/-- What the order asks of a party that is about to send on the view `v` of its task `n`. -/
def Pub.Ready (p : X.Pub) (i : X.G.H) (n : ℕ) (v : X.G.Sight) : Prop :=
  i ∈ v.O \ X.C ∧ Fit v ∧ n < (p.m.tasks v.au i).length ∧ p.Leads v ∧ v.step X.t ≠ .stop ∧ ¬ p.said v.g i ∧ p.Came i v ∧ p.Newest i v ∧
    Entered p.st i v ∧ ∀ r, v.key = .inl r → ∃ live : Bool, (p.st.party i).runs[n]? = some ⟨r, v.view, live⟩ ∧ (live ↔ v.Goes X.t)
namespace Mute
variable (s : Mute p p')
include s
theorem up (g j) (h : p.said g j) : p'.said g j := s.said ▸ h
theorem down (g j) (h : p'.said g j) : p.said g j := s.said ▸ h
theorem came (h : p.Came j u) (l : p.Leads u) : p'.Came j u := h.later s.later s.up l fun _ k => s.tally ▸ k
/-- A party stays about to send if its task stays. -/
theorem ready (o : Order p pend) (h : p.Ready i n v) (l : n < (p'.m.tasks v.au i).length)
    (r : v.au = false → (p'.st.party i).runs[n]? = (p.st.party i).runs[n]?) : p'.Ready i n v :=
  let ⟨k₁, k₂, _, k₄, k₅, k₆, k₇, k₈, k₉, k⟩ := h
  ⟨k₁, k₂, l, s.later.leads k₄, k₅, fun d => k₆ (s.down _ _ d), s.came k₇ k₄, k₈.later s.later o fun _ => s.down _ _, k₉.mono s.keeps,
    fun q e => r (key_au e) ▸ k q e⟩
end Mute
/-- The general step. Open tasks are old, and a run behind an open task stays unless its party is about to send on it. -/
theorem Order.move (o : Order p pend) (s : Mute p p') (length : ∀ i, (p'.m.tasks false i).length = (p'.st.party i).runs.length)
    (named : ∀ j r, Has p'.st j r → Has p.st j r ∨ (X.Named p'.m r ∧ ∃ l, p'.T (.name (p'.m.naming r l)) ≠ none))
    (shut : ∀ i (n : ℕ), (p'.m.tasks false i)[n]? = some none → (∀ v, pend' ≠ some (i, n, v) ∨ v.au = true) →
      ∃ z, (p'.st.party i).runs[n]? = some z ∧ z.live = false)
    (tasks : ∀ au i (n : ℕ) u, (p'.m.tasks au i)[n]? = some (some u) → (p.m.tasks au i)[n]? = some (some u) ∧
      ((∀ v, pend' = some (i, n, v) → v.au ≠ au) → (∀ v, pend = some (i, n, v) → v.au ≠ au) ∧
        (au = false → (p'.st.party i).runs[n]? = (p.st.party i).runs[n]?)))
    (ended : ∀ j, ∀ z ∈ p'.m.ended j, z ∈ p.m.ended j ∨ ∃ u, X.InRun p'.m p'.T u ∧ X.Closes p'.T u z ∧ p'.said u.g j)
    (next : ∀ i n v, pend' = some (i, n, v) → p'.Ready i n v ∧
      ∀ (n' : ℕ) u, (p.m.tasks true i)[n']? = some (some u) → v.key = u.key → n = n') : Order p' pend' := by
  have l := s.later
  refine ⟨s.reach, s.books.reqs, s.books.going, s.books.passed, s.books.known, s.books.shown, l.tidy, length, fun j x h => ?_, shut,
    fun au i n u h q => ?_, fun i n v e => (next i n v e).1, fun g j h => ?_, fun j u u' h h' c c' e => ?_, fun j z h => ?_,
    s.tally ▸ o.freed, fun g j z h => ?_, fun u j h c d => ?_, fun g h => ?_, fun i n n' u w h k e => ?_, s.tally ▸ o.here⟩
  · refine (named j _ ⟨x, h, rfl⟩).elim (fun ⟨x', h, e⟩ => ?_) id
    obtain ⟨a, pl, b⟩ := e ▸ o.named j x' h
    obtain ⟨d, b⟩ := Option.ne_none_iff_exists'.1 b
    exact ⟨(l.named (pl := pl) a).1, pl, by rw [(l.named a).2.1, l.table (.name _) d (Option.some_ne_none d) b]; simp⟩
  · obtain ⟨a, b⟩ := tasks au i n u h
    obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇⟩ := o.tasks au i n u a (b q).1
    exact ⟨k₁, k₂, l.leads k₃, k₄, s.up _ _ k₅, k₆.later l o fun _ => s.down _ _, fun r e => (b q).2 (k₂ ▸ key_au e) ▸ k₇ r e⟩
  · obtain ⟨u, k₁, k₂, k₃, k₄, k₅, k₆, k₇⟩ := o.said g j (s.down _ _ h)
    exact ⟨u, l.leads k₁, k₂, k₃, k₄, k₅.mono s.keeps, k₆, s.came k₇ k₁⟩
  · exact (o.line j u u' (o.old l h (s.down _ _ c)) (o.old l h' (s.down _ _ c')) (s.down _ _ c) (s.down _ _ c') e).imp l.path l.path
  · exact (ended j z h).elim (fun h => let ⟨u, a, b, c⟩ := o.ended j z h; ⟨u, l.inRun a, l.closes b, s.up _ _ c⟩) id
  · obtain ⟨u, x, k₁, k₂, k₃, k₄, k₅, k₆⟩ := o.seats g j z (s.tally ▸ h)
    exact ⟨u, x, l.leads k₁, k₂, k₃, k₄, s.up _ _ k₅, fun q => let ⟨v, a, b, c⟩ := k₆ q; ⟨v, l.steps a, b, s.up _ _ c⟩⟩
  · exact s.tally ▸ o.seated u j (o.old l h (s.down _ _ d)) c (s.down _ _ d)
  · exact let ⟨u, a, b⟩ := o.tight g (s.tally ▸ h); ⟨u, a.later l s.up, b⟩
  · exact k.elim (fun k => o.apart i n n' u w (tasks _ _ _ _ h).1 (.inl (tasks _ _ _ _ k).1) e)
      fun k => (next i n w k).2 n' u (tasks _ _ _ _ h).1 e
/-- A step that moves no task and no run keeps the order. -/
theorem Order.frame (o : Order p pend) (s : Mute p p') (mem : p'.m.tasks = p.m.tasks)
    (runs : ∀ i, (p'.st.party i).runs = (p.st.party i).runs) (ended : ∀ j, ∀ z ∈ p'.m.ended j, z ∈ p.m.ended j) : Order p' pend :=
  o.move s (fun i => by rw [mem, runs, o.length]) (fun j r ⟨x, h, e⟩ => .inl ⟨x, runs j ▸ h, e⟩)
    (fun i n h q => runs i ▸ o.shut i n (mem ▸ h) q) (fun au i n u h => ⟨mem ▸ h, fun q => ⟨q, fun _ => by rw [runs]⟩⟩)
    (fun j z h => .inl (ended j z h)) fun i n v e => ⟨s.ready o (o.pend i n v e) (mem ▸ (o.pend i n v e).2.2.1) fun _ => by rw [runs],
      fun n' u h k => o.apart i n n' u v h (.inr e) k⟩
/-- The table and the public memory grow beside the same state of the ideal engine. -/
theorem Order.grow (o : Order p pend) (l : Later p.m p.T m' T') (b : Books m' p.st) (mem : m'.tasks = p.m.tasks)
    (ended : ∀ j, ∀ z ∈ m'.ended j, z ∈ p.m.ended j) : Order { p with m := m', T := T' } pend :=
  o.frame ⟨l, keeps_refl _, o.reach, b, rfl, rfl⟩ mem (fun _ => rfl) ended
/-- The table gains calls on no name and no chain, and the memory changes in rounds and accounts only. -/
theorem Order.aside (o : Order p pend) (h : Aside p.T T') (a b c) :
    Order { p with m := { p.m with trail := a, proved := b, signed := c }, T := T' } pend :=
  o.grow (h.later rfl rfl o.tidy fun _ _ => id) (o.books.aside rfl _ _ _ _ _) rfl fun _ _ => id

/-! ## Runs that stay or close -/

/-- The runs of a party stay or close, in public memory and in the ideal engine alike. -/
structure Shrinks (l l' : List (Option X.G.Sight)) (k k' : List (Run X.Γ)) : Prop where
  left : l'.length = l.length
  right : k'.length = k.length
  each : ∀ n : ℕ, (l'[n]? = l[n]? ∧ k'[n]? = k[n]?) ∨ (l'[n]? = some none ∧ ∃ z, k[n]? = some z ∧ k'[n]? = some { z with live := false })
theorem Shrinks.refl (l : List (Option X.G.Sight)) (k) : Shrinks l l k k := ⟨rfl, rfl, fun _ => .inl ⟨rfl, rfl⟩⟩
theorem Shrinks.back {l l' : List (Option X.G.Sight)} {k k' x'} (h : Shrinks l l' k k') (m : x' ∈ k') :
    ∃ x ∈ k, x.req = x'.req ∧ x.view = x'.view := by
  obtain ⟨n, e⟩ := List.getElem?_of_mem m
  rcases h.each n with ⟨-, b⟩ | ⟨-, z, a, b⟩
  · exact ⟨x', List.mem_of_getElem? (b ▸ e), rfl, rfl⟩
  · rw [e] at b; cases b; exact ⟨z, List.mem_of_getElem? a, rfl, rfl⟩
theorem Shrinks.hasSent {l l' : List (Option X.G.Sight)} (h : Shrinks l l' (st.party j).runs (st'.party j).runs) {r w}
    (k : HasSent st' j r w) : HasSent st j r w :=
  let ⟨_, m, e⟩ := k; let ⟨x, a, b, d⟩ := h.back m; ⟨x, a, b.trans e.1, d ▸ e.2⟩
/-- A step in which tasks stay or close keeps the order. -/
theorem Order.calm (o : Order p none) (s : Mute p p')
    (runs : ∀ i, Shrinks (p.m.tasks false i) (p'.m.tasks false i) (p.st.party i).runs (p'.st.party i).runs)
    (audits : ∀ i (n : ℕ) u, (p'.m.tasks true i)[n]? = some (some u) → (p.m.tasks true i)[n]? = some (some u))
    (ended : ∀ j, ∀ z ∈ p'.m.ended j, z ∈ p.m.ended j) : Order p' none := by
  refine o.move s (fun i => by rw [(runs i).left, (runs i).right, o.length]) (fun j r ⟨x, h, e⟩ => ?_) (fun i n h _ => ?_)
    (fun au i n u h => ?_) (fun j z h => .inl (ended j z h)) nofun
  · exact let ⟨x', a, b, _⟩ := (runs j).back h; .inl ⟨x', a, b.trans e⟩
  · rcases (runs i).each n with ⟨a, b⟩ | ⟨-, z, -, b⟩
    exacts [b ▸ o.shut i n (a ▸ h) fun _ => .inl nofun, ⟨_, b, rfl⟩]
  · cases au
    · rcases (runs i).each n with ⟨a, b⟩ | ⟨a, -⟩
      exacts [⟨a ▸ h, fun _ => ⟨nofun, fun _ => b⟩⟩, by simp [h] at a]
    · exact ⟨audits i n u h, fun _ => ⟨nofun, nofun⟩⟩
end ExactSeeds.Robust.Proof.Setup

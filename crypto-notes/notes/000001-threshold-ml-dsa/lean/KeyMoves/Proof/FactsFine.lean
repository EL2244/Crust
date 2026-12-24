import KeyMoves.Proof.FactsGrow

/-! # What each form of a run holds -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s s' : State T} {tr : List (State T)} {p q n m : ℕ} {r r' : Run T} {x : Act T}

/-- What the invitation gave. -/
structure Run.Fine (D : Design T) (p n : ℕ) (r : Run T) : Prop where
  named : D.named p = false
  line : (r.invite.side r.me.new).line r.me.index = some (p, p)
  home : ((r.invite.side r.me.new).setting, (r.invite.side r.me.new).epoch) = D.home p
  (me : r.me ∈ r.invite.invited) (sides : ∀ b, (r.invite.side b).Admissible D)
  lines : ∀ l ∈ r.invite.invited, ((r.invite.side l.new).line l.index).isSome
  outs : ∀ l, (r.out l).isSome ↔ l ∈ r.invite.peers r.me
  out : ∀ l a, r.out l = some a → a.src = r.me ∧ a.dst = l ∧ a.ek = a.ct.target ∧ (∃ x ∈ (r.invite.side l.new).line l.index, a.ct.target = x.1) ∧
    (∃ c, a.ct.secret = .kept p (r.invite.side l.new) l.index c) ∧ (a.half, a.tagKey) = halves D a.ct.secret r.invite (p, n) r.me l a.ct
  list : 1 ≤ r.step → (r.list.map Prod.fst).Nodup ∧ (∀ y ∈ r.list, y.1 ∈ r.invite.invited) ∧ (r.me, (p, n)) ∈ r.list
  task : 2 ≤ r.step → ∃ t, r.task = some t ∧ r.rid = D.H (.rid t (D.H (.heard r.invite r.list))) ∧ r.me ∈ r.cast ∧
    (∀ l ∈ r.cast, l ∈ r.list.map Prod.fst ∧ (l ∈ r.invite.peers r.me → (r.got l).isSome)) ∧ match r.invite, t with
    | .setup K kind _, .setup K' kind' L => K' = K ∧ kind' = kind ∧ (D.forest K kind L).Fits D L K kind ∧ r.th = r.rid ∧ r.step ≤ 4
    | .rows old _ _ new .., .rows S S' _ profile => profile = (D.home p).1.profile ∧ old.threshold ≤ #S ∧ new.threshold ≤ #S'
    | _, _ => False
  early : r.step < 2 → r.task = none
  got : ∀ l b, r.got l = some b → 1 ≤ r.step ∧ l ∈ r.invite.peers r.me ∧ l ∉ r.disputed ∧ b.src = l ∧ b.dst = r.me ∧ b.ek = p ∧
    ∃ nc, (l, nc) ∈ r.list ∧ (b.half, b.tagKey) = halves D (b.ct.open p) r.invite nc l r.me b.ct
  gets : 1 ≤ r.step → ∀ l ∈ r.list.map Prod.fst, l ∈ r.invite.peers r.me → l ∉ r.disputed → (r.got l).isSome
  closed : 2 ≤ r.step → ∀ l ∈ r.cast, l ∉ r.disputed ∧ (r.invite.side l.new, l.index) ∉ r.opened
  old : r.step = 3 ∨ 8 ≤ r.step → r.me.new = false
  high : r.step ≤ 10

theorem Run.Fine.good (f : r.Fine D p n) : r.Good D r.me := by
  simp only [Run.Good, Com.bad, mem_filter, f.line, Option.mem_def, Option.some.injEq, exists_eq_left', f.named]; simp
theorem Run.Fine.setup_old (f : r.Fine D p n) {K kind I} (e : r.invite = .setup K kind I) : r.me.new = false := by
  have := f.me; rw [e, Invite.invited, mem_roles] at this
  cases h : r.me.new
  · rfl
  · simp [h] at this
theorem Run.Fine.cast_invited (f : r.Fine D p n) (h2 : 2 ≤ r.step) {l} (h : l ∈ r.cast) : l ∈ r.invite.invited := by
  obtain ⟨t, -, -, -, a, -⟩ := f.task h2
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (a l h).1
  exact (f.list (by omega)).2.1 y hy
theorem Run.Fine.setup_step (f : r.Fine D p n) {K kind I} (e : r.invite = .setup K kind I) : r.step ≤ 4 := by
  by_contra h
  obtain ⟨t, -, -, -, -, a⟩ := f.task (by omega)
  cases t <;> simp only [e] at a; omega
theorem Run.Fine.rows (f : r.Fine D p n) (h : 5 ≤ r.step) : ∃ old new, r.Rows old new := by
  rcases e : r.invite with _ | _
  · have := f.setup_step e; omega
  · exact ⟨_, _, _, _, _, _, e⟩
/-- The line toward which a leaf went is a line of its committee. -/
theorem Run.Fine.mem_all (f : r.Fine D p n) {l a} (e : r.out l = some a) : l.index ∈ (r.invite.side l.new).all := by
  obtain ⟨-, -, -, ⟨x, hx, -⟩, -⟩ := f.out l a e; exact Com.mem_all_of_line hx

theorem State.Starts.fine (b : s.Starts D p r) (c : D.named p = false ∧ (r.invite.side r.me.new).line r.me.index = some (p, p) ∧
    ((r.invite.side r.me.new).setting, (r.invite.side r.me.new).epoch) = D.home p) : r.Fine D p (s.place p).count := by
  have st : r.step = 0 := by rw [b.run]; rfl
  have out : ∀ l, r.out l = if l ∈ r.invite.peers r.me then some ((s.place p).leaf D p r.invite r.me l) else none := fun l => by
    conv_lhs => rw [b.run]
    rfl
  refine ⟨c.1, c.2.1, c.2.2, b.me, b.sides, b.lines, fun l => (by rw [out]; split <;> simp [*]), fun l a e => ?_, by omega, by omega,
    fun _ => (by rw [b.run]; rfl), fun l a e => (by rw [b.run] at e; cases e), by omega, by omega, by omega, by omega⟩
  rw [out] at e; split at e <;> cases e
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (b.lines l (mem_peers.1 ‹_›).1)
  exact ⟨rfl, rfl, rfl, ⟨y, hy, by simp [Local.leaf, Local.toward, hy]⟩, ⟨_, rfl⟩, rfl⟩
theorem Run.Fine.later (f : r.Fine D p n) (g : r.Grows r') (h2 : 2 ≤ r.step) (le : r.step ≤ r'.step)
    (setup : ∀ K kind I, r.invite = .setup K kind I → r'.th = r.th ∧ r'.step ≤ 4) (old : r'.step = 3 ∨ 8 ≤ r'.step → r.me.new = false)
    (high : r'.step ≤ 10) : r'.Fine D p n := by
  obtain ⟨a1, a2, a3, -, a4, a5, -, -, -, -, -, -, -, a6⟩ := g
  obtain ⟨b1, b2, b3⟩ := a4 (by omega); obtain ⟨b4, b5⟩ := a5 h2; replace a6 := a6 h2
  clear a4 a5
  obtain ⟨invite, me, out, got, point, rid, th, step, list, disputed, opened, task, _⟩ := r'
  dsimp only at a1 a2 a3 b1 b2 b3 b4 b5 a6 le setup old high
  subst a1 a2 a3 b1 b2 b3 b4 b5 a6
  refine { f with
    list := fun _ => f.list (by omega), task := fun _ => ?_, early := fun h => by dsimp only at h; omega, old, high
    got := fun l b e => ⟨by dsimp only; omega, (f.got l b e).2⟩, gets := fun _ => f.gets (by omega), closed := fun _ => f.closed h2 }
  obtain ⟨t, a, b, c, d, e⟩ := f.task h2
  refine ⟨t, a, b, c, d, ?_⟩
  rcases i : r.invite with _ | _ <;> cases t <;> simp only [i] at e ⊢ <;> first | exact e | skip
  exact ⟨e.1, e.2.1, e.2.2.1, (setup _ _ _ i).1.trans e.2.2.2.1, (setup _ _ _ i).2⟩
theorem Run.Next.fine (b : r.Next D s p n x r') (f : r.Fine D p n) (gen : ∀ G ∈ (s.place p).gen, G.profile = (D.home p).1.profile) : r'.Fine D p n := by
  by_cases h2 : 2 ≤ r.step
  · refine f.later b.grows.2.1 h2 b.grows.1 (fun K kind I e => ?_) (fun e => ?_) ?_
    · cases b <;> first | omega | exact (Run.Rows.not_setup ‹_› e).elim | simp
    · cases b <;> first | omega | assumption | exact f.setup_old ‹_› | exact f.old (by omega) | (dsimp only at e; omega)
    · cases b <;> first | omega | simp
  cases b <;> try omega
  case hear list leaf step nodup invited me leaves =>
    refine { f with
      list := fun _ => ⟨nodup, invited, me⟩, task := fun h => by simp at h, early := fun _ => f.early (by omega), old := fun h => by simp at h
      high := by simp, got := fun l b e => ?_, gets := fun _ l a b c => ?_, closed := fun h => by simp at h }
    · dsimp only [Run.gets] at e ⊢
      split at e <;> cases e
      rename_i e
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 e.1
      have hy' := List.mem_filter.1 hy
      have hp : y.1 ∈ r.invite.peers r.me := by simpa using hy'.2
      obtain ⟨c1, c2, c3, -⟩ := leaves y hy'.1 hp
      refine ⟨le_rfl, hp, e.2, c1, c2, c3, y.2, hy'.1, ?_⟩
      by_contra c
      exact e.2 (List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, by simpa using c⟩, rfl⟩)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 a
      dsimp only [Run.gets]
      rw [if_pos ⟨List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, by simpa using b⟩, rfl⟩, c⟩]; rfl
  case openCoins => exact { f with closed := fun h => (h2 h).elim }
  case takeTask t rid step takes me cast name =>
    refine { f with
      list := fun _ => f.list (by omega), task := fun _ => ⟨t, rfl, name, me, fun l hl => ⟨(cast l hl).1, fun c => ?_⟩, ?_⟩, early := fun h => by simp at h
      old := fun h => by simp at h, high := by simp, got := fun l b e => ⟨by simp, (f.got l b e).2⟩, gets := fun _ => f.gets (by omega)
      closed := fun _ l hl => (cast l hl).2 }
    · exact f.gets (by omega) l (cast l hl).1 c (cast l hl).2.1
    · unfold Invite.Takes at takes
      rcases i : r.invite with _ | _ <;> cases t <;> simp only [i] at takes ⊢
      · exact ⟨takes.1, takes.2.1, takes.2.2, trivial, by omega⟩
      · obtain ⟨G, a, -, b, c⟩ := takes; exact ⟨b ▸ gen G a, c⟩
theorem Trace.fine (h : Trace D C k tr) (a : Was tr p n r) : r.Fine D p n :=
  h.run_ind (fun _ _ _ _ _ i b c _ => by
      obtain ⟨a, e, f, -⟩ := h.seat_ok i.old b.sits.seat; rw [c]; exact b.fine ⟨a, e, f⟩)
    (fun _ _ _ _ _ _ i _ b _ f => b.fine f fun _ e => (h.gen_ok i.old e).2.1) a

/-- The key in the task of a resharing is that of the place's genesis, and an old party loaded the point of its source. -/
theorem Trace.run_key (h : Trace D C k (st :: tr)) (a : Was (st :: tr) p n r) {S S' g P} (e : r.task = some (.rows S S' g P)) :
    ∃ G ∈ (st.place p).gen, G.key = g := by
  refine h.run_ind (P := fun r => r.task = some (.rows S S' g P) → ∃ G ∈ (st.place p).gen, G.key = g) (fun _ _ _ _ r _ b _ _ e => ?_)
    (fun _ _ _ _ r r' i _ b _ ih e => ?_) a e
  · rw [b.run] at e; cases e
  · cases b <;> first | exact ih e | skip
    rename_i takes _ _ _ _
    cases e; unfold Invite.Takes at takes
    rcases j : r.invite with _ | _ <;> simp only [j] at takes
    obtain ⟨G, a, b, -⟩ := takes
    exact ⟨G, (h.before i.old).gen _ _ a, b⟩
theorem Trace.run_point (h : Trace D C k tr) (a : Was tr p n r) {old S R new S' ticket} (e : r.invite = .rows old S R new S' ticket) (ho : r.me.new = false) :
    ∃ s ∈ tr, ∃ row ∈ (s.place p).rows.lookup R, row.point = r.point ∧ (s.place p).gen.isSome := by
  refine h.run_ind (P := fun r => r.invite = .rows old S R new S' ticket → r.me.new = false →
    ∃ s ∈ tr, ∃ row ∈ (s.place p).rows.lookup R, row.point = r.point ∧ (s.place p).gen.isSome) (fun s₀ _ _ _ r i b _ _ e ho => ?_)
    (fun _ _ _ _ r r' i _ b _ ih e ho => ?_) a e ho
  · have := b.loads
    simp only [Local.Loads, e, ho] at this
    obtain ⟨c, row, d, f⟩ := this
    exact ⟨s₀, i.old, row, d, f, c⟩
  · have g := b.grows.2.1
    rw [g.point]; exact ih (g.invite ▸ e) (g.me ▸ ho)

end KeyMoves

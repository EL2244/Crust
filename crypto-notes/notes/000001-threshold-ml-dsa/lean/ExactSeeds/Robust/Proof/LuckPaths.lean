import ExactSeeds.Robust.Proof.LuckDefs
import ExactSeeds.Robust.Proof.Facts
import ExactSeeds.Robust.Proof.Sums
/-! What a path reads under a choice of digests. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Luck
open Classical Finset Function Common Engine Relation
open Protocol (partsOf)
open SlotRuns.Proof (Lot lotOf)
open scoped ENNReal
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {T T₀ : X.Tb}

variable {σ : ℕ → Option X.G.Dg} {D : X.G.Dg → Lot} {r : Request X.Γ} {b : ℕ} {u v : X.G.Sight} {pl : List X.G.Lay}
  {z : X.Shut} {zs l : List X.Shut} {V V' : X.Vals}
theorem Picks.digest (p : Picks m st σ) (h : m.digest b ≠ none) : σ b = m.digest b := (p b).resolve_right fun ⟨_, _, q⟩ => h q.1
theorem Picks.joined (p : Picks m st σ) (G : Ground m st T) (h : σ b ≠ none) : Joined X.C st b :=
  (p b).elim (fun e => G.joined b (e ▸ h)) fun ⟨_, _, q⟩ => q.2.1
/-- The root of a path reads the digests and requests of the batches that it names. -/
theorem root_congr (n : X.Named m r) (h : ∀ x ∈ r.attempts ++ r.gates, m'.digest x.1 = m.digest x.1 ∧ m'.reqs[x.1]? = m.reqs[x.1]?) :
    X.Named m' r ∧ m'.naming r pl = m.naming r pl ∧ ∀ g, m'.first r pl g = m.first r pl g := by
  have tag (x) (hx : x ∈ r.attempts ++ r.gates) : m'.tag x = m.tag x := by simp only [Mem.tag, (h x hx).1]
  refine ⟨⟨n.1, n.2.1, n.2.2.1, fun y hy => ⟨(n.2.2.2.1 y hy).1, (h y hy).1 ▸ (n.2.2.2.1 y hy).2⟩, fun y hy => ?_⟩, ?_, fun g => ?_⟩
  · rw [(h y (List.mem_append_left _ hy)).2]; exact n.2.2.2.2 y hy
  · unfold Mem.naming
    rw [List.map_congr_left fun x hx => tag x (List.mem_append_left _ hx),
      List.map_congr_left fun x hx => tag x (List.mem_append_right _ hx)]
  · unfold Mem.first
    congr 1
    funext a
    rcases e : r.attempts[a]? with _ | x
    · rfl
    · have hx := List.mem_append_left r.gates (List.mem_of_getElem? e)
      simp only [Option.bind_some, Option.map_some, tag x hx, (h x hx).2]
theorem run_congr (w : X.InRun m T u) (h : ∀ r pl, X.Named m r → T (.name (m.naming r pl)) ≠ none →
    ∀ x ∈ r.attempts ++ r.gates, m'.digest x.1 = m.digest x.1 ∧ m'.reqs[x.1]? = m.reqs[x.1]?) : X.InRun m' T u := by
  obtain ⟨r, pl, g, n, c, w⟩ := w
  obtain ⟨n', e1, e2⟩ := root_congr (m' := m') (pl := pl) n (h r pl n (by simp [c]))
  exact ⟨r, pl, g, n', e1 ▸ c, (e2 g).symm ▸ w⟩
theorem due_congr (d : X.Due m T l) (run : ∀ u, X.InRun m T u → X.InRun m' T u) : X.Due m' T l :=
  ⟨d.1, fun z hz => (d.2 z hz).imp fun u h => ⟨run u h.1, h.2⟩⟩
theorem leads_congr (w : X.Leads m T u) (run : ∀ u, X.InRun m T u → X.InRun m' T u) : X.Leads m' T u :=
  w.imp (run u) fun ⟨z, zs, g, d, c⟩ => ⟨z, zs, g, due_congr d run, c⟩

/-- The names that a view of a run holds come from its request. -/
theorem run_names (w : X.InRun m T u) : ∃ r pl, u.key = .inl r ∧ X.Named m r ∧ T (.name (m.naming r pl)) ≠ none ∧
    ∀ a x, r.attempts[a]? = some x →
      (u.seen a).name = x ∧ ((u.seen a).kept, (u.seen a).fresh) = partsAt m x ∧ (u.seen a).tag = m.tag x := by
  obtain ⟨r, pl, g, n, c, w⟩ := w
  refine ⟨r, pl, (after_key (path_after w)).1, n, by simp [c], fun a x e => ?_⟩
  obtain ⟨e1, e2, e3, e4, -⟩ := after_names (path_after w) a
  rw [e1, e2, e3, e4]
  simp only [Mem.first, e, Option.getD_some, Option.bind_some, Option.map_some, partsAt, and_self]
theorem run_step (w : X.InRun m T u) (s : X.Steps T u v) : X.InRun m T v :=
  let ⟨r, pl, g, n, c, w⟩ := w; ⟨r, pl, g, n, c, w.tail s⟩
/-- So do those of an entry that a round leaves. -/
theorem run_closes (w : X.InRun m T u) (c : X.Closes T u z) : u.key = .inl z.1.req ∧ ∃ pl, X.Named m z.1.req ∧
    T (.name (m.naming z.1.req pl)) ≠ none ∧ z.1.req.attempts[z.1.a]? = some z.2.2.name ∧
      (z.2.2.kept, z.2.2.fresh) = partsAt m z.2.2.name ∧ z.2.2.tag = m.tag z.2.2.name := by
  obtain ⟨e, y, t, c, r, a, k, la, -, -, rfl⟩ := c
  obtain ⟨r', pl, k', n, c', s⟩ := run_names (run_step w ⟨e, y, t, c, rfl⟩)
  obtain rfl : r' = r := Sum.inl.inj (k'.symm.trans ((after_key (.single ⟨e, y, t, rfl⟩)).1.trans k))
  obtain ⟨e1, e2, e3⟩ := s a _ (List.getElem?_eq_getElem la)
  exact ⟨k, pl, n, c', by rw [e1]; exact List.getElem?_eq_getElem la, by rw [e1]; exact e2, by rw [e1]; exact e3⟩
variable (m T u) in
/-- Each attempt of the view is an attempt of a name that the table holds. -/
def Sourced : Prop := ∀ a < u.count, ∃ r pl, X.Named m r ∧ T (.name (m.naming r pl)) ≠ none ∧ (u.seen a).name ∈ r.attempts ∧
  ((u.seen a).kept, (u.seen a).fresh) = partsAt m (u.seen a).name ∧ (u.seen a).tag = m.tag (u.seen a).name ∧ gates u a = r.gates
theorem Sourced.after (s : Sourced m T u) (w : X.After u v) : Sourced m T v := by
  intro a l
  obtain ⟨k, -, -, -, -, c⟩ := after_key w
  obtain ⟨e1, e2, e3, e4, -⟩ := after_names w a
  simp only [gates, k, e1, e2, e3, e4]
  exact s a (c ▸ l)
theorem run_sourced (w : X.InRun m T u) : Sourced m T u := by
  obtain ⟨r, pl, k, n, c, s⟩ := run_names w
  intro a l
  simp only [Sight.count, k, Sum.elim_inl] at l
  obtain ⟨e1, e2, e3⟩ := s a _ (List.getElem?_eq_getElem l)
  exact ⟨r, pl, n, c, e1 ▸ List.getElem_mem l, e1 ▸ e2, e1 ▸ e3, by simp only [gates, k, Sum.elim_inl]⟩
/-- What the first view of an audit holds at a position. -/
theorem auditing_at {g a} (l : a < (auditing X.t z zs g).count) : ∃ w ∈ z :: zs, ((auditing X.t z zs g).seen a).name = w.2.2.name ∧
    ((auditing X.t z zs g).seen a).kept = w.2.2.kept ∧ ((auditing X.t z zs g).seen a).fresh = w.2.2.fresh ∧
    ((auditing X.t z zs g).seen a).tag = w.2.2.tag ∧ gates (auditing X.t z zs g) a = w.1.req.gates := by
  have l : a < ((z :: zs).map (·.1)).length := l
  rw [List.length_map] at l
  have e : (z :: zs).getD a z = (z :: zs)[a] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l]; rfl
  refine ⟨(z :: zs).getD a z, e ▸ List.getElem_mem l, rfl, rfl, rfl, rfl, ?_⟩
  show ((((z :: zs).map (·.1))[a]?).map (·.req.gates)).getD [] = _
  rw [e, List.getElem?_map, List.getElem?_eq_getElem l]; rfl
theorem due_sourced (d : X.Due m T (z :: zs)) (g) : Sourced m T (auditing X.t z zs g) := by
  intro a l
  obtain ⟨w, hw, e1, e2, e3, e4, e5⟩ := auditing_at l
  obtain ⟨u, lu, c⟩ := d.2 w hw
  obtain ⟨-, pl, n, c, q⟩ := run_closes lu c
  rw [e1, e2, e3, e4, e5]
  exact ⟨_, pl, n, c, List.mem_of_getElem? q.1, q.2.1, q.2.2, rfl⟩
theorem leads_sourced (w : X.Leads m T u) : Sourced m T u :=
  w.elim run_sourced fun ⟨_, _, g, d, _, w⟩ => (due_sourced d g).after (path_after w)
theorem due_first (d : X.Due m T (z :: zs)) (g) : X.First (auditing X.t z zs g) := by
  refine .inr ⟨z, zs, g, rfl, d.1, fun w hw => ?_⟩
  obtain ⟨u, ⟨r, pl, g, n, -, p⟩, e, y, t, -, s⟩ := d.2 w hw
  exact ⟨_, u, e, y, ⟨m, r, pl, n.1, n.2.2.1, rfl⟩, path_after p, t, s⟩
/-- Safety passes to a memory with fewer paths and to values that agree on these. -/
theorem safe_congr (s : X.Safe m' T V') (run : ∀ u, X.InRun m T u → X.InRun m' T u) (al : ∀ u, Sourced m' T u → Alike u V' V) :
    X.Safe m T V := by
  refine ⟨fun u e y l t c w => ?_, fun z zs g d c w => ?_⟩
  · have l' := leads_congr l run
    exact s.1 u e y l' t c ((luck_congr l'.grown t (al u (leads_sourced l'))).2 w)
  · have d' := due_congr d run
    exact s.2 z zs g d' c ((hidden_congr ⟨_, due_first d' g, .refl⟩ (al _ (due_sourced d' g))).2 w)

/-- Two lists of values agree on the batches of `S`. -/
def SameOn (S : ℕ → Prop) (h h' : Held X.ρ) : Prop := ∀ x : Name, S x.1 →
  h.kept x = h'.kept x ∧ h.fresh x = h'.fresh x ∧ h.gate x = h'.gate x ∧ h.parts x = h'.parts x ∧ h.slot x = h'.slot x
/-- A view reads the batches that it names and batches that went on. -/
theorem alike_of (G : Ground m st T₀) (p : Picks m st σ) (s : Sourced (picked m σ) T u) {h' : Held X.ρ} {t t' : X.G.Streams}
    (a : SameOn (fun b => m.digest b ≠ none ∨ ∃ i < u.count, ∃ x ∈ (u.seen i).name :: gates u i, x.1 = b) (merge m st.values σ D) h')
    (k : ∀ i < u.count, t.mask (u.seen i).tag = t'.mask (u.seen i).tag) :
    Alike u ⟨Shares.Wire.value X.A X.s (merge m st.values σ D), t⟩ ⟨Shares.Wire.value X.A X.s h', t'⟩ := by
  intro i l
  obtain ⟨r, -, n, -, hx, e, -⟩ := s i l
  obtain ⟨x, e1⟩ : ∃ x, (u.seen i).name = x := ⟨_, rfl⟩
  rw [e1] at hx e
  have e2 : (u.seen i).kept = (partsAt m x).1 := congrArg Prod.fst e
  have e3 : (u.seen i).fresh = (partsAt m x).2 := congrArg Prod.snd e
  have hσ : σ x.1 ≠ none := (n.2.2.2.1 x (List.mem_append_left _ hx)).2
  obtain ⟨q, hq, lq⟩ := n.2.2.2.2 x hx
  replace hq : m.reqs[x.1]? = some q := hq
  have mem : partsAt m x ∈ q.attempts := by
    simp only [partsAt, hq, Option.bind_some, List.getElem?_eq_getElem lq, Option.getD_some]
    exact List.getElem_mem lq
  have here (y) (hy : y ∈ x :: gates u i) {b} (c : y.1 = b) :
      m.digest b ≠ none ∨ ∃ i < u.count, ∃ x ∈ (u.seen i).name :: gates u i, x.1 = b := .inr ⟨i, l, y, e1 ▸ hy, c⟩
  have part (κ) (y) (hy : y ∈ partsOf q κ) : m.digest y.1 ≠ none ∨ ∃ i < u.count, ∃ x ∈ (u.seen i).name :: gates u i, x.1 = y.1 := by
    by_cases c : y.1 = x.1
    exacts [here x List.mem_cons_self c.symm, .inl (G.carried _ q κ (p.joined G hσ) hq y hy c)]
  have s2 := part .kept _ (List.mem_map_of_mem mem)
  have s3 := part .fresh _ (List.mem_map_of_mem mem)
  have own : (merge m st.values σ D).parts x = partsAt m x := by
    by_cases c : m.digest x.1 = none
    · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hσ
      simp only [merge, source, c, hd, if_true, Option.map_some, Option.getD_some]
    · simp only [merge, source, c, if_false, Option.map_none, Option.getD_none, G.parts x c]
  have all (y : Name) (o : some y.1 = none ∨ ∃ z ∈ (u.seen i).name :: (u.seen i).kept :: (u.seen i).fresh :: gates u i,
      some y.1 = some z.1) : m.digest y.1 ≠ none ∨ ∃ i < u.count, ∃ x ∈ (u.seen i).name :: gates u i, x.1 = y.1 := by
    obtain ⟨z, hz, c⟩ := o.resolve_left (by simp)
    rw [Option.some.inj c]
    simp only [List.mem_cons, e1, e2, e3] at hz
    rcases hz with rfl | rfl | rfl | hz
    exacts [here _ List.mem_cons_self rfl, s2, s3, here _ (List.mem_cons_of_mem _ hz) rfl]
  refine ⟨fun c y ⟨o, top⟩ => ?_, k i l⟩
  cases c <;> cases y
  case two.top y _ _ _ =>
    obtain rfl : y = x := (top y rfl).trans e1
    have a1 := (a y (here y List.mem_cons_self rfl)).2.2.2.1
    simp only [Shares.Wire.value, Held.nonce, ← a1, own, (a _ s2).1, (a _ s3).2.1]
  all_goals first
    | rfl
    | (have := a _ (all _ o); simp only [Shares.Wire.value, this])
end ExactSeeds.Robust.Proof.Setup.Luck

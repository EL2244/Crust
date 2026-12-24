import ExactSeeds.Robust.Proof.ProgressAccountsItems
/-! Progress: an account of a faulty party is not fooled. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open RobustTools (Quad Claim Checks Affine Lies veil)
open SeedEngine (Meets)
open Shares (Rg)
open RobustTools.Proof.Form (affine affine_at)
section Items
variable {X : Setup} {c : Rg} {m : X.Mem} {j : X.G.H} {l : X.G.Items ℕ} {h h' : X.G.Store}
/-- The inner forms lie in a space that holds what the views of the items are made of, and the rows are affine over it. -/
theorem claim_items {M : Submodule (X.G.K c) (X.G.Store → X.G.K c)}
    (s : ∀ y ∈ l c, ∀ z, (m.trail j)[y.1]? = some z → Acc.Atoms M z.u) (has : ∀ y ∈ l c, m.Has X.t j c y) :
    (∀ q ∈ (m.claim X.A X.t j l c).inner, q.All (· ∈ M)) ∧ ∀ q ∈ (m.claim X.A X.t j l c).rows, q.All (· ∈ affine M ℕ) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq
    rcases List.mem_append.1 hy with hy | hy <;>
    · obtain ⟨i, hi, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact (s _ (Acc.mem_listed hi).1 _ (Acc.mem_listed hi).2).inner (List.mem_filter.1 hz).1
  · obtain ⟨⟨n, y, e⟩, hi, rfl⟩ := List.mem_map.1 hq
    obtain ⟨a, b⟩ := Acc.mem_listed hi
    have k := s _ a _ b
    rcases e with _ | e
    · dsimp only [Option.elim]
      rcases q : y.u.check X.t with _ | x
      · exact ⟨nofun, Submodule.zero_mem _⟩
      · simp only [Option.map_some, Option.getD_some]
        exact Acc.Atoms.entryRow (u := y.u) k (by exact fun _ => affine_at _ _) j _ q
    · obtain ⟨z, hz, o⟩ := has _ a
      obtain rfl : y = z := Option.some.inj (b.symm.trans hz)
      dsimp only [Option.elim]
      exact Acc.Atoms.row (u := y.u) k (by exact fun _ => affine_at _ _) j _ e o
/-- Two stores that agree on the views of the items give the statement one value. -/
theorem agree_items (s : ∀ y ∈ l c, ∀ z, (m.trail j)[y.1]? = some z → X.Grown z.u ∧ Agree z.u h h') (has : ∀ y ∈ l c, m.Has X.t j c y) (v) :
    RobustTools.Proof.Form.Agree (G := X.G.accounts.toChecks) (c := c) (m.claim X.A X.t j l c) (h, v) (h', v) := by
  obtain ⟨inner, rows⟩ := claim_items (fun y hy z hz => Acc.atoms_alike (s y hy z hz).1 (s y hy z hz).2 c) has
  have k {φ} (a : φ ∈ affine (Acc.alike h h' c) ℕ) (w) : φ (h, w) = φ (h', w) := by
    obtain ⟨b, hb, f, e⟩ := a
    rw [e, e, show b h = b h' from hb]
  exact ⟨rfl, inner, fun q hq => ⟨fun y hy => ⟨k ((rows q hq).1 y hy).1, k ((rows q hq).1 y hy).2⟩, k (rows q hq).2⟩⟩
/-- A corrupt holder reads known masks of accounts only. -/
theorem cells_corrupt (μ t : X.G.Streams) (q : j ∈ X.C) : cells (μ.mix t) j c = cells t j c := by
  funext z
  rcases z with ⟨i, g, a | a⟩
  · exact congrArg (X.G.emb c) (Acc.point_known _ _ _ _ _ q)
  · exact Acc.point_known _ _ _ _ _ q
theorem cells_acct {t t' : X.G.Streams} (e : t.acct = t'.acct) : cells t j c = cells t' j c := by
  funext z
  rcases z with ⟨i, g, a | a⟩ <;> simp only [cells, e]
theorem roots_steps {T : X.Tb} {g₀} {u v : X.G.Sight} (r : Roots T g₀ u.g) (p : ReflTransGen (X.Steps T) u v) : Roots T g₀ v.g := by
  induction p with
  | refl => exact r
  | tail _ s ih =>
    obtain ⟨e, y, -, ch, rfl⟩ := s
    rw [next_g.1]
    exact ih.chain ch
end Items

variable {Y : Scene} {J : Turn Y} {m m' : Y.X.Mem} {w w' : Desk Y} {u : Y.G.Sight} {j : Y.G.H} {l : Y.G.Items ℕ} {c : Rg}
  {p : Y.G.Sight → (c : Rg) → Option (Y.G.Elem c) → Prop} {st g : Y.G.Dg} {t : Y.G.accounts.Talk} {S : Y.G.accounts.Statement}
variable {g₀ : Y.G.Dg}
theorem inRun_roots (h : Y.X.InRun m Y.T u) (k : u.key = .inl J.r) (d : m.digest J.b = some g₀) : Roots Y.T g₀ u.g := by
  obtain ⟨r, l, g, -, e, p⟩ := h
  obtain rfl : J.r = r := Sum.inl.inj (k.symm.trans (after_key (path_after p)).1)
  refine roots_steps (u := m.first J.r l g) (.name e ?_) p
  simp [Mem.naming, J.attempts, Mem.tag, d]
theorem leads_roots (h : Y.X.Leads m Y.T u) (k : J.Keyed u) (d : m.digest J.b = some g₀) : Roots Y.T g₀ u.g := by
  rcases h with h | ⟨z, zs, g, due, e, p⟩
  · refine inRun_roots h (k.resolve_right fun ⟨s, ks, _⟩ => ?_) d
    obtain ⟨r, l, g, -, -, p⟩ := h
    cases ks.symm.trans (after_key (path_after p)).1
  have key : u.key = .inr ((z :: zs).map (·.1)) := (after_key (path_after p)).1
  obtain ⟨s, ks, rs⟩ := k.resolve_left fun k => by cases k.symm.trans key
  have es : z.1 = s := by
    have := Sum.inr.inj (key.symm.trans ks)
    exact (List.cons.inj this).1
  obtain ⟨u₂, run, e', y', -, ch, r, a, k₂, -, -, -, ez⟩ := due.2 z List.mem_cons_self
  have er : r = J.r := by rw [← rs, ← es, ez]
  have r₁ : Roots Y.T g₀ y'.1 := (inRun_roots run (er ▸ k₂) d).chain ch
  exact roots_steps (u := auditing Y.X.t z zs g) (r₁.audit e (by rw [ez]; rfl)) p
/-- The plan of the attempt agrees with the known store on all that a view of this message reads. -/
theorem plan_agrees (made : J.Made m) (h : Y.X.Leads m Y.T u) (n : u.count = 1) (name : (u.seen 0).name = (J.b, 0)) (k : J.Keyed u)
    {s s' : Y.G.Store} (d : m.digest J.b = some g₀)
    (wire : ∀ c x, (∀ b ∈ Shares.Wire.batch c x, b = J.b ∨ b = J.b + 1) → s.wire c x = s'.wire c x)
    (mask : s.mask (g₀, 0) = s'.mask (g₀, 0)) (blind : ∀ i, s.blind ((g₀, 0), i) = s'.blind ((g₀, 0), i))
    (word : s.word = s'.word) (tally : s.tally = s'.tally) : Agree u s s' := by
  refine ⟨fun a ha => ?_, word, tally⟩
  obtain rfl : a = 0 := by omega
  obtain ⟨-, -, tag, parts⟩ := h.seen ha
  obtain ⟨q, hq, eq⟩ := made
  rw [name] at tag parts
  have tag' : (u.seen 0).tag = (g₀, 0) := by rw [tag]; simp [Mem.tag, d]
  simp only [hq, eq, Option.bind_some, List.getElem?_cons_zero, Option.getD_some, Prod.mk.injEq] at parts
  have gates : Setup.gates u 0 = [(J.b + 1, 0)] := by
    rcases k with k | ⟨s, k, e⟩
    · simp only [Setup.gates, k, Sum.elim_inl, J.gates]
    · simp only [Setup.gates, k, Sum.elim_inr, List.getElem?_cons_zero, Option.map_some, Option.getD_some, e, J.gates]
  refine ⟨fun c x r => wire c x fun b hb => ?_, tag' ▸ mask, tag' ▸ blind⟩
  obtain e | ⟨y, hy, e⟩ := r.1
  · rw [e] at hb; cases hb
  rw [e] at hb
  obtain rfl : y.1 = b := Option.some.inj hb
  rw [name, parts.1, parts.2, gates] at hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> simp
/-- If the form of the summary is zero on the store of a corrupt prover, its items are true. -/
theorem unfooled (P : J.Paused m u w) (hj : j ∈ Y.X.C) (k : Current J m j p)
    (e : Y.T (.claim j (fun c => (m.items j p c).filterMap fun y => (m.trail j)[y.1]?.map (·.u.g, y.2)) (m.claim Y.X.A Y.X.t j (m.items j p))) = some st)
    (wk : Walk Y.T st t g) (len : t.length = Checks.depth (m.claim Y.X.A Y.X.t j (m.items j p)) + 2)
    (z : ∀ c, (summary j st (m.claim Y.X.A Y.X.t j (m.items j p)) t).Δ c (w.held j, cells (Y.μ.mix w.m.streams) j c) = 0) :
    ∀ z ∈ m.trail j, ∀ c i, p z.u c i → TrueAt w j z c i := by
  intro s hs c i hp
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hs
  have mem : (n, i) ∈ m.items j p c := mem_items.2 ⟨s, hn, hp⟩
  have has := items_has k
  obtain ⟨pl, hpl, d, plan⟩ := P.planned
  obtain ⟨wire, mask, blind, word, tally⟩ := plan j
  have cur {c y s} (hy : y ∈ m.items j p c) (hs : (m.trail j)[y.1]? = some s) :
      Y.X.Leads m Y.T s.u ∧ s.u.count = 1 ∧ (s.u.seen 0).name = (J.b, 0) ∧ J.Keyed s.u := by
    obtain ⟨s', hs', hp⟩ := mem_items.1 hy
    obtain rfl : s' = s := Option.some.inj (hs'.symm.trans hs)
    have hm := List.mem_of_getElem? hs
    obtain ⟨a, -, b, -⟩ := P.noted.views j _ hm
    exact ⟨a, b, (k _ hm _ _ hp).1, P.noted.keyed j _ hm (k _ hm _ _ hp).1⟩
  have held : w.held j = w.m.store j := Total.store_corrupt _ _ _ _ hj
  have cell (c) : cells (Y.μ.mix w.m.streams) j c = cells Y.known j c := (cells_corrupt _ _ hj).trans (cells_acct P.base.streams.2.2)
  by_contra no
  have fooled : Checks.Fooled (m.claim Y.X.A Y.X.t j (m.items j p)) t (hand Y.known (w.held j) j st (m.claim Y.X.A Y.X.t j (m.items j p))) :=
    ⟨(items_capped P k).1, len, c, fun h => no (rows_true (has c) h _ mem s hn), by have := z c; rw [cell] at this; exact this⟩
  have agree (c) := agree_items (m := m) (j := j) (l := m.items j p) (c := c) (h := pl.2 j) (h' := w.held j) (fun y hy s hs =>
    let ⟨a, b, n, ky⟩ := cur hy hs; ⟨a.grown, held ▸ plan_agrees P.made a b n ky d wire mask blind word tally⟩) (has c)
    (Engine.masks j st (m.claim Y.X.A Y.X.t j (m.items j p)) c (cells Y.known j c))
  have fooled' := (RobustTools.Proof.Form.agree (G := Y.G.accounts.toChecks) (h := hand Y.known (pl.2 j) j st _)
    (h' := hand Y.known (w.held j) j st _) agree t 0).2.2.2.1.2 fooled
  generalize ex : (fun c => (m.items j p c).filterMap fun y => (m.trail j)[y.1]?.map (·.u.g, y.2)) = x at e
  have root (c) (y) (hy : y ∈ x c) : Roots Y.T pl.1 y.1 := by
    rw [← ex] at hy
    obtain ⟨y', hy', ey⟩ := List.mem_filterMap.1 hy
    obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.1 ey
    obtain ⟨a, -, -, ky⟩ := cur hy' hs'
    exact leads_roots a ky d
  have one : (s.u.g, i) ∈ x c := by
    rw [← ex]
    exact List.mem_filterMap.2 ⟨_, mem, by rw [hn]; rfl⟩
  have ne : (x .two).map (·.1) ++ (x .short).map (·.1) ++ (x .long).map (·.1) ≠ [] := by
    intro h
    simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at h
    cases c <;> simp [h] at one
  have hd := List.head_mem ne
  refine Y.calm.sound j x _ st t g _ pl e (List.head?_eq_some_head ne) hpl ?_ wk fooled'
  simp only [List.mem_append, List.mem_map] at hd
  rcases hd with (⟨y, hy, ey⟩ | ⟨y, hy, ey⟩) | ⟨y, hy, ey⟩ <;> exact ey ▸ root _ y hy
end ExactSeeds.Robust.Proof.Progress

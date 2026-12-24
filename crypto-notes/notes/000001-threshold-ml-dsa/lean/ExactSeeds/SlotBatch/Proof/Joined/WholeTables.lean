import ExactSeeds.SlotBatch.Proof.Joined.WholeTablesHost
/-! # From the engine in query form on streams to the engine on tables, under one key -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call real asks hiddenKeys Hash)
open SeedEngine.Keyed (fetch)
open SeedEngine.Keyed.Proof (IsFix Inv entries inv_asks)
open SeedEngine.Keyed.Proof
open Keys (truePoints)
open scoped ENNReal
namespace ToReal

section Tools
variable {Q σ τ α : Type} {R : Q → Type}
theorem couple_quiet {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {o : Q → Bool} {Rel : σ → τ → Prop}
    (steps : ∀ x s t, o x = false → Rel s t → Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (h x s) (h' x t))
    {p : Prog Q R α} (hp : p.Calls o 0) {s : σ} {t : τ} (hs : Rel s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact .pure ⟨rfl, hs⟩
  | draw l k ih =>
    have := (Coupled.refl l).bind (f := fun a => lawWith h (k a) s) (f' := fun a => lawWith h' (k a) t)
      fun a b e => by subst e; exact ih a (hp a) hs
    rwa [one_mul, add_zero] at this
  | ask x k ih =>
    have e : o x = false := by have := hp.1; cases ox : o x <;> simp_all
    have := (steps x s t e hs).bind (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2)
      (Rel₂ := fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (k₂ := 1) (ε₂ := 0) fun r r' e => by
        rw [← e.1]; exact ih r.1 (by simpa using hp.2 r.1) e.2
    rwa [one_mul, add_zero] at this
theorem couple_support {β : Type} {Rel : α → β → Prop} {P : α → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p')
    (hP : ∀ a ∈ p.support, P a) : Coupled (fun a b => P a ∧ Rel a b) 1 0 p p' := fun F F' h1 hF => by
  rw [mean_congr p (g' := fun a => if P a then F a else 0) fun a ha => (if_pos (hP a ha)).symm]
  exact c _ F' (fun a => by split; exacts [h1 a, zero_le_one]) fun a b r => by split; exacts [hF a b ⟨‹_›, r⟩, zero_le]
theorem couple_ro {L L' : Type} {V : L → Type} (f : L' → L) {ν : (l : L) → PMF (V l)} {ν' : (l : L') → PMF (V (f l))} {l : L'}
    {T : Tab V} {T' : Tab fun l => V (f l)} (e : T (f l) = T' l) (e' : ν (f l) = ν' l) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (∀ x, x ≠ f l → r.2 x = T x) ∧ (∀ x, x ≠ l → r'.2 x = T' x) ∧ r.2 (f l) = r'.2 l) 1 0
      (ro ν (f l) T) (ro ν' l T') := by
  cases c : T' l with
  | some v =>
    rw [ro_some ν (e.trans c), ro_some ν' c]
    exact .pure ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, e⟩
  | none =>
    rw [ro_none ν (e.trans c), ro_none ν' c, e']
    exact .map ((Coupled.refl _).mono (fun _ _ r => r ▸ ⟨rfl, fun _ h => update_of_ne h _ _, fun _ h => update_of_ne h _ _,
      (update_self (f l) _ T).trans (update_self l _ T').symm⟩) le_rfl le_rfl)
theorem lazily_hash {E : SeedEngine.Setting} [E.Chosen] (K : E.Keying) (z : E.Hash) (g) (T : Tab (Hash.Ans E)) :
    lazily K (.inl z) (g, T) = (ro (Hash.law E) z T).map fun r => (r.1, g, r.2) := by
  refine (congrArg (PMF.map _) ((lawWith_map _ _ _).trans (congrArg (PMF.map _) (lawWith_call E.oracle.answer z T)))).trans ?_
  rw [PMF.map_comp]; rfl
theorem lazily_read {E : SeedEngine.Setting} [E.Chosen] (K : E.Keying) (u : E.Use) (g) (T : E.oracle.σ) :
    lazily K (.inr u) (g, T) = (ro (fun l => unif (K.Raw l)) u g).map fun r => (r.1, r.2, T) := by
  simp only [lazily, under, SeedEngine.Keyed.mixing, mem_univ, if_true, law_fetch, PMF.map_comp]; rfl
end Tools

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {H : Bytes → Out} {C : Finset G.H} {kid : S.Kid}

/-! ## The world on tables -/

theorem law_real {α : Type} (known : Known kid) (p : Prog (Needs kid) (Needs.Ans kid) α) (w : Side Y kid) (e : (real kid.J.X).σ) :
    lawWith (fillsReal Y C kid known) p (e, w) =
      (lawWith (real kid.J.X).answer (p.serve (needs Y C kid known) w) e).map fun r => (r.1.1, r.2, r.1.2) := by
  rw [lawWith_serve, PMF.map_comp]
  refine (lawWith_abs (h := under (real kid.J.X).answer (needs Y C kid known)) (fun z : Side Y kid × _ => (z.2, z.1)) ?_ p (w, e)).symm
  rintro ((c | z) | ⟨i, u⟩) ⟨⟨T, g⟩, e⟩
  · cases c <;> simp only [under, needs, fillsReal, lawWith_map, lawWith_call, PMF.map_comp] <;> rfl
  · simp only [under, needs, fillsReal, lawWith_map, law_fetch, closed_fetch, PMF.map_comp]; rfl
  · simp only [under, needs, fillsReal]
    split
    · simp only [lawWith_map, law_fetch, closed_fetch, PMF.map_comp]; rfl
    · simp only [lawWith_pure, PMF.pure_map]; rfl
theorem midway_real (cap strong rho s) (D : Prog (Handed (S.J (S.K.expandA rho))) Handed.Ans (Bytes × Sig)) :
    mean (lawWith (hands (midway Y H C cap strong rho s)) D none)
        (fun z => ind ((midway Y H C cap strong rho s).wins z.2 z.1.1 z.1.2)) =
      mean ((real (kidOf S rho s).J.X).law (driven Y H C cap strong rho s D)) ind := by
  let kid := kidOf S rho s
  let back (z : Mind Y kid × (real kid.J.X).σ) : kid.J.State × Plain Y kid × Known kid × (G.H → G.Wires) :=
    (z.1.1, (z.2, z.1.2.1), z.1.2.2)
  let h (c : Handed kid.J) (u : kid.J.State × Plain Y kid × Known kid × (G.H → G.Wires)) :=
    (under (real kid.J.X).answer (drive Y H C rho s) c ((u.1, u.2.1.2, u.2.2), u.2.1.1)).map fun r => (r.1, back r.2)
  refine (lazy_start ((real kid.J.X).start.map fun e => back (Mind.start Y kid, e)) h (fun c u => ?_) D _ ?_).trans ?_
  · unfold hands midway
    refine congrArg (PMF.bind _) (funext fun w => ?_)
    obtain ⟨st, ⟨e, w⟩, k, y⟩ := w
    simp only [h, under, drive, lawWith_map, PMF.map_comp]
    refine (congrArg (PMF.map _) (law_real ..)).trans ?_
    rw [PMF.map_comp]
    obtain ⟨y', (x | x)⟩ := c
    · rfl
    · cases x <;> rfl
  · intro a w hw
    obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
    rfl
  · rw [mean_map, Env.mean_law]
    refine mean_congr _ fun e _ => ?_
    rw [← lawWith_abs (h := under (real kid.J.X).answer (drive Y H C rho s)) back (fun _ _ => rfl), mean_map, driven,
      mean_lawWith_map, mean_lawWith_serve]
    rfl

/-! ## The world in query form -/

/-- No stream is named yet. -/
def Fresh (s : kid.J.E.Real) : Prop := Inv kid.J.X s ∧ s.known = none ∧ s.hid = Classical.arbitrary _
abbrev Asked (Y : S.Keyring) (kid : S.Kid) := Query (Y.batches (S.K.expandA kid.2.1))
structure Level (kn : Option (kid.J.E.Program → kid.J.E.Table)) (fresh : Prop) (w : Tables kid × Raws Y kid) (v : Side Y kid) (q : Asked Y kid) : Prop where
  real : w.1.1 = q.1.1
  table : w.1.2.1 = q.2.2
  tape : w.1.2.2 = v.1
  batches : ∀ u, w.2 (.inl u) = q.2.1 u
  runs : ∀ u, w.2 (.inr u) = v.2 (.inr u)
  named : q.1.2 = kn
  fresh : fresh → Fresh w.1.1
abbrev spare (kid : S.Kid) : kid.J.E.Program → kid.J.E.Table := (Classical.arbitrary (Known kid)).1
theorem level_step {known : Known kid} {kn fresh} (hk : known.1 = kn.getD (spare kid)) (c : Needs kid) (hc : onNeeds isFix c = false)
    {w v q} (L : Level kn fresh w v q) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Level kn fresh r.2.1 r'.2.1 r'.2.2) 1 0
      (under shut (fills Y C kid known) c (w, ()))
      (under (hostQ (Y.batches _) kid.J.X (spare kid)) (needs Y C kid known) c (v, q)) := by
  obtain ⟨⟨s, T, T'⟩, g⟩ := w
  obtain ⟨T'', g₂⟩ := v
  obtain ⟨⟨s', kn'⟩, g₁, T₁⟩ := q
  obtain ⟨rfl, rfl, rfl, hb, hr, rfl, hf⟩ := L
  rcases c with (c | z) | ⟨i, u⟩
  · have hc' : ¬ IsFix c := fun ⟨_, e⟩ => by subst e; cases hc
    simp only [under, fills, needs_step Y C kid known hc', lawWith_map, lawWith_call, hostQ, openQ_step _ _ _ hc', lawWith_serve,
      lawWith_via, PMF.map_comp]
    refine .map ((couple_support (P := fun r : (_ × kid.J.E.Real) × _ => fresh → Fresh r.1.2) (couple_quiet (o := fun _ => false)
      (Rel := fun (a : (((z : kid.J.E.Hash) → Option (Hash.Ans _ z)) × Raws Y kid) × Unit)
        (b : ((u : kid.J.E.Use) → Option ((Y.batches (S.K.expandA kid.2.1)).Raw u)) × kid.J.E.oracle.σ) => a.1.1 = b.2 ∧ (∀ u, a.1.2 (.inl u) = b.1 u) ∧ ∀ u, a.1.2 (.inr u) = g₂ (.inr u))
      ?_ (.none _ _) ⟨rfl, hb, hr⟩) ?_).mono ?_ le_rfl le_rfl)
    · rintro (z | ⟨j, P, u⟩) ⟨⟨T, g⟩, ⟨⟩⟩ ⟨g₁, T₁⟩ - ⟨rfl, hb, hr⟩
      · simp only [routeQ, lawWith_map, lawWith_call, law_fetch, under, PMF.map_comp]
        erw [lazily_hash]
        exact .map ((Coupled.refl _).mono (fun _ _ e => e ▸ ⟨rfl, rfl, hb, hr⟩) le_rfl le_rfl)
      · by_cases v : u.key ∈ hiddenKeys {kid.J.E.plus}
        · have v' : Secret C kid (.inl u) := v
          simp only [routeQ, if_pos v, if_pos v', lawWith_map, law_fetch, lawWith_call, under, PMF.map_comp]
          erw [lazily_read, PMF.map_comp]
          refine .map ((couple_ro (V := Y.Raw kid) Sum.inl (hb u) (unif_irrel _ _ (Y.keying.out' ⟨kid, .inl u⟩) _)).mono ?_ le_rfl le_rfl)
          rintro ⟨a, t⟩ ⟨a', t'⟩ ⟨e₀, e₁, e₂, e₃⟩
          obtain rfl : a = a' := e₀
          refine ⟨rfl, rfl, fun u' => ?_, fun u' => (e₁ (.inr u') nofun).trans (hr u')⟩
          by_cases e : u' = u
          · subst e; exact e₃
          · exact ((e₁ (.inl u') fun h => e (Sum.inl.inj h)).trans (hb u')).trans (e₂ _ e).symm
        · have v' : ¬ Secret C kid (.inl u) := v
          simp only [routeQ, if_neg v, if_neg v', lawWith_pure, PMF.pure_map]
          exact .pure ⟨by rw [hk]; cases u <;> rfl, rfl, hb, hr⟩
    · intro r hr f
      obtain ⟨p, e, l⟩ := before (hf f).1 (hf f).2.1 hc'
      have l₀ : Leaves (fun r => r.2.hid = s.hid ∧ r.2.known = none) (asks kid.J.X c s) := e.symm ▸ Ends.via l _
      have l' := lawWith_leaves l₀ _ r hr
      exact ⟨lawWith_leaves (inv_asks (hf f).1 c) _ r hr, l'.2, l'.1.trans (hf f).2.2⟩
    · rintro r r' ⟨f, e, a, b, d⟩
      exact ⟨congrArg Prod.fst e, congrArg Prod.snd e, a, rfl, b, d, rfl, f⟩
  · simp only [under, fills, needs, lawWith_map, law_fetch, PMF.map_comp]
    exact .map ((Coupled.refl _).mono (fun _ _ e => e ▸ ⟨rfl, rfl, rfl, rfl, hb, hr, rfl, hf⟩) le_rfl le_rfl)
  · simp only [under, fills, needs]
    split
    · simp only [lawWith_map, law_fetch, PMF.map_comp]
      refine .map ((couple_ro (V := Y.Raw kid) id (hr u) rfl).mono ?_ le_rfl le_rfl)
      rintro ⟨a, t⟩ ⟨a', t'⟩ ⟨e₀, e₁, e₂, e₃⟩
      obtain rfl : a = a' := e₀
      refine ⟨rfl, rfl, rfl, rfl, fun u' => (e₁ (.inl u') nofun).trans (hb u'), fun u' => ?_, rfl, hf⟩
      by_cases e : u' = u
      · subst e; exact e₃
      · exact ((e₁ (.inr u') fun h => e (Sum.inr.inj h)).trans (hr u')).trans (e₂ (.inr u') fun h => e (Sum.inr.inj h)).symm
    · simp only [lawWith_pure, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, rfl, hb, hr, rfl, hf⟩

variable {cap strong rho s}
structure Abreast (u : (cell Y H C cap strong rho s).τ) (m : Mind Y (kidOf S rho s)) (q : Asked Y (kidOf S rho s)) : Prop where
  state : u.1.1.1 = m.1
  points : u.2 = m.2.2.2
  known : m.2.2.1 = u.1.2.2.getD (Classical.arbitrary _)
  level : Level (u.1.2.2.map Prod.fst) (m.1.known = none) (u.1.1.2, u.1.2.1) m.2.1 q
  none : m.1.known = none → u.1.2.2 = none
theorem beside_step (c : Handed (S.J (S.K.expandA rho))) {u m q} (B : Abreast (cap := cap) (strong := strong) u m q) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Abreast r.2 r'.2.1 r'.2.2) 1 0 (hands (cell Y H C cap strong rho s) c u)
      (under (hostQ (Y.batches _) (kidOf S rho s).J.X (spare (kidOf S rho s))) (drive Y H C rho s) c (m, q)) := by
  obtain ⟨⟨⟨st, w⟩, g, kn⟩, y⟩ := u
  obtain ⟨st', v, k, y'⟩ := m
  obtain ⟨rfl, rfl, rfl, L, hn⟩ := B
  obtain ⟨y₁, x⟩ := c
  by_cases hx : ∃ t k y, x = .inr (.fix t k y)
  · obtain ⟨t, k, y₂, rfl⟩ := hx
    by_cases f : st.known = none
    · obtain rfl := hn f
      obtain ⟨⟨s₁, kn₁⟩, g₁, T₁⟩ := q
      obtain ⟨s₀, T, T'⟩ := w
      obtain ⟨rfl, rfl, e, hb, hr, rfl, hf⟩ := L
      have fr := hf f
      simp only [hands, cell, Cell.answer, closed_law, under, drive, asking, Setup.hostOn, Setup.host, if_pos f, noted, knownAfter,
        Setup.engine, via_map, via_call, serve_map, serve_call, fills, needs, asks, SeedEngine.Setting.hashOnly,
        SeedEngine.Setting.engine, via_pure, serve_pure, map_pure, lawWith_map, lawWith_call, lawWith_pure, hostQ, openQ, PMF.pure_map]
      refine .pure ⟨rfl, rfl, rfl, rfl, ⟨?_, rfl, e, hb, hr, rfl, nofun⟩, nofun⟩
      dsimp only at fr ⊢
      rw [fr.2.1, fr.2.2]; rfl
    · simp only [hands, cell, Cell.answer, closed_law, under, drive, asking, Setup.hostOn, Setup.host, if_neg f, noted, knownAfter,
        via_pure, serve_pure, map_pure, lawWith_pure, PMF.pure_map]
      exact .pure ⟨rfl, rfl, rfl, rfl, L, hn⟩
  · have hx : ∀ t k y, x ≠ .inr (.fix t k y) := fun t k y e => hx ⟨t, k, y, e⟩
    have e₁ : noted Y (kidOf S rho s) ((st, w), g, kn) x = kn := by
      rcases x with x | x; · rfl
      cases x <;> first | rfl | exact absurd rfl (hx _ _ _)
    have e₂ (k) : knownAfter (kidOf S rho s) st k x = k := by
      rcases x with x | x; · rfl
      cases x <;> first | rfl | exact absurd rfl (hx _ _ _)
    simp only [hands, cell, Cell.answer, closed_law, under, drive, e₁, e₂, lawWith_map, lawWith_serve, PMF.map_comp]
    refine .map ((couple_support (P := fun r : (_ × (kidOf S rho s).J.State) × _ => r.1.2.known = st.known) (couple_quiet
      (Rel := fun (a : (Tables _ × Raws Y _) × Unit) (b : Side Y _ × Asked Y (kidOf S rho s)) =>
        Level (kn.map Prod.fst) (st.known = none) a.1 b.1 b.2)
      (fun c a b hc L => level_step (by cases kn <;> rfl) c hc L) (asking_quiet hx _ _) L)
      (lawWith_leaves (asking_known hx _ _) _)).mono ?_ le_rfl le_rfl)
    rintro ⟨⟨a, st₁⟩, w₁⟩ ⟨⟨_, _⟩, z⟩ ⟨e, ⟨⟩, L⟩
    dsimp only at e
    exact ⟨rfl, rfl, rfl, rfl, e ▸ L, fun h => hn (e ▸ h)⟩
theorem driven_formed {D : Prog (Handed (S.J (S.K.expandA rho))) Handed.Ans (Bytes × Sig)} (h : D.Calls (fun c => loose Y _ c.2) 0) :
    (driven Y H C cap strong rho s D).Calls (unformed (Y.batches _)) 0 := by
  refine ((h.serve (k := 1) (h := drive Y H C rho s) (fun c u => ?_) _).mono le_rfl).map
  obtain ⟨y, x⟩ := c
  by_cases hx : ∃ t k y, x = .inr (.fix t k y)
  · obtain ⟨t, k, y₂, rfl⟩ := hx
    by_cases f : u.1.known = none
    · simp only [drive, asking, Setup.hostOn, Setup.host, if_pos f, knownAfter, Setup.engine, via_map, via_call, serve_map,
        serve_call, needs, Functor.map_map]
      have q : unformed (Y.batches _) (.fix t) = loose Y _ (.inr (.fix t k y₂)) := decide_eq_decide.2 Iff.rfl
      refine Prog.Calls.map ((Prog.Calls.call _).mono ?_)
      rw [q, Nat.one_mul]
    · simp only [drive, asking, Setup.hostOn, Setup.host, if_neg f, via_pure, serve_pure]
      trivial
  · refine (((asking_quiet (fun t k y e => hx ⟨t, k, y, e⟩) _ _).serve (k := 1) (fun c w => ?_) _).mono (Nat.zero_le _)).map
    rcases c with (c | z) | ⟨i, v⟩
    · by_cases hc : IsFix c
      · obtain ⟨t, rfl⟩ := hc; exact (Prog.Calls.call_one _).map
      · rw [needs_step Y C _ _ hc]
        exact (Prog.Calls.call_zero (by cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc) _).map
    · exact (quiet_fetch ..).map
    · exact .ite (quiet_fetch ..).map trivial
end ToReal
open ToReal

theorem toTables : ToTables := by
  intro Γ G S Y H C k δ apart cap strong rho s D n given counted formed O O'
  have c := driven_counts (Y := Y) (H := H) (C := C) (s := s) cap strong counted
  have shaped : (kidOf S rho s).J.X.Shaped := fun x y h => ((given.batches _).programs x y h).2.2.1
  refine le_trans ?_ ((query_le shaped (given.reads.batches _) (spare (kidOf S rho s)) _ (driven_formed formed) c.1 c.2 ind_le_one).trans
    (add_le_add (midway_real cap strong rho s D).ge le_rfl))
  rw [driven, mean_lawWith_map, mean_lawWith_serve]
  have := couple_quiet (o := fun _ => false) (Rel := fun u (z : _ × _) => Abreast (H := H) (C := C) (cap := cap) (strong := strong) u z.1 z.2)
    (fun c u z _ B => beside_step c B) (Prog.Calls.none D 0) (s := O.first) (t := (Mind.start Y _, Query.start _))
    ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => ⟨Inv.first _, rfl, rfl⟩⟩, fun _ => rfl⟩
  refine (this _ _ (fun _ => ind_le_one _) ?_).trans (by rw [one_mul, add_zero])
  rintro ⟨a, u⟩ ⟨_, m, q⟩ ⟨⟨⟩, B⟩
  refine ind_mono fun h => ?_
  unfold ending
  rw [← B.state, ← B.points]
  exact h
end ExactSeeds.SlotBatch.Joined.Proof.Whole

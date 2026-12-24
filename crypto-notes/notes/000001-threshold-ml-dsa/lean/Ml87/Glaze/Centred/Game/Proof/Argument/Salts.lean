import Ml87.Glaze.Centred.Game.Proof.Argument.SaltsSteps
-- A copy of `Glaze.Centred.Game.Proof.Argument.Salts` at the constants of ML-DSA-87.
/-! # Part A: a salt is guessed with chance `2⁻¹⁹²` a call -/
noncomputable section
namespace Glaze.Game.Argument.Salted
open Common hiding Vec
open Function Classical
open scoped ENNReal
variable {Γ : Setting} {α : Type} (C : Finset (Party Γ.ρ)) (cap : ℕ) {H : Cells Γ} {n : Noted Γ} {k : Book Γ}
  {m : B32 × Party Γ.ρ → Option Half} {U : Table₃ Γ} {c : ℝ≥0∞}
attribute [local irreducible] fold each HashTree.grow HashTree.climb rowOf through pointAt poly coeffs held work HashTree.path leafValues

theorem salts_commit {β : Type} (id : B32) (i : Party Γ.ρ) {B : Shape} (hB : B.size < 2 ^ 16) (hK : 0 < B.K)
    (g : (Fin B.blocks → Fin 8192 → B24) → (Fin B.size → B24) → PMF β) :
    ((salts Γ).bind fun τ => g (fun b p => τ (leafLab id i B b p)) fun n => τ (entryLab id i B n)) =
      (Common.unif _).bind fun a => (Common.unif _).bind (g a) := ext_mean fun φ => by
  simp only [mean_bind]
  rw [← mean_unif_congr (Equiv.curry (Fin B.blocks) (Fin 8192) B24)]
  refine tape_two (small_finite Γ) (fun x : Fin B.blocks × Fin 8192 => leafLab id i B x.1 x.2) (entryLab id i B) ?_
    (fun _ => leafLab_small id i B ((Nat.le_mul_of_pos_right B.blocks hK).trans_lt hB) ..) (entryLab_small id i B hB)
    fun a t => mean (g (curry a) t) φ
  refine Injective.sumElim ?_ (entryLab_inj id i B) fun _ _ h => Sum.inl_ne_inr (congrArg Prod.snd h)
  rintro ⟨b, p⟩ ⟨b', p'⟩ h
  obtain rfl : b = b' := leafLab_block id i B h
  exact congrArg _ (leafLab_inj id i B b h)
theorem goal_commit {id i B e} (a : n.Allows C cap (.commit id i B e)) :
    Goal H ((n, k, m), U) (fun t => (lawWith (oracle Γ) (arguing n (.commit id i B e) t.1.2) t.2).map
      fun r => (r.1.1, (n.after (.commit id i B e), r.1.2), r.2))
      ((lawWith (oracle Γ) (runOne n (.commit id i B e) (k, m)) U).map fun r => (r.1.1, (n.after (.commit id i B e), r.1.2), r.2)) c := by
  intro G₀ G₁ one le
  have keep := @size_after _ _ _ _ _ a
  obtain ⟨-, new, -, five, hB, -⟩ := a
  have hK : 0 < B.K := by omega
  let P₀ (τ : Lab Γ → B24) (t : St₀ Γ) : PMF (Dig × St₀ Γ) :=
    (lawWith (oracle Γ) (commitWith id i B e (fun b p => τ (leafLab id i B b p)) fun n => τ (entryLab id i B n)) t.2).map
      fun r => (r.1.tree.top, (n.after (.commit id i B e), update t.1.2 (id, i) (some r.1)), r.2)
  have e₀ (t : St₀ Γ) : ((lawWith (oracle Γ) (arguing n (.commit id i B e) t.1.2) t.2).map
      fun r => (r.1.1, (n.after (.commit id i B e), r.1.2), r.2)) = (salts Γ).bind (P₀ · t) := by
    simp only [arguing, lawWith_map, PMF.map_comp, commit_same id i B e _ _ _, lawWith_sample_seq, P₀, ← PMF.map_bind]
    rw [← salts_commit id i hB hK fun a s => lawWith (oracle Γ) (commitWith id i B e a s) t.2]; rfl
  have unseen {σ s₀} (h : Hid H σ s₀ ((n, k, m), U)) (c : Lab Γ) (hc : c.pool = (id, i)) : H c = none :=
    by_contra fun a => new (hc ▸ (h.mine c a).1)
  simp only [e₀, runOne, lawWith_map, lawWith_book, half_same id i B e _ _ _, PMF.map_comp]
  refine (step_draws {c | c.pool = (id, i)} (fun τ σ same => ?_) fun σ s₀ h => unseen h).trans (step_tied (ok := fun _ => True)
    (fun y => hidePool id i B e H y.1) (owed_bound k.table (id, i)) ((le_add_self.trans (owed_insert _ new)).trans le_self_add) ?_ one le)
  · simp only [P₀, fun b p => same (leafLab id i B b p) rfl, fun n => same (entryLab id i B n) rfl]
  rintro σ ⟨⟨n₀, m₀⟩, T⟩ h good
  refine .left ((commit_tied id i B e hB hK (k := k.table) ⟨h.tabs, fun _ _ => rfl⟩ (unseen h)
    fun y c hy hc small => by_contra fun a => good ⟨y, c, hy, hc, small, a⟩).mono ?_)
  rintro ⟨_, T'⟩ ⟨⟨bl, l, tree⟩, k', U'⟩ ⟨rfl, t⟩
  have en := fold_update (entryLab_inj id i B) (fun n => some (entryCell (id, i, n / B.K) (n % B.K)
    (entryOf B e (lift B 0 bl) n) (l n))) (hideBlocks id i B bl H)
  have lf := hideBlocks_apply id i B bl H
  have off (c : Lab Γ) (h₁ : ∀ n, c ≠ entryLab id i B n) (h₂ : ∀ b p, c ≠ leafLab id i B b p) : hidePool id i B e H (bl, l, tree) c = H c :=
    (en.2 c h₁).trans (lf.2 c h₂)
  refine ⟨rfl, ⟨rfl, t.1, fun c hc => ?_, fun id' i' => ?_, fun x y hy => ?_⟩, trivial,
    ((add_le_add_left (owed_le fun y c s hy _ => t.2 y (by simp [hy])) _).trans (owed_insert _ new)).trans le_self_add⟩
  · by_cases h₁ : ∃ n, c = entryLab id i B n
    · obtain ⟨n, rfl⟩ := h₁; exact ⟨.inl rfl, entryLab_small id i B hB n⟩
    by_cases h₂ : ∃ b p, c = leafLab id i B b p
    · obtain ⟨b, p, rfl⟩ := h₂; exact ⟨.inl rfl, leafLab_small id i B ((Nat.le_mul_of_pos_right B.blocks hK).trans_lt hB) ..⟩
    rw [off c (fun n a => h₁ ⟨n, a⟩) fun b p a => h₂ ⟨b, p, a⟩] at hc
    exact ⟨.inr (h.mine c hc).1, (h.mine c hc).2⟩
  swap
  · by_cases same : x = (id, i)
    · subst same
      simp only [comp, update_self, Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact update_self ..
    · exact keep (h.sized x y ((update_of_ne same ..).symm.trans hy))
  by_cases same : (id', i') = (id, i)
  · cases same
    simp only [comp, update_self]
    refine .some ⟨rfl, rfl, rfl, fun b hb => ?_, fun b z _ hz => ?_⟩
    · by_cases lt : b < B.blocks <;> simp_all [madeOf, halfOf]
    by_cases lt : b < B.blocks
    · obtain rfl : bl ⟨b, lt⟩ = z := by simpa [halfOf, lt] using hz
      refine ⟨dif_pos lt, fun p => (en.2 _ fun _ h => Sum.inl_ne_inr (congrArg Prod.snd h)).trans (lf.1 ⟨b, lt⟩ p), ?_⟩
      rintro j lt' rfl
      have : entryOf B e (lift B 0 bl) j = fun c => (e j).entries c - held (bl ⟨_, lt⟩).1.col c := by
        unfold entryOf; rw [dif_pos (show j / B.K < B.blocks from lt)]; rfl
      refine ⟨(dif_pos lt').trans (congrArg (·, _) this), (en.1 ⟨j, lt'⟩).trans ?_⟩
      simp only [this, halfOf]; rw [dif_pos (show j < B.size from lt')]
    · simp [halfOf, lt] at hz
  · simp only [comp, update_of_ne same]
    exact rel_mono (h.pools id' i') fun _ _ p => p.change le_rfl fun b y _ _ =>
      ⟨off _ (fun _ a => same (congrArg Lab.pool a)) fun _ _ a => same (congrArg Lab.pool a), rfl⟩

theorem rel_none {β γ : Type} {r : β → γ → Prop} {a} (h : Option.Rel r a none) : a = none := by cases h; rfl
theorem rel_some {β γ : Type} {r : β → γ → Prop} {a b} (h : Option.Rel r a (some b)) : ∃ x, a = some x ∧ r x b := by
  cases h; exact ⟨_, rfl, ‹_›⟩
theorem goal_prove {id i s r} (a : n.Allows C cap (.prove id i s r)) :
    Goal H ((n, k, m), U) (fun t => (lawWith (oracle Γ) (arguing n (.prove id i s r) t.1.2) t.2).map
      fun y => (y.1.1, (n.after (.prove id i s r), y.1.2), y.2))
      ((lawWith (oracle Γ) (runOne n (.prove id i s r) (k, m)) U).map fun y => (y.1.1, (n.after (.prove id i s r), y.1.2), y.2)) c := by
  obtain ⟨mem, new, -⟩ := a
  have still : Goal H ((n, k, m), U) _ _ c :=
    goal_still (n' := n.after (.prove id i s r)) (none : Option Opening) rfl (Set.subset_insert ..) fun _ _ h => h
  simp only [runOne, arguing]
  rcases hm : m (id, i) with _ | m₁
  · simp only [Option.elim_none, lawWith_pure, PMF.pure_map]
    refine still.congr fun σ t h => ?_
    have := h.pools id i; simp only [hm] at this
    simp only [rel_none this, Option.elim_none, map_pure, lawWith_pure, PMF.pure_map]
  have kept {σ t} (h : Hid H σ t ((n, k, m), U)) : ∃ m₀, t.1.2 (id, i) = some m₀ ∧ Pool H σ n.proved id i m₀ m₁ := by
    have := h.pools id i; simp only [hm] at this; exact rel_some this
  by_cases size : n.size id = some m₁.B
  swap
  · exact fun G₀ G₁ _ _ => (mean_le _ fun σ _ => most_le fun t h => absurd (h.sized (id, i) _ hm) size).trans zero_le
  rw [size, Option.getD_some] at new
  simp only [Option.elim_some, Half.prove]
  by_cases able : Able m₁.B (m₁.values s.n) s r
  swap
  · simp only [dif_neg able, book, serve_pure, map_pure, lawWith_pure, PMF.pure_map]
    refine still.congr fun σ t h => ?_
    obtain ⟨m₀, e, p⟩ := kept h
    simp only [e, Option.elim_some, Made.prove, p.B, p.values]
    erw [dif_neg able]; simp only [map_pure, lawWith_pure, PMF.pure_map]
  rw [dif_pos able]
  rcases hz : m₁.block (s.n / m₁.B.K) with _ | ⟨z, ds, f⟩
  · simp only [Option.elim_none, book, serve_pure, map_pure, lawWith_pure, PMF.pure_map]
    refine still.congr fun σ t h => ?_
    obtain ⟨m₀, e, p⟩ := kept h
    simp only [e, Option.elim_some, Made.prove, p.B, p.lacks _ hz, Option.elim_none, dite_eq_ite, ite_self, map_pure, lawWith_pure, PMF.pure_map]
  by_cases small : ((id, i, s.n / m₁.B.K), .inr (s.n % m₁.B.K)) ∈ Small Γ
  swap
  · refine fun G₀ G₁ _ _ => (mean_le _ fun σ _ => most_le fun t h => absurd (h.mine _ ?_).2 small).trans zero_le
    obtain ⟨m₀, -, p⟩ := kept h
    simp [((p.block _ _ new hz).2.2 _ able.1 rfl).2]
  intro G₀ G₁ one le
  let b : Name Γ := (id, i, s.n / m₁.B.K)
  let leaf : Opened := fun c => (m₁.values s.n).entries c - held z.col c
  let opening (o : Opened × B24 × Proof) : Option Opening := some ⟨o.1, o.2.1, m₁.tree.path (depth m₁.B) (m₁.B.blocks + s.n), widen f.digest,
    m₁.tree.path (depth m₁.B) (s.n / m₁.B.K), o.2.2⟩
  have := step_opens (ok := fun _ => True) (H := H) (s₁ := ((n, k, m), U)) (e := (gauge Γ).paid ((n, k, m), U) + c)
    (p₀ := fun t => (lawWith (oracle Γ) (arguing n (.prove id i s r) t.1.2) t.2).map
      fun y => (y.1.1, (n.after (.prove id i s r), y.1.2), y.2))
    (ρ := lawWith (oracle Γ) (z.prove f b s.shown leaf ((m₁.values s.n).witness able.2.2.choose)) U)
    (p₁ := fun τ y => (lawWith (pen Γ) (openWith z ds (m₁.leaf s.n) b leaf (s.n % m₁.B.K) y.1 (τ (b, .inr (s.n % m₁.B.K)))
      fun p => τ (b, .inl p)) (k, y.2)).map fun o => (opening o.1, (n.after (.prove id i s r), o.2.1, m), o.2.2))
    (fun y c => if c ∈ shownAt b (s.n % m₁.B.K) y.1 then none else H c) (fun y => shownAt b (s.n % m₁.B.K) y.1)
    (fun y τ σ => by
      rw [Set.piecewise_eq_of_mem _ _ _ (.inl rfl), openWith_congr _ _ _ _ _ fun p hp => Set.piecewise_eq_of_mem _ _ _ (.inr ⟨p, rfl, hp⟩)])
    (fun y c hc => if_pos hc)
    (Mid := fun σ r₀ y => ∃ t, Hid H σ t ((n, k, m), U) ∧ r₀.1 = opening (leaf, σ (b, .inr (s.n % m₁.B.K)),
      withSalts (fun p => σ (b, .inl p)) y.1) ∧ r₀.2.1 = (n.after (.prove id i s r), t.1.2) ∧ Tabs H σ r₀.2.2 (k, y.2))
    (fun σ t h => ?_) (fun σ r₀ y ⟨t, h, e₁, e₂, tabs⟩ => ?_) one le
  · refine this.trans (le_of_eq (congrArg (mean · G₁ + _) ?_))
    rw [Option.elim_some, bind_pure_comp]
    simp only [lawWith_map, lawWith_book, PMF.map_comp]
    rw [halfOpen_law z ds f _ b s.shown _ small]
    simp only [PMF.map_bind]; rfl
  · obtain ⟨m₀, e, p⟩ := kept h
    obtain ⟨blk, -, lf⟩ := p.block _ _ new hz
    simp only [arguing, e, Option.elim_some, Made.prove, p.B, p.values, p.tree]
    erw [dif_pos able]
    simp only [blk, Option.elim_some, (lf _ able.1 rfl).1, resalt_prove, bind_pure_comp, lawWith_map, PMF.map_comp]
    refine .left ((Tied.run (h := oracle Γ) (h' := oracle Γ) (Inv := fun T U => Tabs H σ T (k, U)) (fun y T U o t => ?_)
      (calls_prove ..) h.tabs).mono fun r₀ y c => ⟨t, h, by rw [← c.1]; rfl, rfl, c.2⟩)
    have ch : IsChallenge y := by simpa using o
    have := t.read (z := y) fun c f hc e => not_challenge (e ▸ t.named c f hc _) ch
    rw [pen_challenge ch, ← PMF.map_id (oracle Γ y T)] at this
    exact Tied.mono this.of_map fun _ _ c => ⟨c.1, c.2.1⟩
  · obtain ⟨m₀, -, p⟩ := kept h
    obtain ⟨-, lv, lf⟩ := p.block _ _ new hz
    refine .right ((open_tied z ds _ b leaf y.1 tabs (lf _ able.1 rfl).2 lv).point fun o ⟨e, t', off⟩ =>
      ⟨by rw [e₁, e], ⟨by rw [e₂], t', fun c hc => h.mine c fun a => hc (by simp [a]), fun id' i' => ?_, h.sized⟩, trivial,
        (owed_le (S := n.committedᶜ) fun y c s hy hc => off y c s hy fun a => hc (by rw [Lab.pool, a]; exact mem)).trans le_self_add⟩)
    rw [e₂]
    refine rel_mono (h.pools id' i') fun _ _ p => p.change (Set.subset_insert ..) fun b' y ne _ => ⟨if_neg ?_, rfl⟩
    rintro (a | ⟨_, a, -⟩) <;> exact ne (.inl (by rw [size]; exact congrArg Prod.fst a))

theorem keeps_use (x : Use Γ) :
    (gauge Γ).Keeps (fun _ => True) (28 * 2⁻¹ ^ 192) (host₀ C cap (.inr x)) (host₁ C cap (.inr x)) := by
  rintro ⟨⟨n, k, m⟩, U⟩ G₀ G₁ one le
  refine iSup_le fun H => ?_
  rw [add_assoc]
  refine (?_ : Goal H ((n, k, m), U) _ _ _) G₀ G₁ one le
  rw [host₁, served_use]
  refine Goal.congr (p₀' := fun t => if n.Allows C cap x then (lawWith (oracle Γ) (arguing n x t.1.2) t.2).map
    fun r => (r.1.1, (n.after x, r.1.2), r.2) else .pure (x.refuse, (n, t.1.2), t.2)) ?_ ?_
  swap
  · rintro σ ⟨⟨_, m₀⟩, T⟩ h
    obtain rfl : _ = n := h.noted
    exact served_use ..
  by_cases a : n.Allows C cap x
  swap
  · simp only [if_neg a]; exact goal_still _ rfl le_rfl fun _ _ => id
  simp only [if_pos a]
  cases x with
  | commit => exact goal_commit C cap a
  | accept => simp only [arguing, runOne, lawWith_pure, PMF.pure_map]; exact goal_still _ rfl le_rfl fun _ _ => size_after a
  | prove => exact goal_prove C cap a
  | verify r s o =>
    have := goal_reads (H := H) ((pays_check o r ((n.size r.1).getD 0) s.shown).bind (f := fun ok => pure (decide ok)) (b := 0)
      fun _ => trivial) (n := n) (k := k) (m := m) (U := U)
    simp only [bind_pure_comp, reading, via_map, lawWith_map, PMF.map_comp] at this
    simp only [arguing, runOne, lawWith_map, lawWith_book, PMF.map_comp]
    refine Goal.congr this fun σ t h => ?_
    obtain ⟨⟨_, _⟩, _⟩ := t
    obtain rfl : _ = n := h.noted
    rfl

theorem salts_hold : Salts := by
  intro Γ C cap q m D _ hq hm
  have := (gauge Γ).run (h₀ := host₀ C cap) (h₁ := host₁ C cap)
    (ok := fun | .inl z => fun v : z.Ans => IsChallenge z → v ∈ z.law.support | .inr _ => fun _ => True)
    (c := fun | .inl z => (salted z).isSome.toNat * 2⁻¹ ^ 192 | .inr _ => 28 * 2⁻¹ ^ 192)
    (fun | .inl z => keeps_read C cap z | .inr x => keeps_use C cap x)
    (Costs.of_calls (a := 2⁻¹ ^ 192) (b := 28 * 2⁻¹ ^ 192) (fun
      | .inl z => by dsimp only; cases (salted z).isSome <;> simp
      | .inr _ => by simp) hq hm)
    (({}, {}, fun _ => none), fun _ => none) (fun r => ind r.1) (fun r => ind (r.1 ∧ ¬ r.2.1.2.1.overLeaf)) (fun _ => ind_le_one _)
    fun r _ => le_add_right (iSup_le fun H => mean_le _ fun σ _ => most_le fun _ h => ind_mono fun a => ⟨a, h.tabs.clean⟩)
  have start (σ) : Hid (Γ := Γ) (fun _ => none) σ (({}, fun _ => none), fun _ => none) (({}, {}, fun _ => none), fun _ => none) :=
    ⟨rfl, ⟨id, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ => (ite_self _).symm, fun _ _ h => (nomatch h)⟩,
      fun _ h => absurd rfl h, fun _ _ => .none, fun _ _ h => nomatch h⟩
  replace this := ((le_mean _ fun σ _ => le_most (start σ) _).trans (le_iSup (fun H => mean (salts Γ) fun σ => most H σ _ _) _)).trans this
  unfold zero one chance
  simp only [Env.pr_eq_mean, Env.random, mean_pure, mean_lawWith_map, mean_lawWith_serve]
  refine toReal_le_add_ofReal (mean_ind_ne_top _ _) (by positivity) (this.trans ?_)
  have none : (gauge Γ).paid (({}, {}, fun _ => none), fun _ => none) = 0 := by simp [gauge, owed]
  rw [none, add_zero]
  refine add_le_add le_rfl ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
    div_eq_mul_inv, ENNReal.inv_pow, ← mul_assoc, ← add_mul]
  refine mul_le_mul_left ?_ _
  norm_cast
  unfold argumentCalls; omega

end Glaze.Game.Argument.Salted

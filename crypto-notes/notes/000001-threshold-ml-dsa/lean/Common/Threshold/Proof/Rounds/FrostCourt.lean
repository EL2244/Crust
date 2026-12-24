import Common.Threshold.Proof.Rounds.FrostSession
/-! # The judge of the FROST-shaped signer convicts an honest party only on a guessed token -/
noncomputable section
namespace Common.Threshold.Rounds.Frost
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {g : Hash F G N → F}

/-- The chance of a goal at a fixed hash, as a mean over the set-up and the run. -/
theorem adv_mean {place α} (M : Model (scheme Φ place)) (C : Finset (Fin N)) (win : Goal (scheme Φ place) α) (A : Adversary (scheme Φ place) α) :
    M.adv (.fixed (R := fun _ => F) g) C win A = (mean (fixed (V := fun _ => F) g (scheme Φ place).setup) fun r =>
      mean (fixed (V := fun _ => F) g ((A (r.1, fun i => if i ∈ C then some (r.2.1 i) else none)).serve M.answer (start C r)))
        fun y => fixed (V := fun _ => F) g (win y.1 y.2) True).toReal := by
  rw [Model.adv, Env.Pr_fixed, Model.game, Model.play, fixed_bind, fixed_bind, ← mean_ind_true, mean_bind, mean_bind]
  simp only [mean_ind_true]
theorem mean_token {μ : ℝ} (h : Φ.Spread μ) (x : G × G) : mean Φ.nonces (fun n => ind (Φ.token n = x)) ≤ .ofReal μ := by
  rw [← mean_map Φ.nonces Φ.token fun y => ind (y = x), mean_ind_eq, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ x)]
  exact ENNReal.ofReal_le_ofReal (h x)
theorem Setting.Spread.nonneg {μ : ℝ} (h : Φ.Spread μ) : 0 ≤ μ := ENNReal.toReal_nonneg.trans (h 0)
/-- A result that implies `P` is true with chance at most the indicator of `P`. -/
theorem fixed_le_ind {p : Prog (Hash F G N) (fun _ => F) Prop} {P : Prop} (h : ∀ b ∈ (fixed (V := fun _ => F) g p).support, b → P) :
    fixed (V := fun _ => F) g p True ≤ ind P := by
  by_cases q : P
  · rw [ind_pos q]; exact PMF.coe_le_one _ _
  · rw [fixed_false_of_support _ fun b hb t => q (h b hb t)]; exact zero_le

/-- A token was issued after the request that echoes it. -/
def Lucky : List (Event (scheme Φ)) → Prop
  | [] => False
  | .corrupt _ :: l => Lucky l
  | .step i run _ o _ :: l => (∃ r o' n', .step i (next run) (.inl (.sign r)) o' n' ∈ l ∧ o.2 = r.aux i) ∨ Lucky l
theorem Fine.lucky {pub l} (h : Fine Φ g pub l) {i run₀ x₀ o₀ n₀ r o n} (e₀ : .step i run₀ x₀ o₀ n₀ ∈ l)
    (e : .step i (next run₀) (.inl (.sign r)) o n ∈ l) (a : r.share = Φ.holding pub.1) (b : i ∈ r.signers) (c : o₀.2 = r.aux i)
    (none' : o.1 = none) : Lucky l := by
  induction h with
  | nil => cases e
  | corrupt j _ ih => exact ih (by simpa using e₀) (by simpa using e)
  | step _ _ _ q ih =>
    rcases List.mem_cons.1 e₀ with u | u <;> rcases List.mem_cons.1 e with v | v
    · cases u; injection v with _ v; exact absurd v (next_ne _)
    · cases u; exact .inl ⟨r, o, n, v, c⟩
    · cases v; exact absurd (q r rfl a b _ _ _ _ u rfl c) (by simp [none'])
    · exact .inr (ih u v)
theorem lucky_step {p μ} (hμ : Φ.Spread μ) (M : Model (scheme Φ)) (x : Move (scheme Φ)) {c : Config (scheme Φ)} (h : Regular Φ g p c) :
    mean (fixed (V := fun _ => F) g (M.answer x c)) (fun y => ind (Lucky y.2.log.events)) ≤
      ind (Lucky c.log.events) + x.isStep.toNat * .ofReal μ := by
  cases x with
  | oracle o => simp [Model.answer, Pg.map_eq]
  | corrupt i =>
    simp only [Model.answer, Pg.pure_eq, fixed_ret, mean_pure]
    split_ifs <;> exact le_self_add
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [fixed_answer]
    split_ifs
    · rw [mean_map]
      simp only [Move.isStep, Bool.toNat_true, Nat.cast_one, one_mul, Log.add, Lucky]
      refine (mean_mono _ fun n _ => ind_or_le _ _).trans ?_
      rw [mean_add_const, add_comm]
      gcongr
      by_cases q : ∃ r o' n', .step i (next run) (.inl (.sign r)) o' n' ∈ c.log.events
      · obtain ⟨r, o', n', m⟩ := q
        refine le_trans (mean_mono _ fun n _ => ind_mono ?_) (mean_token hμ (r.aux i))
        rintro ⟨r', _, _, m', e⟩
        cases (h.fine.once m m').1
        exact e
      · exact (mean_le _ fun n _ => (ind_neg fun ⟨r, o', n', m, _⟩ => q ⟨r, o', n', m⟩).le).trans zero_le
    · rw [mean_pure]; exact le_self_add
theorem slander : Slander := by
  intro F G _ _ _ N Φ C A q μ hμ hq
  refine fixedAndRandom_le _ fun g => ?_
  change (model Φ).adv _ _ _ _ ≤ _
  rw [adv_mean]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Nat.cast_nonneg q) hμ.nonneg) (mean_le _ fun r hr => ?_)
  obtain ⟨p, reg⟩ := Regular.start C hr
  rw [fixed_serve]
  have keep := lawWith_inv (h := fun x c => fixed (V := fun _ => F) g ((model Φ).answer x c)) (Inv := Regular Φ g p)
    (fun x c h => h.answer _ x) (A (r.1, fun i => if i ∈ C then some (r.2.1 i) else none)) reg
  refine (mean_mono _ (g' := fun y => ind (Lucky y.2.log.events)) fun y hy => fixed_le_ind fun b hb tb => ?_).trans ?_
  · obtain ⟨⟨t, es⟩, w⟩ := y
    have fine := (keep _ hy).fine
    dsimp only at hb
    rw [mem_support_fixed_bind] at hb
    obtain ⟨v, hv, hb⟩ := hb
    simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
    subst hb
    obtain ⟨⟨X, hX, wrong⟩, -, auth⟩ := tb
    obtain ⟨c, hc, rfl, run, r, ⟨z, x⟩, m, a, b, e⟩ := (convicts_iff hv).1 hX
    have cl : w.log.Clean c := not_not.1 fun q => wrong ⟨by simpa using hc, by simp, c, by simp, q⟩
    obtain ⟨n, ev⟩ := party_iff.1 (auth _ m cl)
    cases z with
    | some z =>
      obtain ⟨r', e₁, -, -, ok⟩ := fine.passes ev rfl
      cases e₁; exact absurd ok e
    | none =>
      obtain ⟨⟨d, x₀, o₀⟩, m₀, rfl, rfl, e₀⟩ := e
      obtain ⟨n₀, ev₀⟩ := party_iff.1 (auth _ m₀ cl)
      exact fine.lucky ev₀ ev a b e₀ rfl
  · have := mean_lawWith_le_calls (h := fun x c => fixed (V := fun _ => F) g ((model Φ).answer x c)) (o := Move.isStep)
      (Ψ := fun c => ind (Lucky c.log.events)) (δ := .ofReal μ) (Inv := fun _ => Regular Φ g p) (c := fun _ => false) (n := 0)
      (fun x c _ _ h => h.answer _ x) (fun x c _ _ h => lucky_step hμ _ x h) (hq (r.1, fun i => if i ∈ C then some (r.2.1 i) else none)).law
      (Prog.Calls.none _ 0).law reg
    refine this.trans (le_of_eq ?_)
    have : ∀ L : List (Fin N), ¬ Lucky (Φ := Φ) (L.map .corrupt) := fun L => by induction L <;> simp_all [Lucky]
    rw [ind_neg (this _), zero_add, ENNReal.ofReal_mul (Nat.cast_nonneg q), ENNReal.ofReal_natCast]

/-- With few corrupt machines and no resharing, a task on the dealt key is safe. -/
theorem safe_of {place rule} {w : Log (scheme Φ place)} {t : Task (types F G N)} {P} (old : t.old = some (Φ.holding w.pub.1, P))
    (new : t.new = none) (C : Finset (Fin N)) (few : #C < Φ.T) (bad : ∀ i, w.Corrupt i → i ∈ C)
    (still : ∀ i run h c a, ¬ w.Started i run (.reshare h c a)) : t.Safe (model Φ place rule) w := by
  have fit : ∀ B : Finset (Fin N), B ⊆ C → (model Φ place rule).tolerates (Φ.holding w.pub.1).com B := fun B h =>
    have := card_le_card h
    ⟨by show #B < Φ.T; omega, by show #B ≤ Φ.T - 1; omega⟩
  refine ⟨fun _ _ e => e, by simp [new], fun x hx => ?_⟩
  obtain rfl : (Φ.holding w.pub.1, P) = x := Option.some.inj (old.symm.trans hx)
  refine ⟨fit _ fun c hc => bad c (not_not.1 fun q => (mem_filter.1 hc).2 (clean_iff.2 q)), ⟨_, rfl, .inl rfl, fun h r => ?_⟩,
    fun i run h c a e => absurd e (still _ _ _ _ _)⟩
  obtain rfl : h = Φ.holding w.pub.1 := by
    cases r with
    | first => rfl
    | next _ a => obtain ⟨a, c, -, i, -, run, e⟩ := a; exact absurd e (still _ _ _ _ _)
  exact fit _ fun c hc => bad c (not_not.1 fun q => (mem_filter.1 hc).2 ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, u, _⟩ => q (e ▸ u)⟩)
/-- With nobody corrupt, exhibits that are steps in the log and make a party guilty are a slander. -/
theorem slanders {place} {c : Config (scheme Φ place)} {es : List (Exhibit (scheme Φ place))} {j} (hT : 0 < Φ.T)
    (clean : ∀ i, ¬ c.log.Corrupt i) (still : ∀ i run h d a, ¬ c.log.Started i run (.reshare h d a))
    (guilty : Guilty g c.log.pub es j) (auth : ∀ e ∈ es, ∃ n, .step e.1 e.2.1.1 e.2.1.2 e.2.2 n ∈ c.log.events) :
    let t : Task (types F G N) := .sign (Φ.holding c.log.pub.1) univ 0
    fixed (V := fun _ => F) g (do
      pure ((∃ X ∈ (← (court Φ place).convicts c.log.pub t es), ¬ t.Names 1 X (¬ c.log.Clean ·)) ∧ t.Safe (model Φ place) c.log ∧
        ∀ e ∈ es, c.log.Clean e.1 → c.log.Party e.1 fun i => ∃ n, .step i e.2.1.1 e.2.1.2 e.2.2 n ∈ c.log.events)) True = 1 := by
  refine fixed_true_of_support _ fun b hb => ?_
  rw [mem_support_fixed_bind] at hb
  obtain ⟨v, hv, hb⟩ := hb
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
  subst hb
  exact ⟨⟨{j}, (convicts_iff hv).2 ⟨j, parties_sign.ge (mem_univ _), rfl, guilty⟩, fun ⟨_, _, i, _, q⟩ => q (clean_iff.2 (clean i))⟩,
    safe_of rfl rfl ∅ hT (fun i q => absurd q (clean i)) still, fun e he _ => party_iff.2 (auth e he)⟩
theorem guessSlanders : GuessSlanders := by
  intro F G _ _ _ N Φ j x hT
  refine (fixedAndRandom_ge _ (ε := 1 - ((Φ.nonces.map Φ.token) x).toReal) fun g => ?_).imp fun E q => by
    rwa [sub_sub_cancel] at q
  rw [sub_sub_cancel]
  change _ ≤ (model Φ).adv _ _ _ _
  rw [adv_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => PMF.coe_le_one _ _) (le_mean _ fun r hr => ?_)
  obtain ⟨p, -, rfl⟩ := setup_support hr
  simp only [guess, exhibit, Pg.serve_bind, Pg.serve_map, Pg.serve_call, fixed_bind, fixed_map, mean_bind, mean_map]
  rw [fixed_answer, if_pos ⟨by simp [Log.Corrupt], trivial, by simp [Log.Started]⟩, mean_map]
  refine le_mean _ fun n _ => ?_
  rw [fixed_answer, if_pos ⟨by simp [Log.Corrupt, Log.add], trivial, by simp [Log.Started, Log.add, (next_ne 0).symm]⟩, mean_map,
    ← mean_ind_eq, mean_map]
  refine mean_mono _ fun n' _ => ?_
  by_cases e : Φ.token n' = x
  · rw [ind_pos e, Pg.serve_pure, fixed_ret, mean_pure, ← fixed_bind]
    refine (slanders (j := j) hT (by simp [Log.Corrupt, Log.add]) (by simp [Log.Started, Log.add])
      ⟨next 0, _, _, List.mem_cons_self, rfl, mem_univ _, ?_⟩ ?_).ge
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, e⟩
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨_, List.mem_cons_self⟩
  · rw [ind_neg e]; exact zero_le
theorem one_sub_le_mean {μ : ℝ} (h : Φ.Spread μ) (x : G × G) : .ofReal (1 - μ) ≤ mean Φ.nonces fun n => ind (¬ Φ.token n = x) := by
  rw [ENNReal.ofReal_sub _ h.nonneg, ENNReal.ofReal_one, tsub_le_iff_left, ← mean_ind_add_not Φ.nonces fun n => Φ.token n = x]
  gcongr
  exact mean_token h x
theorem looseTokensSlander : LooseTokensSlander := by
  intro F G _ _ _ N Φ j μ hμ hT
  refine fixedAndRandom_ge _ fun g => ?_
  change _ ≤ (model Φ fun _ => 0).adv _ _ _ _
  rw [adv_mean]
  refine (ENNReal.ofReal_le_iff_le_toReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => PMF.coe_le_one _ _)).1
    (le_mean _ fun r hr => ?_)
  obtain ⟨p, -, rfl⟩ := setup_support hr
  have n₀ : next 0 = Nat.pair 0 1 := next_pair 0 0
  simp only [hide, exhibit, Pg.serve_bind, Pg.serve_map, Pg.serve_call, fixed_bind, fixed_map, mean_bind, mean_map]
  rw [fixed_answer, if_pos ⟨by simp [Log.Corrupt], trivial, by simp [Log.Started]⟩, mean_map]
  refine le_mean _ fun n _ => ?_
  rw [fixed_answer, if_pos ⟨by simp [Log.Corrupt, Log.add], trivial, by simp [Log.Started, Log.add, Nat.pair]⟩, mean_map]
  refine (one_sub_le_mean hμ (Φ.token n)).trans (mean_mono _ fun n' _ => ?_)
  rw [fixed_answer, if_pos ⟨by simp [Log.Corrupt, Log.add], trivial, by simp [Log.Started, Log.add, n₀, Nat.pair]⟩, mean_map]
  refine le_mean _ fun n'' _ => ?_
  by_cases e : Φ.token n' = Φ.token n
  · rw [ind_neg (not_not.2 e)]; exact zero_le
  · rw [ind_pos e, Pg.serve_pure, fixed_ret, mean_pure, ← fixed_bind]
    refine (slanders (j := j) hT (by simp [Log.Corrupt, Log.add]) (by simp [Log.Started, Log.add])
      ⟨next 0, _, _, List.mem_cons_self, rfl, mem_univ _, ?_⟩ ?_).ge
    · dsimp only [replyOf]
      rw [shareOf_none (d := n') (by simp [stateOf]) fun q => e q.symm]
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, rfl⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨_, List.mem_cons_self⟩
      · obtain rfl := List.mem_singleton.1 he
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
end Common.Threshold.Rounds.Frost

import LowerBounds.Trapdoor.Middle.Proof.Base
/-! # Part (b): the games beside the unbounded attacker -/
noncomputable section
namespace LowerBounds.Trapdoor.Middle
open Classical Function Common
open scoped ENNReal
variable {Γ : Scheme} {X P M Salt : Type} [Fintype Salt] [Nonempty Salt] {V₁ : Arg X} {ρ₁ : Room Γ X V₁.Pf Salt}
  {V₂ : Arg (Mid (V₁.changed ρ₁) P M)} {ρ₂ : Room Γ (Mid (V₁.changed ρ₁) P M) V₂.Pf Unit}
  {S : Layers (V₁.changed ρ₁) (V₂.changed ρ₂)}

/-- Two public keys with secret keys found by search are two honest key pairs. -/
theorem two_secrets {α β : Type} (g₁ : PMF α) (g₂ : PMF β) (G : α × Γ.PK → β × Γ.PK → Γ.SK → Γ.SK → ℝ≥0∞) :
    (ex (g₁.bind fun p => (distr Γ.keygen).map fun k => (p, k.1)) fun p₁ =>
      ex (g₂.bind fun q => (distr Γ.keygen).map fun k => (q, k.1)) fun p₂ =>
        ex (secretOf Γ p₁.2) fun sk₁ => ex (secretOf Γ p₂.2) fun sk₂ => G p₁ p₂ sk₁ sk₂) =
    ex g₁ fun p => ex (distr Γ.keygen) fun k₁ => ex g₂ fun q => ex (distr Γ.keygen) fun k₂ =>
      G (p, k₁.1) (q, k₂.1) k₁.2 k₂.2 := by
  simp only [ex_bind, ex_map]
  refine congrArg (ex g₁) (funext fun p => ?_)
  rw [← ex_secret fun pk sk => ex g₂ fun q => ex (distr Γ.keygen) fun k₂ => G (p, pk) (q, k₂.1) sk k₂.2]
  refine congrArg (ex _) (funext fun k₁ => ?_)
  rw [ex_swap (secretOf Γ k₁.1) g₂]
  refine congrArg (ex _) (funext fun q => ?_)
  rw [ex_swap (distr Γ.keygen) (secretOf Γ k₁.1)]
  exact congrArg (ex _) (funext fun sk₁ => ex_secret fun pk sk => G (p, k₁.1) (q, pk) sk₁ sk)

/-- The search for the keys may be made before the run. -/
theorem lawWith_unbounded {C T σ : Type} {R : C → Type} (D : Reduction S C R T) (h : (x : C) → σ → PMF (R x × σ))
    (p₁ : V₁.Par × Γ.PK) (p₂ : V₂.Par × Γ.PK) (s : σ) : lawWith h (D.play (unbounded S) p₁ p₂) s =
    (secretOf Γ p₁.2).bind fun sk₁ => (secretOf Γ p₂.2).bind fun sk₂ => lawWith h (D.play (keyed S sk₁ sk₂) p₁ p₂) s := by
  have e : ∀ B : S.Attacker, lawWith h (D.play B p₁ p₂) s =
      (lawWith h (D.start p₁ p₂) s).bind fun r => lawWith h (D.rest r.1.2 (B p₁ p₂ r.1.1)) r.2 :=
    fun B => Common.lawWith_bind (D.start p₁ p₂) _ s
  have e2 : ∀ st pp t, lawWith h (D.rest st (unbounded S p₁ p₂ pp)) t = (secretOf Γ p₁.2).bind fun sk₁ =>
      (secretOf Γ p₂.2).bind fun sk₂ => lawWith h (D.rest st (keyed S sk₁ sk₂ p₁ p₂ pp)) t := fun _ _ _ => rfl
  simp only [e, e2]
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind _) (funext fun sk₁ => PMF.bind_comm _ _ _)
theorem ex_unbounded {T : Type} (D : Reduction S Empty (fun _ => Unit) T) (p₁ : V₁.Par × Γ.PK) (p₂ : V₂.Par × Γ.PK)
    (F : T → ℝ≥0∞) : ex (distr (D.play (unbounded S) p₁ p₂)) F =
    ex (secretOf Γ p₁.2) fun sk₁ => ex (secretOf Γ p₂.2) fun sk₂ => ex (distr (D.play (keyed S sk₁ sk₂) p₁ p₂)) F := by
  simp only [distr_fst, ex_map]
  exact (congrArg (ex · _) (lawWith_unbounded D Env.closed.answer p₁ p₂ ())).trans (by simp only [ex_bind])
theorem ex_keyed {T : Type} (D : Reduction S Empty (fun _ => Unit) T) (sk₁ sk₂ : Γ.SK) (p₁ : V₁.Par × Γ.PK)
    (p₂ : V₂.Par × Γ.PK) (F : T → ℝ≥0∞) : ex (distr (D.play (keyed S sk₁ sk₂) p₁ p₂)) F =
    ex (distr (D.start p₁ p₂)) fun a => ex (below S sk₁ p₁ a.1) fun s => ex (signed ρ₂ sk₂ p₁ a.1 s) fun c =>
      ex (distr (D.rest a.2 (S.send p₁ p₂ a.1 c))) F := by
  refine (congrArg (ex · F) (distr_bind' (D.start p₁ p₂) fun a => D.rest a.2 (keyed S sk₁ sk₂ p₁ p₂ a.1))).trans ?_
  rw [ex_bind]
  refine congrArg (ex _) (funext fun a => ?_)
  refine (congrArg (ex · F) (distr_draw' ((below S sk₁ p₁ a.1).bind (signed ρ₂ sk₂ p₁ a.1))
    fun c => D.rest a.2 (S.send p₁ p₂ a.1 c))).trans ?_
  simp only [ex_bind]

theorem one_le_ex_add {α : Type} (p : PMF α) (G : α → ℝ≥0∞) {d : ℝ≥0∞} (h : ∀ a ∈ p.support, 1 ≤ G a + d) :
    1 ≤ ex p G + d := by simpa only [ex_add, ex_const] using ex_le_on p h
theorem ind_mul_le (P : Prop) (p : PMF Prop) : ind P * p True ≤ 1 := mul_le_one' (ind_le_one P) (PMF.coe_le_one _ _)

/-- The inner game. -/
theorem inner_le [Fintype M] (D : Reduction S Empty (fun _ => Unit) (X × V₁.Pf)) (L : X → Prop) :
    innerWin D L (unbounded S) ≤
      V₁.snd L (B₁ D) + Γ.euf Env.closed (B₂ D) + (Fintype.card M + 1) / Fintype.card Salt := by
  have hN : (Fintype.card Salt : ℝ≥0∞) ≠ 0 := by simp
  have hc : ((Fintype.card (Option M) : ℝ≥0∞) / Fintype.card Salt).toReal = (Fintype.card M + 1) / Fintype.card Salt := by
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]; simp
  rw [innerWin, snd_eq, snd_eq, B₂, euf_oneRequest, ← hc,
    ← ENNReal.toReal_add (ex_ne_top _ ENNReal.one_ne_top fun _ => ex_le_one _ fun _ => ind_le_one _)
      (ex_ne_top _ ENNReal.one_ne_top fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ind_mul_le _ _),
    ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ex_ne_top _ ENNReal.one_ne_top fun _ => ex_le_one _ fun _ => ind_le_one _,
      ex_ne_top _ ENNReal.one_ne_top fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ind_mul_le _ _⟩)
      (ENNReal.div_ne_top (by simp) hN)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨ex_ne_top _ ENNReal.one_ne_top fun _ => ex_le_one _ fun _ => ind_le_one _,
      ex_ne_top _ ENNReal.one_ne_top fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ind_mul_le _ _⟩,
    ENNReal.div_ne_top (by simp) hN⟩) ?_
  refine le_of_eq_of_le ((congrArg (ex _) (funext fun p₁ => (ex_bind _ _ _).trans (congrArg (ex _) (funext fun p₂ =>
    ex_unbounded D p₁ p₂ _)))).trans (two_secrets V₁.gen V₂.gen fun p₁ p₂ sk₁ sk₂ =>
      ex (distr (D.play (keyed S sk₁ sk₂) p₁ p₂)) fun t => ind ((V₁.changed ρ₁).accepts p₁ t.1 t.2 ∧ ¬ L t.1))) ?_
  simp only [B₁, ex_bind, ex_map, ex_keyed, below]
  rw [ex_swap (distr Γ.keygen) V₁.gen, ← ex_add, ← ex_const V₁.gen (_ / _), ← ex_add]
  refine ex_mono _ fun p => ?_
  rw [← ex_add, ← ex_const (distr Γ.keygen) (_ / _), ← ex_add]; refine ex_mono _ fun k₁ => ?_
  rw [← ex_add, ← ex_const V₂.gen (_ / _), ← ex_add]; refine ex_mono _ fun q => ?_
  rw [← ex_add, ← ex_const (distr Γ.keygen) (_ / _), ← ex_add]; refine ex_mono _ fun k₂ => ?_
  rw [← ex_add, ← ex_const (distr (D.start (p, k₁.1) (q, k₂.1))) (_ / _), ← ex_add]; refine ex_mono _ fun a => ?_
  have hg := guess_le (fun r : Salt => (distr (Γ.sign k₁.2 (ρ₁.enc (S.invent a.1, r)))).bind (above S (p, k₁.1) a.1 r))
    fun s => (signed ρ₂ k₂.2 (p, k₁.1) a.1 s).bind fun c =>
      (distr (D.rest a.2 (S.send (p, k₁.1) (q, k₂.1) a.1 c))).map fun t => (ρ₁.split t.2).1
  refine le_trans ?_ (add_le_add le_rfl hg)
  simp only [apply_eq_ind (PMF.bind _ _), ex_bind, ex_map, ← ex_add]
  refine ex_mono _ fun r => ex_mono _ fun σ => ex_mono _ fun s => ex_mono _ fun c => ex_mono _ fun t => ?_
  by_cases h : (V₁.accepts p t.1 t.2 ∨ Valid Γ k₁.1 (ρ₁.spell (t.1, t.2)).1 (ρ₁.spell (t.1, t.2)).2) ∧ ¬ L t.1
  · rw [ind_true h]
    rcases h.1 with h1 | h1
    · rw [ind_true ⟨h1, h.2⟩]; exact le_self_add.trans le_self_add
    · by_cases e : ρ₁.enc (S.invent a.1, r) = (ρ₁.spell t).1
      · rw [ind_true (P := (ρ₁.split t.2).1 = r) (congrArg Prod.snd (ρ₁.enc_injective e)).symm]; exact le_add_self
      · rw [ind_true (P := some _ ≠ some _) fun h => e (Option.some.inj h), one_mul]
        exact (le_add_left (le_of_eq (Eq.symm h1))).trans le_self_add
  · rw [ind_false h]; exact zero_le

/-- The attacker's middle statement is true: its own child is a witness. -/
theorem below_true {η : ℝ} (hs : Signs Γ η) {pk : Γ.PK} {sk : Γ.SK} (hk : (pk, sk) ∈ (distr Γ.keygen).support)
    (p : V₁.Par) (pp : P) {s : M} (h : some s ∈ (below S sk (p, pk) pp).support) :
    ∃ π, (V₁.changed ρ₁).accepts (p, pk) (S.invent pp) π ∧ s ∈ (S.mid (p, pk) pp (S.invent pp) π).support := by
  rw [below, PMF.mem_support_bind_iff] at h
  obtain ⟨r, -, h⟩ := h
  rw [PMF.mem_support_bind_iff] at h
  obtain ⟨σ, hσ, h⟩ := h
  cases σ with
  | none => simp [above] at h
  | some σ =>
    rw [above, PMF.mem_support_map_iff] at h
    obtain ⟨s', h, e⟩ := h
    exact ⟨_, accepts_join ρ₁ hs hk p _ r hσ, Option.some.inj e ▸ h⟩

/-- The middle game. -/
theorem middle_le {η : ℝ} (hs : Signs Γ η) (D : Reduction S Empty (fun _ => Unit) (Mid (V₁.changed ρ₁) P M × V₂.Pf)) :
    middleWin D (unbounded S) ≤ V₂.snd S.True₂ (B₃ D) + Γ.euf Env.closed (B₄ D) := by
  rw [middleWin, snd_eq, snd_eq, B₄, euf_oneRequest]
  refine toReal_le_add ?_ (ex_le_one _ fun _ => ex_le_one _ fun _ => ind_le_one _)
    (ex_le_one _ fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ind_mul_le _ _)
  refine le_of_eq_of_le ((congrArg (ex _) (funext fun p₂ => (ex_bind _ _ _).trans (congrArg (ex _) (funext fun p₁ =>
    (ex_unbounded D p₁ p₂ _).trans (ex_swap _ _ _))))).trans (two_secrets V₂.gen V₁.gen fun p₂ p₁ sk₂ sk₁ =>
      ex (distr (D.play (keyed S sk₁ sk₂) p₁ p₂)) fun t => ind ((V₂.changed ρ₂).accepts p₂ t.1 t.2 ∧ ¬ S.True₂ t.1))) ?_
  simp only [B₃, ex_bind, ex_map, ex_keyed]
  rw [ex_swap (distr Γ.keygen) V₂.gen]
  simp only [← ex_add]
  refine ex_mono _ fun q => ex_mono _ fun k₂ => ex_mono _ fun p => ex_le_on _ fun k₁ hk₁ => ex_mono _ fun a =>
    ex_le_on _ fun s hs' => ?_
  have last : ∀ (o : Option Bytes) (t : Mid (V₁.changed ρ₁) P M × V₂.Pf), (¬ S.True₂ t.1 → o ≠ some (ρ₂.spell t).1) →
      ind ((V₂.accepts q t.1 t.2 ∨ Valid Γ k₂.1 (ρ₂.spell (t.1, t.2)).1 (ρ₂.spell (t.1, t.2)).2) ∧ ¬ S.True₂ t.1) ≤
      ind (V₂.accepts q t.1 t.2 ∧ ¬ S.True₂ t.1) +
        ind (o ≠ some (ρ₂.spell t).1) * distr (Γ.verify k₂.1 (ρ₂.spell t).1 (ρ₂.spell t).2) True := by
    intro o t ho
    by_cases h : (V₂.accepts q t.1 t.2 ∨ Valid Γ k₂.1 (ρ₂.spell (t.1, t.2)).1 (ρ₂.spell (t.1, t.2)).2) ∧ ¬ S.True₂ t.1
    · rw [ind_true h]
      rcases h.1 with h1 | h1
      · rw [ind_true ⟨h1, h.2⟩]; exact le_self_add
      · rw [ind_true (ho h.2), one_mul]; exact le_add_left (le_of_eq (Eq.symm h1))
    · rw [ind_false h]; exact zero_le
  cases s with
  | none =>
    simp only [signed, Option.map_none, ex_pure]
    exact le_of_le_of_eq (ex_mono _ fun t => last none t fun _ => by simp) (ex_add _ _ _)
  | some s =>
    obtain ⟨π, h1, h2⟩ := below_true hs (pk := k₁.1) (sk := k₁.2) hk₁ p a.1 hs'
    simp only [signed, Option.map_some, ex_map, ← ex_add]
    refine ex_mono _ fun τ => le_of_le_of_eq (ex_mono _ fun t => last _ t fun hf e => hf ?_) (ex_add _ _ _)
    have : ((p, k₁.1), a.1, s) = t.1 := congrArg Prod.fst (ρ₂.enc_injective (Option.some.inj e))
    exact this ▸ ⟨_, π, h1, S.mid_rel _ _ _ _ s h2⟩

/-- A further game. -/
theorem game_eq (G : Game) (D : Reduction S G.C G.R G.T) : gameWin G D (unbounded S) = G.of (B₅ G D) := by
  refine congrArg G.value (eq_of_ex fun F => ?_)
  have e : ∀ (p : Prog G.C G.R G.T) o, ex ((lawWith G.env.answer (p >>= G.judge) o).map Prod.fst) F =
      ex (lawWith G.env.answer p o) fun r => ex (lawWith G.env.answer (G.judge r.1) r.2) fun v => F v.1 := fun p o => by
    rw [ex_map]; exact (congrArg (ex · _) (Common.lawWith_bind p G.judge o)).trans (ex_bind _ _ _)
  simp only [Env.law, ex_bind, e]
  refine congrArg (ex _) (funext fun o => ?_)
  have e1 : lawWith G.env.answer (do
      let p₁ ← sample (V₁.changed ρ₁).gen
      let p₂ ← sample (V₂.changed ρ₂).gen
      D.play (unbounded S) p₁ p₂) o = (V₁.changed ρ₁).gen.bind fun p₁ => (V₂.changed ρ₂).gen.bind fun p₂ =>
        lawWith G.env.answer (D.play (unbounded S) p₁ p₂) o := rfl
  have e2 : lawWith G.env.answer (B₅ G D) o = V₁.gen.bind fun p => (distr Γ.keygen).bind fun k₁ => V₂.gen.bind fun q =>
      (distr Γ.keygen).bind fun k₂ => lawWith G.env.answer (D.play (keyed S k₁.2 k₂.2) (p, k₁.1) (q, k₂.1)) o := rfl
  rw [e1, e2, ex_bind]
  refine ((congrArg (ex _) (funext fun p₁ => (ex_bind _ _ _).trans (congrArg (ex _) (funext fun p₂ => by
    rw [lawWith_unbounded, ex_bind]; exact congrArg (ex _) (funext fun sk₁ => ex_bind _ _ _))))).trans
    (two_secrets V₁.gen V₂.gen fun p₁ p₂ sk₁ sk₂ => ex (lawWith G.env.answer (D.play (keyed S sk₁ sk₂) p₁ p₂) o)
      fun r => ex (lawWith G.env.answer (G.judge r.1) r.2) fun v => F v.1)).trans ?_
  simp only [ex_bind]

/-- The unbounded attacker forges. -/
theorem unbounded_forges {η δ : ℝ} (hs : Signs Γ η) (ht : S.Takes δ) (hδ : 0 ≤ δ) :
    1 - δ - 2 * η ≤ S.forges (unbounded S) := by
  obtain ⟨k₀, hk₀⟩ := (distr Γ.keygen).support_nonempty
  have hη : 0 ≤ η := ENNReal.toReal_nonneg.trans (hs k₀ hk₀ []).1
  have hn : ∀ k ∈ (distr Γ.keygen).support, ∀ m, distr (Γ.sign k.2 m) none ≤ ENNReal.ofReal η := fun k hk m =>
    (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal (hs k hk m).1)
  rw [show 1 - δ - 2 * η = 1 - (δ + η + η) by ring]
  refine forges_ge S _ (by linarith) fun p₁ h₁ p₂ h₂ o ho r hr => ?_
  rw [ENNReal.ofReal_add (by linarith) hη, ENNReal.ofReal_add hδ hη]
  have e : acc S p₁ p₂ r.1 (unbounded S p₁ p₂ r.1) r.2 = ex (secretOf Γ p₁.2) fun sk₁ => ex (secretOf Γ p₂.2) fun sk₂ =>
      ex ((below S sk₁ p₁ r.1).bind (signed ρ₂ sk₂ p₁ r.1)) fun c => acc S p₁ p₂ r.1 (S.send p₁ p₂ r.1 c) r.2 :=
    (acc_draw S _ _ _ _ _ _).trans (congrArg (ex _) (funext fun sk₁ => (acc_draw S _ _ _ _ _ _).trans
      (congrArg (ex _) (funext fun sk₂ => acc_draw S _ _ _ _ _ _))))
  rw [e]
  refine one_le_ex_add _ _ fun sk₁ hk₁ => one_le_ex_add _ _ fun sk₂ hk₂ => ?_
  have k₁ := secret_support (changed_support h₁) hk₁
  have k₂ := secret_support (changed_support h₂) hk₂
  rw [ex_bind, add_assoc (ENNReal.ofReal δ), ← add_assoc (ENNReal.ofReal δ), ← add_assoc]
  refine one_le_option _ _ ?_ fun s hs' => ?_
  · rw [below, apply_eq_ind, ex_bind]
    refine (ex_mono _ fun r' => ?_).trans (ex_const _ _).le
    refine le_trans ?_ (hn _ k₁ (ρ₁.enc (S.invent r.1, r')))
    rw [ex_bind, apply_eq_ind]
    refine ex_mono _ fun σ => ?_
    cases σ with
    | none => rw [above, ex_pure]; simp [ind]
    | some σ => rw [above, ex_map]; simp [ind, ex_const]
  · obtain ⟨π, a1, a2⟩ := below_true hs k₁ p₁.1 r.1 hs'
    rw [signed, ex_map, ← add_assoc]
    refine one_le_option _ _ (hn _ k₂ _) fun τ hτ => one_le_of_toReal (PMF.coe_le_one _ _) ?_
    exact ht p₁ p₂ o ho r hr π s _ a1 a2 (accepts_join ρ₂ hs k₂ p₂.1 _ () hτ)

end LowerBounds.Trapdoor.Middle

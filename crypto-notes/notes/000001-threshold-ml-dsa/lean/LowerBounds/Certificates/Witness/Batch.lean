import LowerBounds.Certificates.Proof.BatchBound
/-! # A short signed string: witnesses and a control

The first schemes deal uniform shares. The last two draw shares from seeds, or sign an identifier. -/
noncomputable section
namespace LowerBounds.Certificates.Witness
open Classical Common Finset Function
open scoped ENNReal NNReal

variable {ι V F : Type} [Fintype ι] [Field F] [AddCommGroup V] [Module F V] [Fintype V]

theorem restrict_unif (A : Finset ι) : (fun (ω : ι → V) (i : A) => ω i) <$> unif (ι → V) = unif (A → V) := by
  rw [← unif_map_equiv (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ => V).symm]
  refine ext_mean fun g => ?_
  rw [mean_map', mean_map, mean_unif_prod]
  refine mean_congr _ fun a _ => ?_
  rw [← mean_const (unif ({x // ¬ x ∈ A} → V)) (g a)]
  refine mean_congr _ fun b _ => congrArg g (funext fun i => ?_)
  simp [Equiv.piEquivPiSubtypeProd]

section tools
variable {Ω Str St : Type} (P : Scheme ι Ω Str St V)

/-- The states from which the later steps start. -/
abbrev mix (C : Finset (Option ι)) (r ω : Ω) : Option ι → St := fun i => if i ∈ C then P.state ω i else P.state r i

omit [Fintype ι] [AddCommGroup V] [Fintype V] in
theorem sound_of {f : ℕ} {R : Str → PMF (Option Ω)} {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : ∀ C : Finset (Option ι), C.eraseNone.card ≤ f → ∀ r ω,
    mean (P.rest (P.signed r) (mix P C r ω)) (fun v => ind (∃ j ∉ C, v = some j)) ≤ c) : P.SoundWith f R c.toReal := by
  intro C hC
  rw [chance_eq, P.mean_swap]
  exact ENNReal.toReal_mono hc (mean_le _ fun r _ => mean_le _ fun o _ => h C hC r _)

omit [Fintype V] in
theorem complete_of (w : ι → F) {f : ℕ} {R : Str → PMF (Option Ω)} (h : ∀ C : Finset (Option ι), C.card ≤ f → ∀ r ω,
    (∃ i, P.share (mix P C r ω (some i)) ≠ P.share (P.state r (some i))) →
      none ∉ (P.rest (P.signed r) (mix P C r ω)).support) : P.CompleteWith w f R 1 := by
  intro C _ hC
  rw [one_mul, chance_eq, chance_eq, P.mean_swap, P.mean_swap]
  refine ENNReal.toReal_mono (mean_ne_top _ fun r => mean_le_one _ fun o => mean_ind_le_one _ _)
    (mean_mono _ fun r _ => mean_mono _ fun o _ => mean_ind_mono _ fun v hv hw => ⟨hw, fun e => ?_⟩)
  refine h C hC r (o.getD r) ?_ (e ▸ hv)
  by_contra hno
  push Not at hno
  exact hw (sum_congr rfl fun i _ => congrArg _ (hno i))

end tools

/-- The signed string holds all shares, and the judge names a signer whose opened share differs from it. -/
def binding (ι V : Type) [Fintype ι] [Fintype V] [Nonempty V] [Zero V] : Scheme ι (ι → V) (ι → V) V V where
  batch := unif _
  signed := id
  state ω i := i.elim 0 ω
  share := id
  rest b st := pure (if h : ∃ i, st (some i) ≠ b i then some (some h.choose) else none)

/-- **A long string binds.** All premises hold with no framing. A batch with the same string has the same shares, so the
attack opens no wrong value. -/
theorem binding_meets (w : ι → F) (hw : ∀ i, w i ≠ 0) (f n : ℕ) (h2 : 2 ≤ Fintype.card ι) (hf : Fintype.card ι ≤ 2 * f) :
    Premises (binding ι V) w f n (Fintype.card V : ℝ≥0)⁻¹ 0 1 := by
  refine ⟨h2, hf, uniform_spread hw fun A _ => restrict_unif A, ?_, complete_of _ w fun C _ r ω h => ?_, zero_le_one⟩
  · refine sound_of (c := 0) _ (by simp) fun C _ r ω => ?_
    simp only [binding, mean_pure']
    refine (ind_neg ?_).le
    rintro ⟨j, hj, e⟩
    split_ifs at e with h
    have := h.choose_spec
    obtain rfl := Option.some.inj e
    exact this (if_neg hj)
  · have h' : ∃ i, mix (binding ι V) C r ω (some i) ≠ r i := h
    simp only [binding, id] at h' ⊢
    rw [dif_pos h']
    exact fun c => by cases (PMF.mem_support_pure_iff _ _).1 c

/-- No signed string. Each party can check all shares, as with ideal MACs, and `rule` is the judge. -/
def checked (ι V : Type) [Fintype ι] [Fintype V] [Nonempty V] [Zero V]
    (rule : (Option ι → V × (ι → V)) → PMF (Option (Option ι))) : Scheme ι (ι → V) Unit (V × (ι → V)) V where
  batch := unif _
  signed _ := ()
  state ω i := (i.elim 0 ω, ω)
  share := Prod.fst
  rest _ := rule

/-- If the two signers disagree, the judge names one of them by a fair coin. -/
def coinRule (st : Option Bool → V × (Bool → V)) : PMF (Option (Option Bool)) :=
  if (st (some true)).2 = (st (some false)).2 then pure none else (fun b => some (some b)) <$> unif Bool

/-- **The bound is tight.** With two signers and no string, `ε = 1/2` and `γ = 1` are met, where the bound asks for
`1 - 1/|V| ≤ 2ε`. -/
theorem coin_meets (w : Bool → F) (hw : ∀ i, w i ≠ 0) (n : ℕ) :
    Premises (checked Bool V coinRule) w 1 n (Fintype.card V : ℝ≥0)⁻¹ (1 / 2) 1 := by
  refine ⟨by simp, by simp, uniform_spread hw fun A _ => restrict_unif A, ?_, complete_of _ w fun C hC r ω ⟨i, h⟩ => ?_, zero_le_one⟩
  · have := sound_of (f := 1) (R := fun b => (checked Bool V coinRule).search b n) (c := 1 / 2) (checked Bool V coinRule) (by simp) fun C hC r ω => by
      simp only [checked, coinRule]
      split_ifs with h
      · simp [ind]
      · have : ∃ b, some b ∈ C := by
          by_contra hno
          push Not at hno
          exact h (by simp [mix, hno])
        obtain ⟨b, hb⟩ := this
        rw [mean_map']
        refine (mean_ind_mono _ (E' := fun a => a = !b) fun a _ ⟨j, hj, e⟩ => ?_).trans (by simp [mean_ind_eq])
        obtain rfl := Option.some.inj e
        by_contra c
        exact hj ((by simpa using c : a = b) ▸ hb)
    simpa [Scheme.Sound] using this
  · have hi : some i ∈ C := by
      by_contra c
      exact h (by simp [mix, c])
    have hj : some (!i) ∉ C := fun c => by
      have := card_le_one.1 hC _ hi _ c
      simp at this
    have hne : ω ≠ r := fun e => h (by simp [mix, e])
    have : (mix (checked Bool V coinRule) C r ω (some true)).2 ≠ (mix (checked Bool V coinRule) C r ω (some false)).2 := by
      cases i
      · simpa [mix, checked, hi, (by simpa using hj : some true ∉ C)] using hne.symm
      · simpa [mix, checked, hi, (by simpa using hj : some false ∉ C)] using hne
    change none ∉ (coinRule _).support
    rw [coinRule, if_neg this]
    change none ∉ (PMF.map _ _).support
    simp

/-- The judge names a signer whose share both other signers reject. -/
def voteRule (st : Option (Fin 3) → V × (Fin 3 → V)) : PMF (Option (Option (Fin 3))) :=
  pure (if h : ∃ j, ∀ k ≠ j, (st (some k)).2 j ≠ (st (some j)).1 then some (some h.choose) else none)

/-- **Control: `T ≤ 2f` is needed.** With three signers and one cheater, no string is needed: shares are uniform, nobody is
framed, each lie is named, and the bound `γ (1 - 1/|V|) ≤ 2ε` fails. -/
theorem majority_escapes [Nontrivial V] (w : Fin 3 → F) (n : ℕ) :
    (checked (Fin 3) V voteRule).UniformShares ∧ (checked (Fin 3) V voteRule).Sound 1 n 0 ∧
      (checked (Fin 3) V voteRule).Complete w 1 n 1 ∧ ¬ (1 : ℝ) * (1 - 1 / Fintype.card V) ≤ 2 * 0 := by
  refine ⟨fun A _ => restrict_unif A, ?_, complete_of _ w fun C hC r ω ⟨i, h⟩ => ?_, ?_⟩
  · refine sound_of (c := 0) _ (by simp) fun C hC r ω => ?_
    simp only [checked, voteRule, mean_pure']
    refine (ind_neg ?_).le
    rintro ⟨j, hj, e⟩
    split_ifs at e with h
    have hs := h.choose_spec
    obtain rfl := Option.some.inj e
    clear e
    generalize h.choose = a at hs hj
    obtain ⟨k, -, hk⟩ := exists_mem_notMem_of_card_lt_card (s := insert a C.eraseNone) (t := univ)
      (lt_of_le_of_lt (card_insert_le _ _) (by simp; omega))
    rw [mem_insert, not_or, mem_eraseNone] at hk
    exact hs k hk.1 (by simp [mix, hj, hk.2])
  · have hi : some i ∈ C := by
      by_contra c
      exact h (by simp [mix, c])
    have h' : ∃ j, ∀ k ≠ j, (mix (checked (Fin 3) V voteRule) C r ω (some k)).2 j ≠
        (mix (checked (Fin 3) V voteRule) C r ω (some j)).1 := ⟨i, fun k hk => by
      have : some k ∉ C := fun c => hk (Option.some.inj (card_le_one.1 hC _ c _ hi))
      simpa [mix, checked, this, hi, eq_comm] using h⟩
    change none ∉ (voteRule _).support
    rw [voteRule, dif_pos h']
    exact fun c => by cases (PMF.mem_support_pure_iff _ _).1 c
  · have : (1 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.one_lt_card
    have := (div_lt_one (by linarith)).2 this
    linarith

/-- Each share is `G` of a seed, the string holds all seeds, and the judge names a signer whose share does not fit. -/
def seeded {S : Type} [Fintype S] [Nonempty S] (ι : Type) [Fintype ι] (G : S → V) : Scheme ι (ι → S) (ι → S) V V where
  batch := unif _
  signed := id
  state ω i := i.elim 0 fun i => G (ω i)
  share := id
  rest b st := pure (if h : ∃ i, st (some i) ≠ G (b i) then some (some h.choose) else none)

omit [Fintype V] in
/-- **Shares from seeds.** For an injective `G` the premises hold with `δ = 1/|S|`, however large `V` is. -/
theorem seeded_meets {S : Type} [Fintype S] [Nonempty S] {G : S → V} (hG : Injective G) (w : ι → F) (hw : ∀ i, w i ≠ 0)
    (f n : ℕ) (h2 : 2 ≤ Fintype.card ι) (hf : Fintype.card ι ≤ 2 * f) :
    Premises (seeded ι G) w f n (Fintype.card S : ℝ≥0)⁻¹ 0 1 := by
  refine ⟨h2, hf, fun A ⟨a, ha⟩ _ v => ?_, ?_, complete_of _ w fun C _ r ω h => ?_, zero_le_one⟩
  · rw [ENNReal.coe_inv (by exact_mod_cast Fintype.card_ne_zero), ENNReal.coe_natCast]
    change mean (unif (ι → S)) (fun ω => ind (∑ i ∈ A, w i • G (ω i) = v)) ≤ _
    rw [← unif_map_equiv (Equiv.piSplitAt a fun _ => S).symm, mean_map, mean_unif_prod, mean_comm]
    refine mean_le _ fun y _ => ?_
    let E : S → Prop := fun s => ∑ i ∈ A, w i • G ((Equiv.piSplitAt a fun _ => S).symm (s, y) i) = v
    have one : ∀ s s', E s → E s' → s = s' := fun s s' h h' => by
      have e := h.trans h'.symm
      rw [← add_sum_erase _ _ ha, ← add_sum_erase _ _ ha, sum_congr rfl (g := fun i =>
        w i • G ((Equiv.piSplitAt a fun _ => S).symm (s', y) i)) fun i hi => by
          simp [Equiv.piSplitAt_symm_apply, (mem_erase.1 hi).1], add_left_inj] at e
      simpa [Equiv.piSplitAt_symm_apply, hG.eq_iff] using smul_right_injective V (hw a) e
    by_cases c : ∃ s, E s
    · obtain ⟨s, hs⟩ := c
      exact (mean_ind_mono _ (E' := fun s' => s' = s) fun s' _ h => one _ _ h hs).trans (by simp [mean_ind_eq])
    · exact ((mean_ind_eq_zero _ E).2 fun s _ h => c ⟨s, h⟩).le.trans zero_le
  · refine sound_of (c := 0) _ (by simp) fun C _ r ω => ?_
    simp only [seeded, mean_pure']
    refine (ind_neg ?_).le
    rintro ⟨j, hj, e⟩
    split_ifs at e with h
    have := h.choose_spec
    obtain rfl := Option.some.inj e
    exact this (if_neg hj)
  · have h' : ∃ i, mix (seeded ι G) C r ω (some i) ≠ G (r i) := h
    simp only [seeded, id] at h' ⊢
    rw [dif_pos h']
    exact fun c => by cases (PMF.mem_support_pure_iff _ _).1 c

/-- The string is a random identifier beside any batch `Q` with no string. The later steps `J` may read it. -/
def tagged {Ω St : Type} (Q : Scheme ι Ω Unit St V) (Id : Type) [Fintype Id] [Nonempty Id]
    (J : Id → (Option ι → St) → PMF (Option (Option ι))) :
    Scheme ι (Ω × Id) Id St V where
  batch := do let ω ← Q.batch; let b ← unif Id; pure (ω, b)
  signed := Prod.snd
  state ω := Q.state ω.1
  share := Q.share
  rest := J

omit [Fintype ι] [AddCommGroup V] [Fintype V] in
/-- **An identifier binds nothing.** One fresh batch with the identifier copied is a faithful redraw that never fails. -/
theorem tagged_redrawn {Ω St Id : Type} [Fintype Id] [Nonempty Id] (Q : Scheme ι Ω Unit St V) (J) :
    (tagged Q Id J).Faithful (fun b => (fun ω => some (ω, b)) <$> Q.batch) (fun _ => Fintype.card Id) (fun _ => 0) ∧
      (tagged Q Id J).fails (fun b => (fun ω => some (ω, b)) <$> Q.batch) = 0 := by
  have h : (tagged Q Id J).Faithful (fun b => (fun ω => some (ω, b)) <$> Q.batch) (fun _ => Fintype.card Id) fun _ => 0 :=
    fun b g => by
      simp only [tagged, mean_map', mean_bind', mean_pure', zero_mul, add_zero, ← mean_mul]
      refine mean_congr _ fun ω _ => ?_
      rw [mean_congr _ (g' := fun c => (Fintype.card Id * g (some (ω, b))) * ind (c = b)) fun c _ => by
        by_cases e : c = b <;> simp [e, ind], mean_mul, mean_ind_eq, unif_apply, mul_right_comm,
        ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp), one_mul]
  exact ⟨h, by rw [h.fails, mean_const]⟩

omit [Fintype V] in
/-- **So an identifier of any length names no one.** Against that redraw, `γ (1 - δ) ≤ 2ε`, as with no string. -/
theorem tagged_unnamed {Ω St Id F : Type} [Fintype Id] [Nonempty Id] [Field F] [Module F V] (Q : Scheme ι Ω Unit St V)
    (J) (w : ι → F) (f : ℕ) (δ : ℝ≥0) (ε γ : ℝ) (two : 2 ≤ Fintype.card ι) (half : Fintype.card ι ≤ 2 * f) (hs : Q.Spread w δ)
    (h1 : (tagged Q Id J).SoundWith f (fun b => (fun ω => some (ω, b)) <$> Q.batch) ε)
    (h2 : (tagged Q Id J).CompleteWith w f (fun b => (fun ω => some (ω, b)) <$> Q.batch) γ) (hγ : 0 ≤ γ) :
    γ * (1 - δ) ≤ 2 * ε := by
  obtain ⟨A, hne, hAu, a1, a2⟩ := halves two half
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hγ)
    (resampled _ _ _ _ _ _ _ w f _ _ _ ε γ A (tagged_redrawn Q J).1 a1 a2 h1 h2)
  have b := wrong_add (tagged Q Id J) w (fun b => (fun ω => some (ω, b)) <$> Q.batch) A
  have c : ((tagged Q Id J).pair (fun b => (fun ω => some (ω, b)) <$> Q.batch) fun r ω =>
      ind (∑ i ∈ A, w i • (tagged Q Id J).share ((tagged Q Id J).state ω (some i)) =
        ∑ i ∈ A, w i • (tagged Q Id J).share ((tagged Q Id J).state r (some i)))) ≤ δ :=
    mean_le _ fun r _ => by rw [mean_map']; exact hs A hne hAu _
  have := ENNReal.toReal_mono ENNReal.coe_ne_top c
  rw [ENNReal.coe_toReal] at this
  linarith

end LowerBounds.Certificates.Witness

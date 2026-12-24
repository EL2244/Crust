import Common.Threshold.Proof.Late
import Common.Tools.OracleTable
/-! # Proofs that a label fixed first costs at most `p^-k`, and a label named late at most `q + 1` times that

The oracle's value `a` at the fixed label may be drawn before the game. If `a ≠ 0`, each masked entry is uniform and leaves
the oracle's table as it was, so the two games are one. The value `a = 0` has chance `p^-k`. For a label named late, the
value at the label is zero only if a queried value or a new one is, and otherwise the guess is blind. -/
noncomputable section
namespace Common.Threshold.Late
open Classical Finset Function Common
open scoped ENNReal

variable {p k : ℕ} [Fact p.Prime]

/-- Under a nonzero value, a masked entry is uniform. -/
theorem mask_uniform (a : Value p k) (ha : a ≠ 0) (x : ZMod p) (φ : ZMod p → ℝ≥0∞) :
    mean (unif (Value p k)) (fun r => φ (x + dot a r)) = mean (unif (ZMod p)) φ := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by by_contra h; push Not at h; exact ha (funext h)
  have shift : ∀ t : ZMod p, mean (unif (Value p k)) (fun r => φ (x + dot a r)) =
      mean (unif (Value p k)) (fun r => φ (x + dot a r + t)) := by
    intro t
    rw [← mean_unif_equiv (Equiv.addRight (Pi.single i (t / a i) : Value p k)) fun r => φ (x + dot a r)]
    refine congrArg _ (funext fun r => congrArg φ ?_)
    have : ∑ j, a j * (Pi.single i (t / a i) : Value p k) j = t := by
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same]; field_simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp
    simp only [Equiv.coe_addRight, dot, Pi.add_apply, mul_add, Finset.sum_add_distrib, this, add_assoc]
  calc mean (unif (Value p k)) (fun r => φ (x + dot a r))
      = mean (unif (ZMod p)) fun t => mean (unif (Value p k)) fun r => φ (x + dot a r + t) := by
        rw [← mean_const (unif (ZMod p)) (mean (unif (Value p k)) fun r => φ (x + dot a r))]
        exact congrArg _ (funext shift)
    _ = mean (unif (Value p k)) fun r => mean (unif (ZMod p)) fun t => φ (x + dot a r + t) := mean_comm _ _ _
    _ = mean (unif (Value p k)) fun _ => mean (unif (ZMod p)) φ :=
        congrArg _ (funext fun r => mean_unif_equiv (Equiv.addLeft (x + dot a r)) φ)
    _ = _ := mean_const _ _

section
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- A random oracle keeps the value that it holds at a point. -/
theorem ro_keeps {ℓ z : Z} {a : V ℓ} {T : Tab V} (hT : T ℓ = some a) {r : V z × Tab V} (hr : r ∈ (ro ν z T).support) :
    r.2 ℓ = some a := by
  obtain ⟨e, hv⟩ := mem_ro ν hr
  rw [e]
  by_cases hz : ℓ = z
  · subst hz; rw [update_self, hv a hT]
  · rw [update_of_ne hz]; exact hT
/-- The value at a fixed point may be drawn before the game. -/
theorem law_early (ℓ : Z) : ∃ T : V ℓ → Tab V, (∀ a, T a ℓ = some a) ∧ ∀ G : Prog Z V Prop,
    (Env.random ν).law G True = mean (ν ℓ) fun a => mean (lawWith (ro ν) G (T a)) fun r => ind r.1 :=
  ⟨fun a => update (fun _ => none) ℓ (some a), fun _ => update_self .., fun G => by
    rw [Env.law_true]
    exact (mean_pure _ _).trans (ro_early ν ℓ G (fun _ => none) rfl fun _ _ _ => rfl)⟩
end

/-- The random oracle of the toy, as a host. -/
abbrev rand (p k : ℕ) [Fact p.Prime] := ro (Z := ℕ) (V := fun _ => Value p k) fun _ => unif (Value p k)

/-- With a nonzero value at the label, a masked entry has the distribution of a uniform value, and the table stays. -/
theorem masked_law (ℓ : ℕ) (a : Value p k) (ha : a ≠ 0) (T : Tab fun _ : ℕ => Value p k) (hT : T ℓ = some a) (x : ZMod p) :
    lawWith (rand p k) (masked ℓ x) T = lawWith (rand p k) (sample (unif (ZMod p))) T := by
  refine ext_mean fun φ => ?_
  unfold masked
  rw [mean_lawWith_call_seq, show rand p k ℓ T = .pure (a, T) from ro_some _ hT, mean_pure, mean_lawWith_sample_seq, mean_lawWith_sample]
  simp only [mean_lawWith_pure]
  exact mask_uniform a ha x fun y => φ (y, T)

/-- With a nonzero value at the label, the two games are one. -/
theorem sending_law (ℓ : ℕ) (a : Value p k) (ha : a ≠ 0) (G : Game p k) (T : Tab fun _ : ℕ => Value p k) (hT : T ℓ = some a) :
    lawWith (rand p k) (sending (fun _ => sample (unif (ZMod p))) G) T = lawWith (rand p k) (sending (masked ℓ) G) T := by
  unfold sending
  rw [lawWith_via, lawWith_via]
  refine lawWith_congr (Inv := fun T => T ℓ = some a) (fun c T hT => ?_) (fun c T hT r hr => ?_) G hT
  · cases c with
    | inl z => rfl
    | inr x => exact (masked_law ℓ a ha T hT x).symm
  · cases c with
    | inl z =>
      have hr' : r ∈ (rand p k z T).support := by rw [← lawWith_call (rand p k) z T]; exact hr
      exact ro_keeps _ hT hr'
    | inr x =>
      have hr' : r ∈ ((unif (ZMod p)).map (·, T)).support := hr
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr'
      exact hT

/-- Two programs that are one whenever the value at `ℓ` is nonzero have chances within `p^-k`. -/
theorem pr_le_of_nonzero (ℓ : ℕ) (G G' : P p k Prop)
    (h : ∀ a : Value p k, a ≠ 0 → ∀ T : Tab fun _ : ℕ => Value p k, T ℓ = some a → lawWith (rand p k) G T = lawWith (rand p k) G' T) :
    (oracle p k).Pr G ≤ (oracle p k).Pr G' + (p : ℝ)⁻¹ ^ k := by
  obtain ⟨T, hT, early⟩ := law_early (Z := ℕ) (V := fun _ => Value p k) (fun _ => unif (Value p k)) ℓ
  have zero : (unif (Value p k) 0).toReal = (p : ℝ)⁻¹ ^ k := by
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp [Value, ZMod.card, inv_pow]
  rw [← zero, oracle_eq]
  refine toReal_le_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) ?_
  rw [early, early, ← mean_ind_eq, ← mean_add]
  refine mean_mono _ fun a _ => ?_
  by_cases ha : a = 0
  · exact (mean_le_one _ fun r => ind_le_one _).trans (by simp [ind, ha])
  · exact (congrArg (mean · fun r => ind r.1) (h a ha _ (hT a))).le.trans le_self_add

theorem fixed_safe : FixedSafe := by
  intro p k _ ℓ G
  have h₁ := pr_le_of_nonzero ℓ _ _ fun a ha T hT => sending_law ℓ a ha G T hT
  have h₂ := pr_le_of_nonzero ℓ _ _ fun a ha T hT => (sending_law ℓ a ha G T hT).symm
  rw [abs_le]; constructor <;> linarith

/-- The game with one message is a case of the general game. -/
theorem once_eq {n : ℕ} {σ : Type} (send : ZMod p → P p k (ZMod p)) (x : Fin n → ZMod p) (A₁ : P p k σ)
    (A₂ : σ → (Fin n → ZMod p) → P p k Prop) :
    once send x A₁ A₂ = sending send (do
      let s ← A₁.via fun z => call (R := Two (fun _ => Value p k) fun _ : ZMod p => ZMod p) (.inl z)
      let y ← each n fun j => call (R := Two (fun _ => Value p k) fun _ : ZMod p => ZMod p) (.inr (x j))
      (A₂ s y).via fun z => call (R := Two (fun _ => Value p k) fun _ : ZMod p => ZMod p) (.inl z)) := by
  have up : ∀ {α : Type} (q : P p k α), (q.via fun z =>
      call (R := Two (fun _ => Value p k) fun _ : ZMod p => ZMod p) (.inl z)).via (route send) = q := by
    intro α q
    rw [via_via]
    exact (congrArg (q.via ·) (funext fun z => via_call (route send) (.inl z))).trans (via_self q)
  unfold once sending
  simp only [via_bind, up]
  refine congrArg (A₁ >>= ·) (funext fun s => congrArg (· >>= A₂ s) ?_)
  exact ((via_each (route send) _).trans (congrArg (each n) (funext fun j => via_call (route send) (.inr (x j))))).symm

theorem fixed_safe_once : FixedSafeOnce := by
  intro p k n _ σ ℓ x A₁ A₂
  rw [once_eq, once_eq]; exact fixed_safe p k ℓ _

/-! ## Naming the label late -/

/-- What follows the naming of the label ℓ: the secret is drawn and masked, and the second part guesses. -/
def rest (A₂ : ℕ → ZMod p → P p k (ZMod p)) (ℓ : ℕ) : P p k Prop := do
  let x ← sample (unif (ZMod p)); let y ← masked ℓ x; let g ← A₂ ℓ y; pure (g = x)
theorem late_eq (A₁ : P p k ℕ) (A₂ : ℕ → ZMod p → P p k (ZMod p)) : late A₁ A₂ = A₁ >>= rest A₂ := rfl

/-- The chance to win from the table T once ℓ is named. -/
def win (A₂ : ℕ → ZMod p → P p k (ZMod p)) (ℓ : ℕ) (T : Tab fun _ : ℕ => Value p k) : ℝ≥0∞ :=
  mean (lawWith (rand p k) (rest A₂ ℓ) T) fun r => ind r.1

theorem unif_zmod (g : ZMod p) : unif (ZMod p) g = (p : ℝ≥0∞)⁻¹ := by
  simp [unif, PMF.uniformOfFintype_apply, ZMod.card]

theorem win_le_one (A₂ : ℕ → ZMod p → P p k (ZMod p)) (ℓ : ℕ) (T : Tab fun _ : ℕ => Value p k) : win A₂ ℓ T ≤ 1 :=
  mean_le_one _ fun _ => ind_le_one _

/-- A nonzero value at the label hides the secret: the guess wins with chance 1/p, whatever the second part does. -/
theorem win_nonzero (A₂ : ℕ → ZMod p → P p k (ZMod p)) (ℓ : ℕ) (a : Value p k) (ha : a ≠ 0)
    (T : Tab fun _ : ℕ => Value p k) (hT : T ℓ = some a) : win A₂ ℓ T = (p : ℝ≥0∞)⁻¹ := by
  unfold win rest
  rw [mean_lawWith_sample_seq]
  have step (x : ZMod p) : mean (lawWith (rand p k) (masked ℓ x >>= fun y => A₂ ℓ y >>= fun g => pure (g = x)) T)
      (fun r => ind r.1) = mean (unif (ZMod p)) fun y => mean (lawWith (rand p k) (A₂ ℓ y) T) fun r => ind (x = r.1) := by
    rw [mean_lawWith_seq, masked_law ℓ a ha T hT x, mean_lawWith_sample]
    refine congrArg _ (funext fun y => ?_)
    rw [mean_lawWith_seq]
    simp only [mean_lawWith_pure, eq_comm]
  simp only [step]
  rw [mean_comm]
  have inner (y : ZMod p) : mean (unif (ZMod p)) (fun x => mean (lawWith (rand p k) (A₂ ℓ y) T) fun r => ind (x = r.1)) =
      (p : ℝ≥0∞)⁻¹ := by
    rw [mean_comm]
    simp only [mean_ind_eq, unif_zmod, mean_const]
  simp only [inner, mean_const]

/-- With the value zero at the label, the masked message is the secret. -/
theorem masked_zero (ℓ : ℕ) (T : Tab fun _ : ℕ => Value p k) (hT : T ℓ = some 0) (x : ZMod p) :
    lawWith (rand p k) (masked ℓ x) T = .pure (x, T) := by
  refine ext_mean fun φ => ?_
  unfold masked
  rw [mean_lawWith_call_seq, show rand p k ℓ T = .pure (0, T) from ro_some _ hT, mean_pure, mean_lawWith_sample_seq]
  simp [dot, lawWith]

/-- With the value zero at the label, echoing the masked message wins. -/
theorem win_zero (ℓ : ℕ) (T : Tab fun _ : ℕ => Value p k) (hT : T ℓ = some 0) : win (fun _ y => pure y) ℓ T = 1 := by
  unfold win rest
  rw [mean_lawWith_sample_seq]
  have (x : ZMod p) : mean (lawWith (rand p k) (masked ℓ x >>= fun y => (pure y : P p k (ZMod p)) >>= fun g => pure (g = x)) T)
      (fun r => ind r.1) = 1 := by
    rw [mean_lawWith_seq, masked_zero ℓ T hT x, mean_pure, mean_lawWith_seq, mean_lawWith_pure, mean_lawWith_pure]
    exact ind_pos rfl
  simp only [this, mean_const]

/-- A new label gets its value when the masked message is sent, and that value may be drawn first. -/
theorem win_fresh (A₂ : ℕ → ZMod p → P p k (ZMod p)) (ℓ : ℕ) (T : Tab fun _ : ℕ => Value p k) (hT : T ℓ = none) :
    win A₂ ℓ T = mean (unif (Value p k)) fun v => win A₂ ℓ (update T ℓ (some v)) := by
  unfold win
  convert ro_early (fun _ => unif (Value p k)) ℓ (rest A₂ ℓ) T hT (φ := fun r => ind r.1) fun _ _ _ => rfl

/-- From any table, the guess wins with chance at most 1/p + p^-k, unless the table already holds the value zero. -/
theorem win_le (A₂ : ℕ → ZMod p → P p k (ZMod p)) (ℓ : ℕ) (T : Tab fun _ : ℕ => Value p k) :
    win A₂ ℓ T ≤ ind (∃ z v, T z = some v ∧ v = 0) + (unif (Value p k) 0 + (p : ℝ≥0∞)⁻¹) := by
  rcases h : T ℓ with _ | a
  · rw [win_fresh A₂ ℓ T h]
    calc _ ≤ mean (unif (Value p k)) (fun v => ind (v = 0) + (p : ℝ≥0∞)⁻¹) := mean_mono _ fun v _ => by
          by_cases hv : v = 0
          · rw [ind_pos hv]; exact (win_le_one _ _ _).trans le_self_add
          · rw [win_nonzero A₂ ℓ v hv _ (update_self ..)]; exact le_add_self
      _ = unif (Value p k) 0 + (p : ℝ≥0∞)⁻¹ := by rw [mean_add, mean_ind_eq, mean_const]
      _ ≤ _ := le_add_self
  · by_cases ha : a = 0
    · subst ha
      rw [ind_pos ⟨ℓ, 0, h, rfl⟩]; exact (win_le_one _ _ _).trans le_self_add
    · rw [win_nonzero A₂ ℓ a ha T h]; exact le_add_self.trans le_add_self

theorem late_bounded : LateBounded := by
  intro p k q _ A₁ A₂ hq
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have zero : (unif (Value p k) 0).toReal = (p : ℝ)⁻¹ ^ k := by
    rw [unif, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp [Value, ZMod.card, inv_pow]
  have key : mean (lawWith (rand p k) (late A₁ A₂) fun _ => none) (fun r => ind r.1) ≤
      q * unif (Value p k) 0 + (unif (Value p k) 0 + (p : ℝ≥0∞)⁻¹) := by
    rw [late_eq, mean_lawWith_seq]
    calc _ ≤ mean (lawWith (rand p k) A₁ fun _ => none)
          (fun r => ind (∃ z v, r.2 z = some v ∧ v = 0) + (unif (Value p k) 0 + (p : ℝ≥0∞)⁻¹)) :=
          mean_mono _ fun r _ => win_le A₂ r.1 r.2
      _ = mean (lawWith (rand p k) A₁ fun _ => none) (fun r => ind (∃ z v, r.2 z = some v ∧ v = 0)) +
          (unif (Value p k) 0 + (p : ℝ≥0∞)⁻¹) := by rw [mean_add, mean_const]
      _ ≤ _ := by
          gcongr
          have := ro_rare (fun _ => unif (Value p k)) (W := fun _ v => v = 0) (ε := unif (Value p k) 0)
            (fun z => (mean_ind_eq _ _).le) A₁ hq.law fun _ => none
          simpa using this
  rw [oracle_eq, Env.pr_eq_mean]
  simp only [Env.random, mean_pure]
  have fin : q * unif (Value p k) 0 + (unif (Value p k) 0 + (p : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    simp [ENNReal.mul_eq_top, hp0]
  refine (ENNReal.toReal_mono fin key).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (by simp [ENNReal.mul_eq_top, hp0]) (by simp [hp0]),
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (by simp [hp0]), ENNReal.toReal_mul, zero, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  ring

/-- The chance that a uniform value is not zero. -/
abbrev nz (p k : ℕ) [Fact p.Prime] : ℝ≥0∞ := mean (unif (Value p k)) fun v => ind (v ≠ 0)

theorem zero_add_nz : unif (Value p k) 0 + nz p k = 1 := by
  rw [← mean_ind_eq, nz, ← mean_add]
  rw [show (fun v : Value p k => ind (v = 0) + ind (v ≠ 0)) = fun _ => 1 from
    funext fun v => by by_cases h : v = 0 <;> simp [ind, h]]
  exact mean_const _ _

/-- A new label: echoing wins if its value is zero, and as a blind guess otherwise. -/
theorem win_echo_fresh (ℓ : ℕ) (T : Tab fun _ : ℕ => Value p k) (hT : T ℓ = none) :
    win (fun _ y => pure y) ℓ T = unif (Value p k) 0 + nz p k * (p : ℝ≥0∞)⁻¹ := by
  rw [win_fresh _ ℓ T hT]
  have e (v : Value p k) : win (fun _ y => pure y) ℓ (update T ℓ (some v)) =
      ind (v = 0) + ind (v ≠ 0) * (p : ℝ≥0∞)⁻¹ := by
    by_cases hv : v = 0
    · subst hv; rw [win_zero ℓ _ (update_self ..)]; simp [ind]
    · rw [win_nonzero _ ℓ v hv _ (update_self ..)]; simp [ind, hv]
  simp only [e]
  rw [mean_add, mean_ind_eq]
  congr 1
  simp only [mul_comm _ ((p : ℝ≥0∞)⁻¹)]
  rw [mean_mul, mul_comm]

/-- The search from label i, with the labels from i on still new, wins with this chance. -/
theorem search_win (n i : ℕ) (T : Tab fun _ : ℕ => Value p k) (hT : ∀ j, i ≤ j → T j = none) :
    mean (lawWith (rand p k) (search n i) T) (fun r => win (fun _ y => pure y) r.1 r.2) =
      unif (Value p k) 0 * ∑ j ∈ range n, nz p k ^ j +
        nz p k ^ n * (unif (Value p k) 0 + nz p k * (p : ℝ≥0∞)⁻¹) := by
  induction n generalizing i T with
  | zero =>
    simp only [search, mean_lawWith_pure, range_zero, sum_empty, mul_zero, zero_add, pow_zero, one_mul]
    exact win_echo_fresh i T (hT i le_rfl)
  | succ n ih =>
    have step (v : Value p k) (U : Tab fun _ : ℕ => Value p k) (hU : U i = some v)
        (hf : ∀ j, i + 1 ≤ j → U j = none) :
        mean (lawWith (rand p k) (if v = 0 then pure i else search n (i + 1)) U)
          (fun r => win (fun _ y => pure y) r.1 r.2) = ind (v = 0) + ind (v ≠ 0) *
          (unif (Value p k) 0 * ∑ j ∈ range n, nz p k ^ j + nz p k ^ n * (unif (Value p k) 0 + nz p k * (p : ℝ≥0∞)⁻¹)) := by
      by_cases hv : v = 0
      · subst hv; rw [if_pos rfl, mean_lawWith_pure, win_zero i U hU]; simp [ind]
      · rw [if_neg hv, ih (i + 1) U hf]; simp [ind, hv]
    simp only [search]
    rw [mean_lawWith_call_seq, show rand p k i T = _ from ro_none (fun _ => unif (Value p k)) (hT i le_rfl), mean_map]
    dsimp only
    refine Eq.trans (mean_congr _ fun v _ => step v _ (by simp) fun j hj => by
      simp only [update, dif_neg (show j ≠ i by omega)]; exact hT j (by omega)) ?_
    rw [mean_add, mean_ind_eq]
    simp only [mul_comm (ind _)]
    rw [mean_mul, Finset.sum_range_succ', pow_zero,
      show ∑ j ∈ range n, nz p k ^ (j + 1) = nz p k * ∑ j ∈ range n, nz p k ^ j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    ring

theorem late_reads : LateReads := by
  intro p k q _
  refine ⟨search_calls q 0, ?_⟩
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have zero : (unif (Value p k) 0).toReal = (p : ℝ)⁻¹ ^ k := by
    rw [unif, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp [Value, ZMod.card, inv_pow]
  have hu : unif (Value p k) 0 ≠ ⊤ := PMF.apply_ne_top _ _
  have hn : nz p k ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => ind_le_one _)
  have hi : (p : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hp0)
  have hs : ∑ j ∈ range q, nz p k ^ j ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => ENNReal.pow_ne_top hn
  have nzr : (nz p k).toReal = 1 - (p : ℝ)⁻¹ ^ k := by
    have h := congrArg ENNReal.toReal (zero_add_nz (p := p) (k := k))
    rw [ENNReal.toReal_add hu hn, zero, ENNReal.toReal_one] at h; linarith
  have key : mean (lawWith (rand p k) (late (search q 0) fun _ y => pure y) fun _ => none) (fun r => ind r.1) =
      unif (Value p k) 0 * ∑ j ∈ range q, nz p k ^ j +
        nz p k ^ q * (unif (Value p k) 0 + nz p k * (p : ℝ≥0∞)⁻¹) := by
    rw [late_eq, mean_lawWith_seq]
    exact search_win q 0 _ fun _ _ => rfl
  rw [oracle_eq, Env.pr_eq_mean]
  simp only [Env.random, mean_pure]
  refine (congrArg ENNReal.toReal key).trans ?_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hu hs) (ENNReal.mul_ne_top (ENNReal.pow_ne_top hn)
      (ENNReal.add_ne_top.2 ⟨hu, ENNReal.mul_ne_top hn hi⟩)), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add hu (ENNReal.mul_ne_top hn hi), ENNReal.toReal_mul, ENNReal.toReal_sum fun j _ => ENNReal.pow_ne_top hn,
    ENNReal.toReal_pow, zero, nzr, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [ENNReal.toReal_pow, nzr]
  have hg := geom_sum_mul (1 - (p : ℝ)⁻¹ ^ k) q
  linear_combination (-1 : ℝ) * hg

theorem late_beats_fixed : LateBeatsFixed := by
  intro p k q _ hp hk hq
  rw [(late_reads p k q).2]
  have p3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  set x : ℝ := (p : ℝ)⁻¹ with hxd
  have hx0 : 0 < x := by positivity
  have hx : x ≤ 1 / 3 := by rw [hxd]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  set e : ℝ := x ^ k with hed
  have he0 : 0 < e := pow_pos hx0 k
  have he : e ≤ x := pow_le_of_le_one hx0.le (by linarith) (by omega)
  have hpow : (1 - e) ^ (q + 1) ≤ (1 - e) ^ 2 := pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  have h2 : (1 - x) * (1 - (1 - e) ^ 2) ≤ (1 - x) * (1 - (1 - e) ^ (q + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [mul_pos he0 he0, mul_pos he0 hx0]
end Common.Threshold.Late

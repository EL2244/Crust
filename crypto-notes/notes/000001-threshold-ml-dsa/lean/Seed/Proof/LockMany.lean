import Seed.Proof.LockManySim
import Seed.Proof.LockAdaptive
/-! # Many messages and rows cost Q times the number of keyed rows, exactly -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Many
open Classical Common Finset Seed.Keys Seed.Timelock Late
open scoped ENNReal
variable {S U V P K Y Lb C : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) (keyed : V → Prop) {Q : ℕ}
  (𝒜 : Prog (p.ManyCall K Lb C) (ManyCall.Reply Y) Bool)

/-- A run of the game with many messages, and a run of the reduction in the lock. -/
def manyRun (side : Fin Q → Bool) (c : p.ManyDraws K Y Lb C Q) : PMF (Bool × p.ManyState K Lb C) :=
  lawWith (fun x σ => .pure (manyHost k keyed side c x σ)) 𝒜 {}
def oneRun (i : Fin Q) (g : S × V) (d : p.LockDraws K Y Lb C) (e : OwnDraws p Y Q) :
    PMF ((Bool × p.ManyState K Lb C) × p.LockState K Lb) :=
  lawWith (lockHost k keyed d) (𝒜.serve (oneHost k keyed i g e) {}) {}

/-- The runs in which challenge i goes to g have one law in both games. -/
theorem guess_eq (i : Fin Q) {g : S × V} (hk : keyed g.2) (d : p.LockDraws K Y Lb C) (e : OwnDraws p Y Q)
    (F : Bool → Prop) : Common.mean (oneRun k keyed 𝒜 i g d e) (fun r => ind (Hit i g r.1.2 ∧ F r.1.1)) =
      Common.mean (manyRun k keyed 𝒜 (sideAt i d.2.2.2.1) (merge i g d e)) fun r => ind (Hit i g r.2 ∧ F r.1) := by
  rw [oneRun, mean_lawWith_serve]
  refine Tree.mean_until (Rel := fun u σ => u.1 = σ ∧ Rel k keyed i g d σ u.2) (D₁ := fun u => Dead i g u.1)
    (D₂ := Dead i g) (fun x u hu r hr => ?_) (fun x σ hσ r hr => ?_) (fun r hr => ind_neg fun e => hr.1 e.1)
    (fun r hr => ind_neg fun e => hr.1 e.1) (fun y u σ h => by rw [← h.1]) (fun x u σ h => ?_) 𝒜 _ _ ?_
  · obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact hu.next (next_one k d e x _ _ r' hr')
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]
    exact hσ.next (next_many _ _ x σ)
  · obtain ⟨σ', t⟩ := u
    obtain ⟨rfl, h⟩ := h
    rcases sim_step k d e hk h x with ⟨h1, h2⟩ | ⟨t', e1, hr⟩
    · refine .inl ⟨fun r hr => ?_, fun r hr => ?_⟩
      · obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact h1 r' hr'
      · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h2
    · exact .inr ⟨_, (_, t'), _, by rw [under, e1, PMF.pure_map]; rfl, rfl, rfl, hr⟩
  · by_cases hs : Safe ({} : p.State K) g.1 g.2 true
    · exact .inl ⟨rfl, inv_init, ⟨∅, ∅, rfl, subset_rfl, notMem_empty _, hs, rfl, .inl ⟨rfl, rfl⟩⟩,
        fun m => absurd m (notMem_empty _), .inl (Nat.zero_le _), fun _ => .inl rfl, fun _ m => by cases m⟩
    · have : Dead i g ({} : p.ManyState K Lb C) := ⟨by simp [Hit], .inr ⟨notMem_empty _, .inr hs⟩⟩
      exact .inr ⟨this, this⟩

/-- The runs with at most i challenges read no side from i on. -/
theorem short_eq {side side' : Fin Q → Bool} {i : ℕ} (hs : ∀ j : Fin Q, j.val < i → side j = side' j)
    (c : p.ManyDraws K Y Lb C Q) (F : Bool → Prop) :
    Common.mean (manyRun k keyed 𝒜 side c) (fun r => ind (r.2.sent.length ≤ i ∧ F r.1)) =
      Common.mean (manyRun k keyed 𝒜 side' c) fun r => ind (r.2.sent.length ≤ i ∧ F r.1) := by
  have keep : ∀ (side : Fin Q → Bool) x (σ : p.ManyState K Lb C), i < σ.sent.length →
      ∀ r ∈ (PMF.pure (manyHost k keyed side c x σ)).support, i < r.2.sent.length := fun side x σ h r hr => by
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    exact h.trans_le (next_many side c x σ).length_le
  refine Tree.mean_until (Rel := fun σ σ' => σ = σ' ∧ σ.sent.length ≤ i) (D₁ := fun σ => i < σ.sent.length)
    (D₂ := fun σ => i < σ.sent.length) (keep _) (keep _) (fun r hr => ind_neg fun e => hr.not_ge e.1)
    (fun r hr => ind_neg fun e => hr.not_ge e.1) (fun y σ σ' h => by rw [h.1]) (fun x σ σ' h => ?_) 𝒜 _ _
    (.inl ⟨rfl, Nat.zero_le _⟩)
  obtain ⟨rfl, h⟩ := h
  rcases side_step (k := k) (keyed := keyed) hs c x h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h1,
      fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h2⟩
  · exact .inr ⟨_, _, _, rfl, by rw [h1]; rfl, rfl, h2⟩

variable [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
  [Fintype C] [Fintype Lb]

theorem ind_split {σ : p.ManyState K Lb C} (h : Inv keyed σ) (i : ℕ) (F : Prop) :
    ind F = ind (σ.sent.length ≤ i ∧ F) + ∑ g : KeyedRow S keyed, ind (Hit i g.1 σ ∧ F) := by
  by_cases hi : σ.sent.length ≤ i
  · rw [sum_eq_zero fun g _ => ind_neg fun e => by simp [Hit, List.getElem?_eq_none hi] at e, add_zero]
    exact ind_congr (by simp [hi])
  · have hi' := not_le.1 hi
    have hz := (h.tests _ (h.rows _ (List.getElem_mem hi'))).1
    rw [ind_neg (p := σ.sent.length ≤ i ∧ F) fun e => hi e.1, zero_add, sum_eq_single ⟨_, hz⟩]
    · exact ind_congr (by simp [Hit, List.getElem?_eq_getElem hi'])
    · refine fun g _ hne => ind_neg fun e => hne (Subtype.ext ?_)
      simpa [Hit, List.getElem?_eq_getElem hi', eq_comm] using e.1
    · simp

/-- The chance of an event on the result and the last state, with the sides fixed. -/
def rate (side : Fin Q → Bool) (E : Bool → p.ManyState K Lb C → Prop) : ℝ≥0∞ :=
  Common.mean (unif (p.ManyDraws K Y Lb C Q)) fun c => Common.mean (manyRun k keyed 𝒜 side c) fun r => ind (E r.1 r.2)
theorem rate_ne_top (side : Fin Q → Bool) (E : Bool → p.ManyState K Lb C → Prop) : rate k keyed 𝒜 side E ≠ ⊤ :=
  mean_ne_top _ fun _ => mean_ind_le_one _ _
theorem rate_split (side : Fin Q → Bool) (i : ℕ) (F : Bool → Prop) : (rate k keyed 𝒜 side fun b _ => F b).toReal =
    (rate k keyed 𝒜 side fun b σ => σ.sent.length ≤ i ∧ F b).toReal +
      ∑ g : KeyedRow S keyed, (rate k keyed 𝒜 side fun b σ => Hit i g.1 σ ∧ F b).toReal := by
  rw [← ENNReal.toReal_sum fun _ _ => rate_ne_top k keyed 𝒜 _ _, ← ENNReal.toReal_add (rate_ne_top k keyed 𝒜 _ _)
    (ENNReal.sum_ne_top.2 fun _ _ => rate_ne_top k keyed 𝒜 _ _)]
  congr 1
  unfold rate
  rw [← mean_sum, ← mean_add]
  refine mean_congr _ fun c _ => ?_
  rw [← mean_sum, ← mean_add]
  refine mean_congr _ fun r hr => ind_split keyed (lawWith_inv (Inv := Inv keyed) (fun x σ h r hr => ?_) 𝒜 inv_init r hr) i _
  rw [(PMF.mem_support_pure_iff _ _).1 hr]
  exact h.next (next_many side c x σ)
theorem rate_bit (side : Fin Q → Bool) (E : p.ManyState K Lb C → Prop) :
    (rate k keyed 𝒜 side fun _ σ => E σ ∧ True).toReal = (rate k keyed 𝒜 side fun b σ => E σ ∧ b = true).toReal +
      (rate k keyed 𝒜 side fun b σ => E σ ∧ b = false).toReal := by
  rw [← ENNReal.toReal_add (rate_ne_top k keyed 𝒜 _ _) (rate_ne_top k keyed 𝒜 _ _)]
  congr 1
  unfold rate
  rw [← mean_add]
  refine mean_congr _ fun c _ => ?_
  rw [← mean_add]
  refine mean_congr _ fun r _ => ?_
  by_cases hE : E r.2 <;> cases r.1 <;> simp [hE, ind]
theorem rate_true (side : Fin Q → Bool) : (rate k keyed 𝒜 side fun _ _ => True).toReal = 1 := by
  simp only [rate, ind_pos trivial, mean_const, ENNReal.toReal_one]

/-- The draws of the lock and of the reduction are the bit, this game's draws, and three values that it does not read. -/
def regroup (i : Fin Q) (g : S × V) : p.LockDraws K Y Lb C × OwnDraws p Y Q ≃
    (Bool × p.ManyDraws K Y Lb C Q) × Word × (S → U → p.Head → Y) × ((Fin 205 → Zp) → Word) where
  toFun z := ((z.1.2.2.2.1, merge i g z.1 z.2), z.2.1 i, z.1.1.seed, z.2.2.2 g.1 g.2)
  invFun y := (({ y.1.2.game with seed := y.2.2.1 }, y.1.2.rows, y.1.2.coins i, y.1.1, y.1.2.tag, y.1.2.mask,
    y.1.2.reject g.1 g.2), Function.update y.1.2.coins i y.2.1, y.1.2.game.seed,
    fun s v => if (s, v) = g then y.2.2.2 else y.1.2.reject s v)
  left_inv := by
    rintro ⟨⟨ω, rows, m, β, T₁, T₂, T₃⟩, e₁, e₂, e₃⟩
    simp only [merge, Function.update_self, if_true, Function.update_idem, Function.update_eq_self]
    congr 3
    funext s v
    split_ifs with h
    · rw [← h]
    · rfl
  right_inv := by
    rintro ⟨⟨β, ⟨ω, rows, ms, T₁, T₂, T₃⟩⟩, w, sd, rj⟩
    simp only [merge, Function.update_self, if_true, Function.update_idem, Function.update_eq_self]
    congr 3
    funext s v
    split_ifs with h
    · rw [← h]
    · rfl

theorem mean_merge (i : Fin Q) (g : S × V) (F : Bool → p.ManyDraws K Y Lb C Q → ℝ≥0∞) :
    (Common.mean (unif (p.LockDraws K Y Lb C)) fun d => Common.mean (unif (OwnDraws p Y Q)) fun e =>
      F d.2.2.2.1 (merge i g d e)) = (Common.mean (unif (p.ManyDraws K Y Lb C Q)) (F true) +
        Common.mean (unif (p.ManyDraws K Y Lb C Q)) (F false)) / 2 := by
  have : Finite (S → U → p.Head → Y) := Pi.finite
  let I : Fintype (Word × (S → U → p.Head → Y) × ((Fin 205 → Zp) → Word)) := .ofFinite _
  rw [← mean_unif_prod fun z : p.LockDraws K Y Lb C × OwnDraws p Y Q => F z.1.2.2.2.1 (merge i g z.1 z.2)]
  refine (mean_unif_congr (regroup i g) fun y => F y.1.1 y.1.2).trans ?_
  rw [mean_unif_prod]
  simp only [mean_const]
  rw [mean_unif_prod, mean_unif, Fintype.sum_bool, Fintype.card_bool]
  rfl

/-- The chance that the reduction with the pick, guess and coin c wins. -/
def wins (c : (Fin Q × KeyedRow S keyed) × Bool) : ℝ≥0∞ :=
  Common.mean (unif (p.LockDraws K Y Lb C)) fun d => Common.mean (unif (OwnDraws p Y Q)) fun e =>
    Common.mean (oneRun k keyed 𝒜 c.1.1 c.1.2.1 d e) fun r =>
      ind ((if r.1.2.sent[c.1.1.val]?.map (·.1) = some c.1.2.1 then r.1.1 else c.2) = d.2.2.2.1)
theorem wins_ne_top (c : (Fin Q × KeyedRow S keyed) × Bool) : wins k keyed 𝒜 c ≠ ⊤ :=
  mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _

theorem wins_pair (i : Fin Q) (g : KeyedRow S keyed) :
    (wins k keyed 𝒜 ((i, g), true)).toReal + (wins k keyed 𝒜 ((i, g), false)).toReal +
      ((rate k keyed 𝒜 (sideAt i true) fun _ σ => Hit i g.1 σ ∧ True).toReal +
        (rate k keyed 𝒜 (sideAt i false) fun _ σ => Hit i g.1 σ ∧ True).toReal) / 2 =
      (rate k keyed 𝒜 (sideAt i true) fun b σ => Hit i g.1 σ ∧ b = true).toReal +
        (rate k keyed 𝒜 (sideAt i false) fun b σ => Hit i g.1 σ ∧ b = false).toReal + 1 := by
  have h1 := mean_merge i g.1 fun β c => Common.mean (manyRun k keyed 𝒜 (sideAt i β) c) fun r => ind (Hit i g.1 r.2 ∧ True)
  have h2 := mean_merge i g.1 fun β c =>
    Common.mean (manyRun k keyed 𝒜 (sideAt i β) c) fun r => ind (Hit i g.1 r.2 ∧ r.1 = β)
  have h3 : wins k keyed 𝒜 ((i, g), true) + wins k keyed 𝒜 ((i, g), false) +
      ((rate k keyed 𝒜 (sideAt i true) fun _ σ => Hit i g.1 σ ∧ True) +
        rate k keyed 𝒜 (sideAt i false) fun _ σ => Hit i g.1 σ ∧ True) / 2 =
      2 * (((rate k keyed 𝒜 (sideAt i true) fun b σ => Hit i g.1 σ ∧ b = true) +
        rate k keyed 𝒜 (sideAt i false) fun b σ => Hit i g.1 σ ∧ b = false) / 2) + 1 := by
    unfold rate
    rw [← h1, ← h2, wins, wins, ← mean_add, ← mean_add, ← mean_mul, ← mean_add_const]
    refine mean_congr _ fun d _ => ?_
    rw [← mean_add, ← mean_add, ← mean_mul, ← mean_add_const]
    refine mean_congr _ fun e _ => ?_
    rw [← guess_eq k keyed 𝒜 i g.2 d e fun _ => True, ← guess_eq k keyed 𝒜 i g.2 d e (· = d.2.2.2.1), ← mean_add,
      ← mean_add, ← mean_mul, ← mean_add_const]
    refine mean_congr _ fun r _ => ?_
    by_cases hn : Hit i g.1 r.1.2
    · simp only [show _ = _ from hn, hn, if_true, true_and, ind_pos trivial, two_mul]
    · cases d.2.2.2.1 <;> simp [show ¬ _ = _ from hn, hn, ind]
  rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top] at h3
  have f := rate_ne_top (Q := Q) k keyed 𝒜
  have w := wins_ne_top (Q := Q) k keyed 𝒜
  have h4 := congrArg ENNReal.toReal h3
  rwa [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨w _, w _⟩) (ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨f _ _, f _ _⟩)
    two_ne_zero), ENNReal.toReal_add (w _) (w _), ENNReal.toReal_div, ENNReal.toReal_add (f _ _) (f _ _),
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨f _ _, f _ _⟩) ENNReal.one_ne_top, ENNReal.toReal_add (f _ _) (f _ _),
    ENNReal.toReal_ofNat, ENNReal.toReal_one] at h4

variable (Q) in
/-- The chance of the answer true when the first j challenges seal the second message. -/
def stage (j : ℕ) : ℝ := (rate k keyed 𝒜 (fun x : Fin Q => decide (x.val < j)) fun b _ => b = true).toReal

theorem wins_pick (i : Fin Q) :
    ∑ g : KeyedRow S keyed, ((wins k keyed 𝒜 ((i, g), true)).toReal + (wins k keyed 𝒜 ((i, g), false)).toReal) =
      stage k keyed Q 𝒜 (i + 1) - stage k keyed Q 𝒜 i + Fintype.card (KeyedRow S keyed) := by
  have s1 : sideAt i true = fun x : Fin Q => decide (x.val < i + 1) := funext fun x => by
    by_cases h : x = i
    · simp [sideAt, h]
    · have := Fin.val_ne_of_ne h
      simp only [sideAt, h, if_false, decide_eq_decide]; omega
  have s0 : sideAt i false = fun x : Fin Q => decide (x.val < i) := funext fun x => by
    by_cases h : x = i <;> simp [sideAt, h]
  have short : ∀ F : Bool → Prop, (rate k keyed 𝒜 (sideAt i true) fun b σ => σ.sent.length ≤ i ∧ F b) =
      rate k keyed 𝒜 (sideAt i false) fun b σ => σ.sent.length ≤ i ∧ F b := fun F =>
    mean_congr _ fun c _ => short_eq k keyed 𝒜 (fun j hj => by simp [sideAt, (Fin.ne_of_lt hj : j ≠ i)]) c F
  have h := sum_congr rfl fun g (_ : g ∈ univ) => wins_pair k keyed 𝒜 i g
  have a1 := rate_split k keyed 𝒜 (sideAt i true) i (· = true)
  have a2 := rate_split k keyed 𝒜 (sideAt i false) i (· = false)
  have a3 := rate_split k keyed 𝒜 (sideAt i true) i fun _ => True
  have a4 := rate_split k keyed 𝒜 (sideAt i false) i fun _ => True
  have a5 := rate_bit k keyed 𝒜 (sideAt i false) fun σ => σ.sent.length ≤ i
  have a6 := rate_bit k keyed 𝒜 (sideAt i false) fun _ => True
  rw [short] at a1 a3
  rw [rate_true] at a3 a4
  simp only [true_and, rate_true] at a6
  simp only [sum_add_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_one] at h ⊢
  rw [stage, stage, ← s1, ← s0]
  linarith

theorem manyWin_eq : manyWin k keyed Q 𝒜 = (stage k keyed Q 𝒜 Q + 1 - stage k keyed Q 𝒜 0) / 2 := by
  have a := rate_bit k keyed 𝒜 (fun _ : Fin Q => false) fun _ => True
  simp only [true_and, rate_true] at a
  have f := rate_ne_top (Q := Q) k keyed 𝒜
  have e : manyWin k keyed Q 𝒜 = (((rate k keyed 𝒜 (fun _ : Fin Q => true) fun b _ => b = true) +
      rate k keyed 𝒜 (fun _ : Fin Q => false) fun b _ => b = false) / 2).toReal := by
    rw [manyWin, chance_mean, mean_unif_prod, mean_comm, mean_unif, Fintype.sum_bool, Fintype.card_bool]
    rfl
  rw [e, ENNReal.toReal_div, ENNReal.toReal_add (f _ _) (f _ _), ENNReal.toReal_ofNat, stage, stage]
  simp only [Fin.is_lt, decide_true, Nat.not_lt_zero, decide_false]
  linarith

variable [NeZero Q] [Nonempty (KeyedRow S keyed)]
theorem lockWin_eq : lockWin k keyed (toOne k keyed Q 𝒜) =
    (Common.mean (unif ((Fin Q × KeyedRow S keyed) × Bool)) (wins k keyed 𝒜)).toReal := by
  rw [lockWin, chance_mean]
  congr 1
  unfold wins toOne
  rw [mean_comm]
  congr 1
  funext d
  rw [mean_lawWith_sample_seq]
  congr 1
  funext c
  rw [mean_lawWith_sample_seq]
  congr 1
  funext e
  rw [mean_lawWith_seq]
  simp only [mean_lawWith_pure]
  rfl

theorem claim : p.ManyClaim K Y Lb k keyed Q := fun 𝒜 => by
  have hQ : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne Q)
  have hR : (Fintype.card (KeyedRow S keyed) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [manyWin_eq, lockWin_eq, mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun c _ => wins_ne_top k keyed 𝒜 c,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, wins_pick]
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_bool, ENNReal.toReal_natCast]
  rw [Fin.sum_univ_eq_sum_range (fun j => stage k keyed Q 𝒜 (j + 1) - stage k keyed Q 𝒜 j) Q, sum_range_sub]
  push_cast
  field_simp
  ring
end Seed.Setup.Many

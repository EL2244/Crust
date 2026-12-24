import ExactSeeds.Proof.GuessPlan
/-! # The rate at which a simulated attempt shows an answer of the stock signer -/
noncomputable section
namespace ExactSeeds.Proof.Guess
open Classical ExactSeeds.Online
open Common.Regularity (fine)
open Common hiding law
open Finset hiding image
open LowerBounds.Exact hiding simulate attempt
open scoped BigOperators ENNReal
variable (H : Bytes → Out)

/-- The signature or refusal of a stock pass on the nonce `y`. -/
def sigOn (A : Mat) (s : Pair) (mu : Bytes) (y : Vec 5 ℤ) : Option Sig := (keyedOut H A s mu (modq y)).2
/-- The plan that is read off a signature. -/
def planOf (A : Mat) (t : Vec 6 Fq) (σ : Sig) : Plan :=
  let c := sampleInBall (H σ.ct)
  let r := A.app σ.z - scale c t
  ⟨tops r, c, none, none, fun k => kappa (r k), some σ⟩
theorem accepted_fixed (A : Mat) (t : Vec 6 Fq) (σ : Sig) : accepted (fixedHash H) A t σ = pure (planOf H A t σ) := rfl

theorem mean_law_bind {α β : Type} (p : Plain α) (f : α → Plain β) (φ : β → ℝ≥0∞) :
    mean (law (p >>= f)) φ = mean (law p) fun a => mean (law (f a)) φ := by rw [law_bind, mean_bind]
theorem mean_law_pure {β : Type} (b : β) (φ : β → ℝ≥0∞) : mean (law (pure b : Plain β)) φ = φ b := by rw [law_pure, mean_pure]
theorem mean_first {α : Type} (p : Plain (Option α)) (n : ℕ) (γ : α → ℝ≥0∞) :
    mean (law (firstSome p n)) (fun o => o.elim 0 γ) = (∑ j ∈ range n, law p none ^ j) * mean (law p) fun o => o.elim 0 γ := by
  simp only [mean, tsum_option, first_some_eq, Option.elim_none, Option.elim_some, mul_zero, zero_add, mul_assoc,
    ENNReal.tsum_mul_left]

theorem pick_eq {α : Type} {P Q : Prop} [Decidable P] [Decidable Q] {x y p : α}
    (h : (if P then some x else if Q then some y else none) = some p) : x = p ∨ y = p := by
  split_ifs at h
  exacts [.inl (Option.some.inj h), .inr (Option.some.inj h)]
/-- A view that is not accepted holds no signature. -/
theorem round_unsigned (S : Setting) (t : Vec 6 Fq) (mu : Bytes) {φ : Plan → ℝ≥0∞} (h : ∀ p, p.sig = none → φ p = 0) :
    mean (law (refusedRound (fixedHash H) S t mu)) (fun o => o.elim 0 φ) = 0 := by
  refine le_antisymm ?_ zero_le
  unfold refusedRound
  rw [mean_law_bind]
  refine mean_le _ fun x _ => ?_
  rw [mean_law_bind]
  refine mean_le _ fun c _ => ?_
  dsimp only
  rw [mean_law_bind]
  refine mean_le _ fun bit _ => ?_
  rw [mean_law_pure]
  generalize hv : Option.filter _ _ = o
  cases o with
  | none => exact le_rfl
  | some p =>
    rcases pick_eq (Option.filter_eq_some_iff.1 hv).1 with rfl | rfl <;> exact (h _ rfl).le
theorem refused_unsigned (S : Setting) (t : Vec 6 Fq) (mu : Bytes) {φ : Plan → ℝ≥0∞} (h : ∀ p, p.sig = none → φ p = 0) :
    mean (law (refused (fixedHash H) S t mu)) φ = 0 := by
  rw [refused, law_map, mean_map]
  refine (mean_congr _ (g' := fun o => o.elim 0 φ) fun o _ => ?_).trans ?_
  · cases o with
    | none => exact h _ rfl
    | some p => rfl
  · rw [mean_first, round_unsigned H S t mu h, mul_zero]

/-- The weight of one stock pass in the answer of a simulated attempt. -/
def rate (L : ℕ) (A : Mat) (s : Pair) (mu : Bytes) : ℝ≥0∞ :=
  law (firstSome (round (fixedHash H) L (image A s) mu) 300) (some true) *
    ∑ j ∈ range (L + 1), law (sigOn H A s mu <$> sample (nonce 5)) none ^ j

theorem mean_planLaw (S : Setting) (L : ℕ) (a : Rho × Mat) (s : Pair) (msg : Bytes) {φ : Plan → ℝ≥0∞}
    (h : ∀ p, p.sig = none → φ p = 0) :
    mean (planLaw H S L a (image a.2 s) (Stock.sign (fixedHash H) 55 (L + 1) a s) msg) φ =
      rate H L a.2 s (muOf H a (image a.2 s) msg) * mean (nonce 5) fun y =>
        (sigOn H a.2 s (muOf H a (image a.2 s) msg) y).elim 0 fun σ => φ (planOf H a.2 (image a.2 s) σ) := by
  have e (o : Option Sig) : mean (law (o.elim (refused (fixedHash H) S (image a.2 s) (muOf H a (image a.2 s) msg))
      (accepted (fixedHash H) a.2 (image a.2 s)))) φ = o.elim 0 fun σ => φ (planOf H a.2 (image a.2 s) σ) := by
    cases o with
    | none => exact refused_unsigned H S _ _ h
    | some σ => exact mean_law_pure _ _
  have e1 : planLaw H S L a (image a.2 s) (Stock.sign (fixedHash H) 55 (L + 1) a s) msg =
      law (firstSome (round (fixedHash H) L (image a.2 s) (muOf H a (image a.2 s) msg)) 300 >>= fun z =>
        (if z = some true then Stock.sign (fixedHash H) 55 (L + 1) a s msg else pure none) >>= fun o =>
          o.elim (refused (fixedHash H) S (image a.2 s) (muOf H a (image a.2 s) msg))
            (accepted (fixedHash H) a.2 (image a.2 s))) := by
    rw [planLaw, ← law_map]
    refine congrArg law ?_
    show (Prod.snd <$> (firstSome _ 300 >>= _)) = _
    rw [prog_map_eq, prog_bind_assoc]
    refine congrArg _ (funext fun z => ?_)
    split <;> simp only [prog_bind_assoc, prog_pure_bind, prog_bind_pure] <;> rfl
  rw [e1, mean_law_bind, rate, mul_assoc, ← mean_ind_eq, ← mean_mul_const]
  refine congrArg _ (funext fun z => ?_)
  rw [mean_law_bind]
  simp only [e]
  split_ifs with c
  · rw [ind_pos c, one_mul, sign_eq, mean_first]
    refine congrArg₂ _ rfl ?_
    rw [law_map, law_sample, mean_map]
    rfl
  · rw [ind_neg c, zero_mul, mean_law_pure]
    rfl

theorem rate_le (L : ℕ) (A : Mat) (s : Pair) (mu : Bytes) : rate H L A s mu ≤ L + 1 := by
  refine (mul_le_of_le_one_left' (PMF.coe_le_one _ _)).trans ?_
  refine (sum_le_sum fun i _ => pow_le_one₀ zero_le (PMF.coe_le_one _ _)).trans ?_
  simp

theorem rate_arith {τ ρ x p a f : ℝ} (τ0 : 0 ≤ τ) (ρ0 : 0 ≤ ρ) (x0 : 0 ≤ x) (xp : x ≤ p) (f0 : 0 ≤ f)
    (gap : 1 - p ≤ 1 - a + f / 2) (h : (1 ≤ ρ ∧ ρ * p ≤ a) ∨ (ρ ≤ 1 ∧ a ≤ ρ * p)) : (1 - τ) * ρ * x ≤ x + f / 2 := by
  have t0 := mul_nonneg τ0 (mul_nonneg ρ0 x0)
  rcases h with h | h
  · nlinarith [mul_le_mul_of_nonneg_left xp (sub_nonneg.2 h.1), h.2]
  · nlinarith [mul_le_mul_of_nonneg_right h.1 x0]

/-- A part of the passes that sign is shown with its own chance, up to half the irregularity of the matrix. -/
theorem rate_mul_le (L : ℕ) {A : Mat} {s : Pair} (mu : Bytes) (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4) {X : ℝ≥0∞}
    (hX : X ≤ mean (nonce 5) fun y => ind (sigOn H A s mu y ≠ none)) :
    rate H L A s mu * X ≤ X + .ofReal (fine A / 2) := by
  let box : Plain (Vec 5 ℤ) := sample (nonce 5)
  let p := chanceOf (LowerBounds.Exact.attempt (fixedHash H) A s mu) fun r => Passes r.1.2.2
  let av := chanceOf (LowerBounds.Exact.simulate (fixedHash H) (image A s) mu) fun v => Passes v.2.2
  have hchance : p = chanceOf box fun b => Passes (keyedOut H A s mu (modq b)).1.2.2 := by
    simp only [p, chanceOf, attempt_bind]
    rfl
  have ep : pr (sigOn H A s mu <$> box) none = 1 - p := by
    rw [hchance, ← chanceOf_not]
    refine pr_none fun b => ?_
    simp only [sigOn, keyedOut]
    split_ifs with h <;> simp [h]
  have gap : 1 - p ≤ 1 - av + fine A / 2 := by
    rw [← chanceOf_not, ← chanceOf_not]
    exact one_test H k1 k2 fun v => pure (@decide (¬ Passes v.2.2) (propDecidable _))
  have X1 : X + law (sigOn H A s mu <$> box) none ≤ 1 := by
    rw [law_map, law_sample, ← mean_ind_eq, mean_map, ← mean_ind_add_not (nonce 5) fun y => sigOn H A s mu y = none, add_comm]
    exact add_le_add le_rfl hX
  have Xt : X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans X1)
  have xp : X.toReal ≤ p := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top X1
    rw [ENNReal.toReal_add Xt (PMF.apply_ne_top _ _), ENNReal.toReal_one] at this
    change _ + pr _ _ ≤ _ at this
    linarith
  obtain ⟨τ, τ0, -, hc⟩ := draw_law (L := L) (run := allFail (fixedHash H) (image A s) mu) (allFail_true H _ mu) 300
  have a0 : 0 ≤ av := (Pr'_range _).1
  have a1 : av ≤ 1 := (Pr'_range _).2
  have p0 : 0 ≤ p := (Pr'_range _).1
  have p1 : p ≤ 1 := (Pr'_range _).2
  have pos : 0 < ∑ i ∈ range (L + 1), (1 - av) ^ i :=
    sum_pos' (fun i _ => pow_nonneg (by linarith) _) ⟨0, mem_range.2 L.succ_pos, by simp⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ * ∑ i ∈ range (L + 1), (1 - av) ^ i = ∑ i ∈ range (L + 1), (1 - p) ^ i :=
    ⟨_, div_mul_cancel₀ _ pos.ne'⟩
  have sp : 0 ≤ ∑ i ∈ range (L + 1), (1 - p) ^ i := sum_nonneg fun i _ => pow_nonneg (by linarith) _
  have ρ0 : 0 ≤ ρ := le_of_mul_le_mul_right (by linarith) pos
  have rt : rate H L A s mu ≠ ⊤ := ne_top_of_le_ne_top (by simp) (rate_le H L A s mu)
  have er : (rate H L A s mu).toReal = (1 - τ) * ρ := by
    rw [rate, ENNReal.toReal_mul, ENNReal.toReal_sum fun j _ => ENNReal.pow_ne_top (PMF.apply_ne_top _ _)]
    simp only [ENNReal.toReal_pow]
    change pr (firstSome (roundOf (allFail (fixedHash H) (image A s) mu) L) 300) (some true) *
      ∑ j ∈ range (L + 1), pr (sigOn H A s mu <$> box) none ^ j = _
    rw [ep, ← hρ, ← hc]; ring
  refine le_add_ofReal (ENNReal.mul_ne_top rt Xt) Xt ?_
  rw [ENNReal.toReal_mul, er]
  exact rate_arith τ0 ρ0 ENNReal.toReal_nonneg xp (Common.Regularity.Main.meanFine.1 A) gap (between p0 p1 a0 a1 L hρ)
end ExactSeeds.Proof.Guess

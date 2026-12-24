import LatticeFold.ViewPins
import LatticeFold.Parameters
/-! The statements on views: the theorem, the lemma on the planted key, and statements that pin the game. -/
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Cyc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {X Lb O : Type}
  [Fintype X] [Fintype O]
  {R Rp : Type} [CommRing R] [CommRing Rp] [Fintype Rp] {p h f Q : ℕ} (c : Cyc R Rp p h f Q) {m n t k : ℕ} {γ : ℝ}
  (χ : Noise γ) (P : Par p h Q t γ)

/-- Views collapse.  If ε bounds the advantage of each reduction against Module-LWE, then √F′ ≤ √(F + α) + φ with
α = kf(2tε + 1/Q), φ = kf√(2ψ) and ψ = 2(tε + e^(−u)) + δ. -/
theorem views_collapse (𝒜 : Attack R Rp E X m n t k) (ok : 𝒜.Ok) (hτ : 𝒜.τ = P.τ) (hβ : 𝒜.β = P.β)
    (hl : c.Short P.lam) {ε : ℝ} (ε0 : 0 ≤ ε) (hA : ∀ j < k, ∀ s e r, c.advM χ (c.reduction χ 𝒜 P.ϱ1 j s e r) ≤ ε) :
    √(c.world1 𝒜) ≤ √(c.world0 𝒜 + k * f * (2 * t * ε + 1 / Q))
      + k * f * √(2 * (2 * (t * ε + Real.exp (-P.u)) + P.δ)) :=
  c.views_core χ 𝒜 P ok hτ hβ hl ε0 hA

/-- The planted key.  There is a set Z of basis states, fixed by the secrets of the key, such that all openings of one
U outside Z agree on slot s of ℓ·W⁽¹⁾, and the register at moment j has weight at most ψ on Z. -/
theorem planted_key (𝒜 : Attack R Rp E X m n t k) (ok : 𝒜.Ok) (hτ : 𝒜.τ = P.τ) (hβ : 𝒜.β = P.β)
    (hl : c.Short P.lam) (j : ℕ) (s : Fin f) {ε : ℝ} (hA : ∀ r, c.advM χ (c.reduction χ 𝒜 P.ϱ1 j s 2 r) ≤ ε) :
    ∃ Z : (Fin t → Row χ h m n) → (Fin t → Row χ h m n) → (Fin t → c.F s) → X → Prop,
      (∀ A σ0 σ1 Δ l U x y K, K = key A ((fun r => c.smp χ A (σ0 r)) + c.plant χ A σ1 s Δ l) →
        c.valid 𝒜 K U x → c.valid 𝒜 K U y → ¬ Z σ0 σ1 Δ x → ¬ Z σ0 σ1 Δ y →
        c.dot s l (c.view (𝒜.op x)) = c.dot s l (c.view (𝒜.op y))) ∧
      c.overK χ s (fun K σ0 σ1 Δ _ => ((𝒜.a K).cut j (Z σ0 σ1 Δ)).val (c.valid 𝒜 K) (c.hyb 𝒜 (j * f + s)) 𝒜.ψ)
        ≤ 2 * (t * ε + Real.exp (-P.u)) + P.δ :=
  c.planted_core χ 𝒜 P ok hτ hβ hl j s hA

/-- The game gives probabilities, and so does every reduction on every challenge. -/
theorem view_probabilities (𝒜 : Attack R Rp E X m n t k) (ok : 𝒜.Ok) :
    (∀ (g : ℕ → X → O) A, 0 ≤ c.run 𝒜 g A ∧ c.run 𝒜 g A ≤ 1) ∧
    ∀ ϱ1 j s e r A b, 0 ≤ c.reduction χ 𝒜 ϱ1 j s e r A b ∧ c.reduction χ 𝒜 ϱ1 j s e r A b ≤ 1 :=
  ⟨c.run_unit 𝒜 ok, c.reduction_unit χ 𝒜 ok⟩

/-- The challenger.  A superposition of two valid values, sent at any moment j, is noticed with probability 1/2 exactly
when the measurement tells them apart; an invalid register gives 0; a moment may pass unused; and a measurement that
tells no two valid values apart at the moments below k gives the same game as the trivial measurement. -/
theorem challenger_pinned (V : Lb → X → Prop) (g : ℕ → X → O) :
    (∀ u x y j, x ≠ y → (pairAdv u x y j).Ok ∧ ‖cat 1 x y‖ ^ 2 = 1 ∧
      (V u x → V u y → (pairAdv u x y j).val V g (cat 1 x y) = if g j x = g j y then 0 else 1 / 2) ∧
      ((∀ z, ¬ V u z) → ∀ v, (pairAdv u x y j).val V g v = 0)) ∧
    (∀ k (a : Adv E X Lb k), a.Ok → a.wait.Ok ∧ ∀ v, a.wait.val V g v = a.val V g v) ∧
    ∀ k (a : Adv E X Lb k), (∀ j < k, ∀ u x y, V u x → V u y → g j x = g j y) →
      ∀ v, a.val V g v = a.val V (fun _ _ => ()) v :=
  ⟨fun u _ _ j ne => ⟨pairAdv_ok u ne j, cat_norm (one_pow 2) ne, fun a b => pairAdv_val g ne a b j,
      fun a => pairAdv_invalid g _ _ a j⟩,
    fun _ a ok => ⟨Adv.wait_ok ok, a.wait_val g⟩, fun _ a e => a.congr fun j l u x y p q => iff_of_true (e j l u x y p q) rfl⟩

/-- Module-LWE.  A test that ignores the samples has advantage 0.  With rank 0 and no noise, the test b = 0 has
advantage 1 − |Rp|^(−m). -/
theorem mlwe_pinned : (∀ D : Matrix (Fin n) (Fin m) Rp → ℝ, c.advM χ (fun A _ => D A) = 0) ∧
    ((∀ a, χ.val a = 0) →
      c.advM (n := 0) χ (fun _ (b : Fin m → Rp) => if b = 0 then 1 else 0) = 1 - 1 / (Fintype.card Rp : ℝ) ^ m) :=
  ⟨c.advM_blind χ, c.advM_zero χ⟩

/-- The hypotheses can hold with ε = 0.  The attack that opens a commitment to a short z at every moment passes every
check, and all its reductions have advantage 0. -/
theorem views_honest (μ2 z : Idx m n t → R) {τ β : ℝ} (hτ : 1 ≤ 4 * τ)
    (hz : ∑ j, c.sq (cen μ2 z 1 j) ≤ 4 * (2 * β) ^ 2) (k : ℕ) : (c.honestAttack μ2 z τ β k).Ok ∧
      c.world0 (c.honestAttack μ2 z τ β k) = 1 ∧ c.world1 (c.honestAttack μ2 z τ β k) = 1 ∧
      ∀ ϱ1 j s e r, c.advM χ (c.reduction χ (c.honestAttack μ2 z τ β k) ϱ1 j s e r) = 0 :=
  c.honestAttack_spec χ μ2 z (c.sq_one.trans_le hτ) hz k

/-- The hypothesis on Module-LWE cannot be dropped.  If vectors with digits below D are short enough and outnumber the
commitments, an attack of unbounded time has F = 0 and F′ = 1/2. -/
theorem views_need_mlwe {D : ℕ} {τ β : ℝ} (D0 : 0 < D) (Dp : D ≤ p) (hτ : 1 ≤ 4 * τ)
    (hβ : ((m + (n + t)) * (2 * h) : ℕ) * (D : ℝ) ^ 2 ≤ (2 * β) ^ 2)
    (many : (Q ^ f) ^ (n + t) < D ^ ((m + (n + t)) * (2 * h))) :
    ∃ 𝒜 : Attack R Rp (EuclideanSpace ℂ (Idx m n t × Fin (2 * h) → Fin D)) (Idx m n t × Fin (2 * h) → Fin D) m n t 2,
      𝒜.Ok ∧ 𝒜.τ = τ ∧ 𝒜.β = β ∧ c.world0 𝒜 = 0 ∧ c.world1 𝒜 = 1 / 2 := by
  choose z hz using c.two_views Dp hτ hβ many
  obtain ⟨a, b⟩ := c.pairAttack_spec (U := fun A => (z A).1) (x := fun A => (z A).2.1) (y := fun A => (z A).2.2)
    (fun _ => ⟨0, D0⟩) hz
  exact ⟨_, a, rfl, rfl, b⟩

instance : Fintype (Neg (ZMod p₀) (2 ^ 5)) := Fintype.ofEquiv _ ring₀.e.symm.toEquiv

/-- The smaller parameter set, with k = 8.  Advantages of at most 2^(−40) give α ≤ 2^(−31) and φ ≤ 2^(−13). -/
theorem views_smaller (𝒜 : Attack _ _ E X 471 35 9 8) (ok : 𝒜.Ok) (hτ : 𝒜.τ = 88) (hβ : 𝒜.β = 8929000)
    (hA : ∀ j < 8, ∀ s e r, ring₀.advM binomial (ring₀.reduction binomial 𝒜 smaller.ϱ1 j s e r) ≤ 1 / 2 ^ 40) :
    √(ring₀.world1 𝒜) ≤ √(ring₀.world0 𝒜 + 1 / 2 ^ 31) + 1 / 2 ^ 13 := by
  refine (views_collapse ring₀ binomial smaller 𝒜 ok hτ hβ ring₀_short (by positivity) hA).trans
    (add_le_add (Real.sqrt_le_sqrt (add_le_add le_rfl (by norm_num))) ?_)
  have : √(2 * (2 * ((9 : ℕ) * (1 / 2 ^ 40) + Real.exp (-smaller.u)) + smaller.δ)) ≤ 1 / 2 ^ 17 :=
    (Real.sqrt_le_left (by positivity)).2 (by
      have := smaller_δ
      rw [show Real.exp (-smaller.u) = _ from exp_u]; push_cast; linarith)
  push_cast at this ⊢
  linarith

/-- The reductions carry the attack.  At the smaller parameter set, an attack of unbounded time has F = 0 and F′ = 1/2,
and some reduction for it has advantage above 2^(−12). -/
theorem views_reduction_wins : ∃ 𝒜 : Attack _ _ (EuclideanSpace ℂ (Idx 471 35 9 × Fin (2 * 2 ^ 5) → Fin 16))
      (Idx 471 35 9 × Fin (2 * 2 ^ 5) → Fin 16) 471 35 9 2,
    𝒜.Ok ∧ 𝒜.τ = smaller.τ ∧ 𝒜.β = smaller.β ∧ ring₀.world0 𝒜 = 0 ∧ ring₀.world1 𝒜 = 1 / 2 ∧
    ∃ j < 2, ∃ s e r, 1 / 2 ^ 12 < ring₀.advM binomial (ring₀.reduction binomial 𝒜 smaller.ϱ1 j s e r) := by
  obtain ⟨𝒜, ok, hτ, hβ, w0, w1⟩ := views_need_mlwe ring₀ (m := 471) (n := 35) (t := 9) (D := 16) (τ := 88) (β := 8929000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      rw [← pow_mul, ← pow_mul]
      exact (Nat.pow_lt_pow_left (show p₀ < 16 ^ 9 by norm_num) (by norm_num)).trans_le
        ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right (by norm_num) (by norm_num))))
  refine ⟨𝒜, ok, hτ, hβ, w0, w1, ?_⟩
  by_contra! hA
  have a := views_collapse ring₀ binomial smaller 𝒜 ok hτ hβ ring₀_short (by positivity) hA
  have b : √(2 * (2 * ((9 : ℕ) * (1 / 2 ^ 12) + Real.exp (-smaller.u)) + smaller.δ)) ≤ 1 / 10 :=
    (Real.sqrt_le_left (by positivity)).2 (by
      have := smaller_δ
      rw [show Real.exp (-smaller.u) = _ from exp_u]; push_cast; linarith)
  have d : √(0 + (2 : ℕ) * (2 : ℕ) * (2 * (9 : ℕ) * (1 / 2 ^ 12) + 1 / ((p₀ ^ 2 ^ 5 : ℕ) : ℝ))) ≤ 1 / 5 :=
    (Real.sqrt_le_left (by positivity)).2 (by norm_num)
  have e : 7 / 10 ≤ √(1 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
  rw [w0, w1] at a
  push_cast at a b d
  linarith

end LatticeFold

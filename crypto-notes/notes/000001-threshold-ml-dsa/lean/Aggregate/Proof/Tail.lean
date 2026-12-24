import Aggregate.Statement.Tail
import Aggregate.Proof.Games
/-! The tail bound, by means over finite types. -/
noncomputable section
namespace Aggregate.Tail
open Finset Matrix Common Digest Digest.Family

/-- The mean under the uniform draw. -/
def avg {Ω : Type} [Fintype Ω] (f : Ω → ℚ) : ℚ := (∑ ω, f ω) / Fintype.card Ω
section
variable {Ω : Type} [Fintype Ω]
theorem avg_add (f g : Ω → ℚ) : avg (fun ω => f ω + g ω) = avg f + avg g := by
  unfold avg; rw [sum_add_distrib, add_div]
theorem avg_div (f : Ω → ℚ) (c : ℚ) : avg (fun ω => f ω / c) = avg f / c := by
  unfold avg; rw [← sum_div, div_right_comm]
theorem avg_sum {ι : Type} (s : Finset ι) (F : ι → Ω → ℚ) : avg (fun ω => ∑ i ∈ s, F i ω) = ∑ i ∈ s, avg (F i) := by
  unfold avg; rw [sum_comm, sum_div]
theorem avg_one [Nonempty Ω] : avg (fun _ : Ω => (1 : ℚ)) = 1 := by
  unfold avg
  rw [sum_const, card_univ, nsmul_one, div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
theorem avg_fst {B : Type} [Fintype B] [Nonempty B] (f : Ω → ℚ) : avg (fun ω : Ω × B => f ω.1) = avg f := by
  unfold avg
  have : (Fintype.card B : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum, mul_comm (Fintype.card Ω : ℚ), mul_div_mul_left _ _ this]
theorem avg_snd {B : Type} [Fintype B] [Nonempty B] (f : Ω → ℚ) : avg (fun ω : B × Ω => f ω.2) = avg f := by
  unfold avg
  have : (Fintype.card B : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_mul_left _ _ this]
theorem avg_pi {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → Ω → ℚ) :
    avg (fun ω : ι → Ω => ∏ i, f i (ω i)) = ∏ i, avg (f i) := by
  unfold avg
  rw [prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ, Fintype.card_pi, Nat.cast_prod]
theorem avg_on {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty Ω] (S : Finset ι) (g : Ω → ℚ) :
    avg (fun ω : ι → Ω => ∏ i ∈ S, g (ω i)) = avg g ^ #S := by
  have h := avg_pi (ι := ι) fun i ω => if i ∈ S then g ω else 1
  have h2 : ∀ i, avg (fun ω : Ω => if i ∈ S then g ω else 1) = if i ∈ S then avg g else 1 := by
    intro i; split_ifs
    · rfl
    · exact avg_one
  simp only [h2, prod_ite_mem, univ_inter, prod_const] at h
  exact h
theorem avg_at {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty Ω] (i : ι) (g : Ω → ℚ) :
    avg (fun ω : ι → Ω => g (ω i)) = avg g := by
  simpa using avg_on ({i} : Finset ι) g
theorem tsum_map {α β : Type} (μ : PMF α) (f : α → β) (g : β → ENNReal) :
    ∑' b, μ.map f b * g b = ∑' a, μ a * g (f a) := by
  classical
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (f a) fun b hb => by simp [hb]]
  simp
/-- Markov's inequality. -/
theorem chance_le [Nonempty Ω] (E : Ω → Prop) (f : Ω → ℚ) (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, E ω → 1 ≤ f ω) :
    (∑' ω, PMF.uniformOfFintype Ω ω * ind (E ω)).toReal ≤ avg f := by
  rw [tsum_fintype, ENNReal.toReal_sum fun ω _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (ind_le_one _)), avg, sum_div]
  push_cast
  refine sum_le_sum fun ω _ => ?_
  rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
  gcongr
  by_cases h : E ω
  · rw [ind_true h]; exact_mod_cast h1 ω h
  · rw [ind_false h]; exact_mod_cast h0 ω
end

/-! ## Centred binomial draws -/
/-- The value of a draw. -/
def cbd {η : ℕ} (b : Fin η → Bool × Bool) : ℤ := ∑ i, (((b i).1.toNat : ℤ) - (b i).2.toNat)
theorem pascal (m : ℕ) (g : ℕ → ℚ) : ∑ k ∈ range (m + 2), ((m + 1).choose k : ℚ) * g k =
    ∑ k ∈ range (m + 1), (m.choose k : ℚ) * (g k + g (k + 1)) := by
  simpa [mul_add, sum_add_distrib] using Finset.sum_choose_succ_mul (fun i _ => g i) m
theorem sum_cbd (η : ℕ) (F : ℤ → ℚ) : ∑ b : Fin η → Bool × Bool, F (cbd b) =
    ∑ k ∈ range (2 * η + 1), ((2 * η).choose k : ℚ) * F ((k : ℤ) - η) := by
  induction η generalizing F with
  | zero => simp [cbd]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pascal,
      pascal (2 * n), ← (Fin.consEquiv fun _ : Fin (n + 1) => Bool × Bool).sum_comp, Fintype.sum_prod_type, sum_comm]
    refine Eq.trans (sum_congr rfl fun s _ => ?_) ((ih fun y => F (y - 1) + F y + (F y + F (y + 1))).trans
      (sum_congr rfl fun k _ => ?_))
    · have : ∀ a : Bool × Bool, cbd (Fin.consEquiv (fun _ : Fin (n + 1) => Bool × Bool) (a, s)) =
          cbd s + ((a.1.toNat : ℤ) - a.2.toNat) := by
        intro a; simp [cbd, Fin.sum_univ_succ, Fin.consEquiv]; ring
      simp only [this, Fintype.sum_prod_type, Fintype.sum_bool]
      simp [sub_eq_add_neg]
      ring
    · push_cast
      ring_nf
theorem avg_cbd (η : ℕ) (x : ℚ) : avg (fun b : Fin η → Bool × Bool => x ^ (cbd b).natAbs) = moment η x := by
  rw [avg, sum_cbd η fun y => x ^ y.natAbs, moment]
  simp
theorem moment_nonneg (η : ℕ) {x : ℚ} (h : 0 ≤ x) : 0 ≤ moment η x := by unfold moment; positivity
theorem moment_mono (η : ℕ) {x y : ℚ} (h0 : 0 ≤ x) (h : x ≤ y) : moment η x ≤ moment η y := by
  unfold moment; gcongr

/-! ## Sizes of secrets and shares of errors -/
variable {p : Params}
/-- The sum of the sizes of a secret's coefficients. -/
def size (k : Secret p) : ℕ := ∑ t, ∑ v, (cbd (k t v)).natAbs
/-- What is drawn for one place. -/
abbrev Drawn (p : Params) := Fin p.width → (Fin p.rank → Family.RP p) × (Fin p.width → Family.Coins p p.ηE)
/-- The share of one place's errors in the noise at row `c`, column `g` and coefficient `u`. -/
def share (c : Fin p.width) (g : Fin p.cols) (u : Fin p.n) (x : Drawn p) : ℕ :=
  ∑ a, ∑ v, (cbd ((x a).2 c (u - v))).natAbs * half (p.bound a g v)

theorem avg_size (R : ℚ) : avg (fun k : Secret p => R ^ size k) = moment p.ηK R ^ (p.rank * p.n) := by
  simp only [size, ← prod_pow_eq_pow_sum]
  refine (avg_pi fun (_ : Fin p.rank) (e : Family.Coins p p.ηK) => ∏ v, R ^ (cbd (e v)).natAbs).trans ?_
  have : avg (fun e : Family.Coins p p.ηK => ∏ v, R ^ (cbd (e v)).natAbs) = moment p.ηK R ^ p.n := by
    refine (avg_pi fun (_ : Fin p.n) (b : Fin p.ηK → Bool × Bool) => R ^ (cbd b).natAbs).trans ?_
    simp [avg_cbd]
  simp only [this, prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
theorem avg_share (c g u) (r : ℚ) : avg (fun x : Drawn p => r ^ share c g u x) =
    ∏ a, ∏ v, moment p.ηE (r ^ half (p.bound a g v)) := by
  simp only [share, ← prod_pow_eq_pow_sum]
  refine (avg_pi fun (a : Fin p.width) (y : (Fin p.rank → Family.RP p) × (Fin p.width → Family.Coins p p.ηE)) =>
    ∏ v, r ^ ((cbd (y.2 c (u - v))).natAbs * half (p.bound a g v))).trans (prod_congr rfl fun a _ => ?_)
  refine ((avg_snd fun e : Fin p.width → Family.Coins p p.ηE =>
    ∏ v, r ^ ((cbd (e c (u - v))).natAbs * half (p.bound a g v))).trans (avg_at c fun e : Family.Coins p p.ηE =>
    ∏ v, r ^ ((cbd (e (u - v))).natAbs * half (p.bound a g v)))).trans ?_
  have : ∀ e : Family.Coins p p.ηE, ∏ v, r ^ ((cbd (e (u - v))).natAbs * half (p.bound a g v)) =
      ∏ x, (r ^ half (p.bound a g (u - x))) ^ (cbd (e x)).natAbs := fun e => by
    rw [← Equiv.prod_comp (Equiv.subLeft u)]
    simp only [Equiv.subLeft_apply, sub_sub_cancel, ← pow_mul, mul_comm]
  simp only [this]
  refine (avg_pi fun (x : Fin p.n) (b : Fin p.ηE → Bool × Bool) =>
    (r ^ half (p.bound a g (u - x))) ^ (cbd b).natAbs).trans ?_
  simp only [avg_cbd]
  exact Equiv.prod_comp (Equiv.subLeft u) fun v => moment p.ηE (r ^ half (p.bound a g v))

variable {A : Type} [Fintype A] [DecidableEq A]
/-- The trapdoor and the table that a draw gives. -/
def made (z : (Fin p.width → Secret p) × (A → Drawn p)) : Family.Trapdoor p × (A → Family.KeyMatrix p) :=
  (.of fun r t => Family.small p (z.1 r t), fun α =>
    Family.stack p (fun c => (z.2 α c).1) fun r c => Family.lwe p (z.1 r) (z.2 α c).1 ((z.2 α c).2 r))

omit [Fintype A] in
/-- Small sizes and shares make a trapdoor narrow. -/
theorem narrow_of (c : Pins) (hw : c.width p ≤ p.Λ) (z : (Fin p.width → Secret p) × (A → Drawn p)) (α : A) (s : Finset A)
    (hα : α ∈ s) (h1 : ∀ r, size (z.1 r) ≤ c.T) (h2 : ∀ r g u, ∑ i ∈ s, share r g u (z.2 i) < p.limit * c.τ) :
    IsNarrow p (Family.shift p α (made z).2) s α (made z).1 := by
  refine ⟨hα, fun i => .of fun r c => Family.small p ((z.2 i c).2 r), fun i _ => ?_, fun r g u _ => ?_⟩
  · ext1 r c
    simp only [made, Family.shift, Equiv.coe_addRight, Pi.add_apply, Pi.single_apply, Family.stack, Family.red,
      Family.lwe, toRows₂_apply, toRows₁_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
      fromRows_apply_inl, fromRows_apply_inr, Matrix.of_apply]
    split_ifs <;> simp only [fromRows_apply_inl, fromRows_apply_inr, Matrix.zero_apply, add_zero]
  · have e1 : ∑ i ∈ s, ∑ a, ∑ v, |(Matrix.of fun r c => Family.small p ((z.2 i c).2 r)) r a (u - v)| *
        (half (p.bound a g v) : ℤ) = ((∑ i ∈ s, share r g u (z.2 i) : ℕ) : ℤ) := by
      simp only [share, Nat.cast_sum, Nat.cast_mul, Int.natCast_natAbs]; rfl
    have e2 : ∑ t, (∑ v, |(made z).1 r t v|) * (half p.ρ : ℤ) = ((size (z.1 r) * half p.ρ : ℕ) : ℤ) := by
      simp only [size, Nat.cast_sum, Nat.cast_mul, Int.natCast_natAbs, sum_mul]; rfl
    rw [e1, e2]
    have := Nat.mul_le_mul_right (half p.ρ) (h1 r)
    have := h2 r g u
    unfold Pins.width at hw
    omega

theorem tail (c : Pins) (hc : c.Ok p) (hA : p.limit ≤ Fintype.card A) :
    (∑' z, Family.world p A z * ind (¬ ∀ α s, α ∈ s → #s ≤ p.limit → IsNarrow p (Family.shift p α z.2) s α z.1)).toReal ≤
      c.tail p (Fintype.card A) := by
  obtain ⟨hr, hR, hw, hγ⟩ := hc
  have hr0 : (0 : ℚ) < c.r := by linarith
  have hR0 : (0 : ℚ) < c.R := by linarith
  have hm := tsum_map (PMF.uniformOfFintype ((Fin p.width → Secret p) × (A → Drawn p))) made
    fun z => ind (¬ ∀ α s, α ∈ s → #s ≤ p.limit → IsNarrow p (Family.shift p α z.2) s α z.1)
  refine (congrArg ENNReal.toReal hm).trans_le ((chance_le _ (fun z => ∑ r, c.R ^ size (z.1 r) / c.R ^ (c.T + 1) +
    ∑ y : Fin p.width × Fin p.cols × Fin p.n, ∑ X ∈ powersetCard p.limit (univ : Finset A),
      (∏ i ∈ X, c.r ^ share y.1 y.2.1 y.2.2 (z.2 i)) / c.r ^ (p.limit * c.τ)) (fun z => by positivity) ?_).trans ?_)
  · intro z hz
    by_contra hlt
    refine hz fun α s hα hs => narrow_of c hw z α s hα (fun r => ?_) fun r g u => ?_
    · by_contra hv
      refine hlt (le_add_of_le_of_nonneg (le_trans ?_ (single_le_sum (f := fun r => c.R ^ size (z.1 r) / c.R ^ (c.T + 1))
        (fun _ _ => by positivity) (mem_univ r))) (by positivity))
      exact (one_le_div (pow_pos hR0 _)).2 (pow_le_pow_right₀ hR (by omega))
    · by_contra hv
      obtain ⟨X, hX, hcard⟩ := exists_superset_card_eq (s := s) hs hA
      refine hlt (le_add_of_nonneg_of_le (by positivity) (le_trans ?_ (single_le_sum
        (f := fun y : Fin p.width × Fin p.cols × Fin p.n => ∑ X ∈ powersetCard p.limit (univ : Finset A),
          (∏ i ∈ X, c.r ^ share y.1 y.2.1 y.2.2 (z.2 i)) / c.r ^ (p.limit * c.τ))
        (fun _ _ => by positivity) (mem_univ (r, g, u)))))
      refine le_trans ?_ (single_le_sum (f := fun X => (∏ i ∈ X, c.r ^ share r g u (z.2 i)) / c.r ^ (p.limit * c.τ))
        (fun _ _ => by positivity) (mem_powersetCard.2 ⟨subset_univ _, hcard⟩))
      rw [prod_pow_eq_pow_sum]
      exact (one_le_div (pow_pos hr0 _)).2 (pow_le_pow_right₀ hr
        ((not_lt.1 hv).trans (sum_le_sum_of_subset hX)))
  · rw [Rat.cast_le, avg_add, avg_sum, avg_sum, Pins.tail]
    refine add_le_add (le_of_eq ?_) ?_
    · have h : ∀ r, avg (fun z : (Fin p.width → Secret p) × (A → Drawn p) => c.R ^ size (z.1 r) / c.R ^ (c.T + 1)) =
          moment p.ηK c.R ^ (p.rank * p.n) / c.R ^ (c.T + 1) := fun r => by
        rw [avg_div]
        exact congrArg (· / _) (((avg_fst fun k : Fin p.width → Secret p => c.R ^ size (k r)).trans
          (avg_at r fun k : Secret p => c.R ^ size k)).trans (avg_size c.R))
      simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    · refine (sum_le_card_nsmul _ _ ((Fintype.card A : ℚ) ^ p.limit / p.limit.factorial * c.γ ^ p.limit)
        fun y _ => ?_).trans (le_of_eq (by simp [mul_assoc]))
      have h0 : 0 ≤ ∏ a, ∏ v, moment p.ηE (c.r ^ half (p.bound a y.2.1 v)) :=
        prod_nonneg fun _ _ => prod_nonneg fun _ _ => moment_nonneg _ (by positivity)
      have h : ∀ X ∈ powersetCard p.limit (univ : Finset A),
          avg (fun z : (Fin p.width → Secret p) × (A → Drawn p) =>
            (∏ i ∈ X, c.r ^ share y.1 y.2.1 y.2.2 (z.2 i)) / c.r ^ (p.limit * c.τ)) ≤ c.γ ^ p.limit := fun X hX => by
        rw [avg_div, (avg_snd fun e : A → Drawn p => ∏ i ∈ X, c.r ^ share y.1 y.2.1 y.2.2 (e i)).trans
          (avg_on X fun x : Drawn p => c.r ^ share y.1 y.2.1 y.2.2 x), (mem_powersetCard.1 hX).2, avg_share,
          mul_comm p.limit, pow_mul, ← div_pow]
        exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (pow_pos hr0 _)).2 (hγ _)) _
      have hγ0 : 0 ≤ c.γ := nonneg_of_mul_nonneg_left (h0.trans (hγ _)) (pow_pos hr0 _)
      rw [avg_sum]
      refine (sum_le_card_nsmul _ _ _ h).trans ?_
      rw [card_powersetCard, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)

theorem tailBound (p : Params) (Place : Type) [Fintype Place] : TailBound p Place := fun c hc hA => by
  classical
  exact (wide_eq (D := familyDigest p Place) (allNarrow p)).trans_le (tail c hc hA)
end Aggregate.Tail

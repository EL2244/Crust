import Common.Regularity.Proof.FourierCount
/-! # Averaging the masks that stay shut

This file works over any finite ring with a primitive character. Masks outside a pattern may be drawn again, which turns a
sum of characters into a sum with coefficients. Parseval's identity gives the mean square of such a sum. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Band.Core
open Finset Common.Regularity.Chars
open scoped BigOperators ComplexConjugate
variable {F I K M N : Type} [CommRing F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype K]
  [DecidableEq K] [Fintype M] [Nonempty M] [Fintype N] [Nonempty N] {ψ : AddChar F ℂ}

theorem expect_pi (g : I → M → ℂ) : 𝔼 m : I → M, ∏ i, g i (m i) = ∏ i, 𝔼 a, g i a := by
  simp only [expect_eq_sum_div_card, prod_div_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
  rw [prod_univ_sum, Fintype.piFinset_univ]

theorem orth (hψ : ψ.IsPrimitive) (f : K → F) : 𝔼 u : K → F, ψ (∑ k, f k * u k) = if f = 0 then 1 else 0 := by
  have hc : (Fintype.card F : ℂ) ≠ 0 := by simp
  have one (x : F) : 𝔼 a : F, ψ (x * a) = if x = 0 then 1 else 0 := by
    rw [expect_eq_sum_div_card, card_univ]
    simp only [mul_comm x, AddChar.sum_mulShift _ hψ]
    split_ifs <;> simp
  simp only [char_sum]
  rw [expect_pi fun k a => ψ (f k * a)]
  simp only [one, Fintype.prod_ite_zero, prod_const_one, funext_iff, Pi.zero_apply]

/-- Parseval's identity, at any shift. -/
theorem parseval (hψ : ψ.IsPrimitive) (S : Finset (K → F)) (c : (K → F) → ℂ) (a b : K → F) :
    𝔼 u : K → F, ((‖∑ f ∈ S, c f * ψ (∑ k, f k * (a k - (u k + b k)))‖ ^ 2 : ℝ) : ℂ) = ((∑ f ∈ S, ‖c f‖ ^ 2 : ℝ) : ℂ) := by
  have sq (x : ℂ) : ((‖x‖ ^ 2 : ℝ) : ℂ) = x * conj x := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have term (f f' u : K → F) : c f * ψ (∑ k, f k * (a k - (u k + b k))) * conj (c f' * ψ (∑ k, f' k * (a k - (u k + b k)))) =
      c f * conj (c f') * ψ (∑ k, (f - f') k * (a k - b k)) * ψ (∑ k, (f' - f) k * u k) := by
    rw [map_mul, ← AddChar.map_neg_eq_conj, mul_mul_mul_comm, mul_assoc (c f * _), ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 2
    rw [← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by simp only [Pi.sub_apply]; ring
  simp only [sq, map_sum, sum_mul_sum, term, expect_sum_comm, ← mul_expect, orth hψ, sub_eq_zero, mul_ite, mul_one,
    mul_zero, Complex.ofReal_sum]
  refine sum_congr rfl fun f hf => ?_
  rw [sum_ite_eq' S f, if_pos hf]
  simp

/-- The masks of `m` on the pattern, and those of `m'` elsewhere. -/
def splice (s : Finset I) (t : Finset K) (m m' : (I → M) × (K → N)) : (I → M) × (K → N) :=
  (fun i => if i ∈ s then m.1 i else m'.1 i, fun k => if k ∈ t then m.2 k else m'.2 k)

theorem redraw (s : Finset I) (t : Finset K) (h : (I → M) × (K → N) → ℂ) :
    𝔼 m, h m = 𝔼 m, 𝔼 m', h (splice s t m m') := by
  have inv : Function.Involutive fun p : ((I → M) × (K → N)) × (I → M) × (K → N) =>
      (splice s t p.1 p.2, splice s t p.2 p.1) := fun p => by
    ext <;> simp only [splice] <;> split_ifs <;> rfl
  have e := Fintype.expect_equiv inv.toPerm (fun p => h (splice s t p.1 p.2)) (fun p => h p.1) fun _ => rfl
  rw [← univ_product_univ, expect_product, expect_product] at e
  simp only [Fintype.expect_const] at e
  exact e.symm

variable (ψ) (L : (I → F) → K → F) (L' : (K → F) → I → F) (η : I → M → F) (θ : N → F) (s : Finset I) (t : Finset K)
/-- The coefficient of the frequency `f` once the masks outside the pattern are averaged. -/
def coef (f : K → F) : ℂ := (∏ k ∈ tᶜ, 𝔼 a, ψ (f k * θ a)) * ∏ i ∈ sᶜ, 𝔼 a, ψ (L' f i * η i a)
/-- The averaged sum, at the point that does not move with those masks. -/
def rho (S : Finset (K → F)) (y : I → F) (w : K → F) (m : (I → M) × (K → N)) : ℂ :=
  ∑ f ∈ S, coef ψ L' η θ s t f * ψ (∑ k, f k * (L (fun i => y i - if i ∈ s then 0 else η i (m.1 i)) k -
    (w k + if k ∈ t then 0 else θ (m.2 k))))
variable {ψ L L' η θ s t}

theorem prod_off (g : I → ℂ) : ∏ i, (if i ∈ s then 1 else g i) = ∏ i ∈ sᶜ, g i := by
  rw [← prod_mul_prod_compl s, prod_congr rfl fun i hi => if_pos hi, prod_const_one, one_mul]
  exact prod_congr rfl fun i hi => if_neg (mem_compl.1 hi)

theorem average (adjoint : ∀ v y, ∑ k, v k * L y k = ∑ i, L' v i * y i) {y : I → M → F} {w : K → N → F}
    (hy : ∀ i, i ∉ s → ∃ c, ∀ a, y i a = c + η i a) (hw : ∀ k, k ∉ t → ∃ c, ∀ a, w k a = c - θ a)
    (S : Finset (K → F)) (D : (I → M) × (K → N) → ℂ) (hD : ∀ m m', D (splice s t m m') = D m) :
    𝔼 m : (I → M) × (K → N), (∑ f ∈ S, ψ (∑ k, f k * (L (fun i => y i (m.1 i)) k - w k (m.2 k)))) * D m =
      𝔼 m : (I → M) × (K → N), rho ψ L L' η θ s t S (fun i => y i (m.1 i)) (fun k => w k (m.2 k)) m * D m := by
  rw [redraw s t]
  refine expect_congr rfl fun m _ => ?_
  simp only [hD]
  rw [← expect_mul, expect_sum_comm, rho]
  refine congrArg (· * D m) (sum_congr rfl fun f _ => ?_)
  have split (m' : (I → M) × (K → N)) :
      ψ (∑ k, f k * (L (fun i => y i ((splice s t m m').1 i)) k - w k ((splice s t m m').2 k))) =
      (∏ i, if i ∈ s then 1 else ψ (L' f i * η i (m'.1 i))) * (∏ k, if k ∈ t then 1 else ψ (f k * θ (m'.2 k))) *
        ψ (∑ k, f k * (L (fun i => y i (m.1 i) - if i ∈ s then 0 else η i (m.1 i)) k -
          (w k (m.2 k) + if k ∈ t then 0 else θ (m.2 k)))) := by
    have e1 (i) : (if i ∈ s then 1 else ψ (L' f i * η i (m'.1 i))) = ψ (L' f i * if i ∈ s then 0 else η i (m'.1 i)) := by
      split_ifs <;> simp
    have e2 (k) : (if k ∈ t then 1 else ψ (f k * θ (m'.2 k))) = ψ (f k * if k ∈ t then 0 else θ (m'.2 k)) := by
      split_ifs <;> simp
    simp only [e1, e2, ← char_sum, ← AddChar.map_add_eq_mul, mul_sub, sum_sub_distrib, adjoint]
    congr 1
    have a1 : ∑ i, L' f i * y i ((splice s t m m').1 i) = ∑ i, (L' f i * if i ∈ s then 0 else η i (m'.1 i)) +
        (∑ i, L' f i * y i (m.1 i) - ∑ i, L' f i * if i ∈ s then 0 else η i (m.1 i)) := by
      rw [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [splice]
      split_ifs with h
      · ring
      · obtain ⟨c, hc⟩ := hy i h; rw [hc, hc]; ring
    have a2 : ∑ k, f k * w k ((splice s t m m').2 k) = ∑ k, f k * (w k (m.2 k) + if k ∈ t then 0 else θ (m.2 k)) -
        ∑ k, (f k * if k ∈ t then 0 else θ (m'.2 k)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      simp only [splice]
      split_ifs with h
      · ring
      · obtain ⟨c, hc⟩ := hw k h; rw [hc, hc]; ring
    rw [a1, a2]; ring
  simp only [split]
  rw [← expect_mul, ← univ_product_univ, expect_product]
  simp only [← mul_expect, ← expect_mul]
  rw [expect_pi fun i a => if i ∈ s then 1 else ψ (L' f i * η i a),
    expect_pi fun k a => if k ∈ t then 1 else ψ (f k * θ a), coef, ← prod_off, ← prod_off, mul_comm (∏ k : K, _)]
  congr 2 <;> refine prod_congr rfl fun _ _ => ?_ <;> split_ifs <;> simp

theorem norm_rho_le (S y w m) : ‖rho ψ L L' η θ s t S y w m‖ ≤ ∑ f ∈ S, ‖coef ψ L' η θ s t f‖ :=
  (norm_sum_le _ _).trans_eq (sum_congr rfl fun f _ => by rw [norm_mul, AddChar.norm_apply, mul_one])

theorem norm_expect_le {X : Type} [Fintype X] (g : X → ℂ) : ‖𝔼 x, g x‖ ≤ 𝔼 x, ‖g x‖ := by
  simp only [expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

theorem expect_le_sqrt {X : Type} [Fintype X] [Nonempty X] (g : X → ℝ) : 𝔼 x, g x ≤ √(𝔼 x, g x ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h := expect_mul_sq_le_sq_mul_sq univ g fun _ => (1 : ℝ)
  simpa using h

section Runs
variable {Z V : Type} [Fintype Z] [Fintype V] [Nonempty Z] [Nonempty V] {y : Z → V → I → M → F} {w : Z → V → K → N → F}
  {s : Z → V → Finset I} {t : Z → V → Finset K} {η : Z → I → M → F} {D : Z → V → (I → M) × (K → N) → ℝ}
  (adjoint : ∀ v y, ∑ k, v k * L y k = ∑ i, L' v i * y i)
  (hy : ∀ z v i, i ∉ s z v → ∃ c, ∀ a, y z v i a = c + η z i a) (hw : ∀ z v k, k ∉ t z v → ∃ c, ∀ a, w z v k a = c - θ a)
  (h1 : ∀ z v m, |D z v m| ≤ 1)
  (hD : ∀ z v (m m' : (I → M) × (K → N)), (∀ i ∈ s z v, m.1 i = m'.1 i) → (∀ k ∈ t z v, m.2 k = m'.2 k) → D z v m = D z v m')
  (S : Finset (K → F))
include adjoint hy hw hD

theorem gap_le : ‖𝔼 z, 𝔼 v, 𝔼 m : (I → M) × (K → N),
      (∑ f ∈ S, ψ (∑ k, f k * (L (fun i => y z v i (m.1 i)) k - w z v k (m.2 k)))) * (D z v m : ℂ)‖ ≤
    𝔼 z, 𝔼 v, 𝔼 m : (I → M) × (K → N),
      ‖rho ψ L L' (η z) θ (s z v) (t z v) S (fun i => y z v i (m.1 i)) (fun k => w z v k (m.2 k)) m‖ * |D z v m| := by
  refine (norm_expect_le _).trans (expect_le_expect fun z _ => (norm_expect_le _).trans (expect_le_expect fun v _ => ?_))
  rw [average adjoint (hy z v) (hw z v) S (fun m => (D z v m : ℂ)) fun m m' =>
    congrArg _ (hD z v _ _ (fun i hi => if_pos hi) fun k hk => if_pos hk)]
  refine (norm_expect_le _).trans_eq (expect_congr rfl fun m _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

include h1
theorem moduli : ‖𝔼 z, 𝔼 v, 𝔼 m : (I → M) × (K → N),
      (∑ f ∈ S, ψ (∑ k, f k * (L (fun i => y z v i (m.1 i)) k - w z v k (m.2 k)))) * (D z v m : ℂ)‖ ≤
    ∑ f ∈ S, 𝔼 z, 𝔼 v, ‖coef ψ L' (η z) θ (s z v) (t z v) f‖ := by
  refine (gap_le adjoint hy hw hD S).trans ?_
  simp only [← expect_sum_comm]
  refine expect_le_expect fun z _ => expect_le_expect fun v _ => expect_le univ_nonempty fun m _ => ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (h1 z v m)).trans (norm_rho_le ..)

theorem squares (hψ : ψ.IsPrimitive) (P : Finset (Finset I × Finset K)) (hP : ∀ z v m, D z v m ≠ 0 → (s z v, t z v) ∈ P)
    (flat : ∀ z (g : (I → F) → (K → F) → (I → M) × (K → N) → ℂ),
      (𝔼 v, 𝔼 m : (I → M) × (K → N), g (fun i => y z v i (m.1 i)) (fun k => w z v k (m.2 k)) m) =
        𝔼 v, 𝔼 m : (I → M) × (K → N), 𝔼 u, g (fun i => y z v i (m.1 i)) u m) :
    ‖𝔼 z, 𝔼 v, 𝔼 m : (I → M) × (K → N),
      (∑ f ∈ S, ψ (∑ k, f k * (L (fun i => y z v i (m.1 i)) k - w z v k (m.2 k)))) * (D z v m : ℂ)‖ ≤
    √(𝔼 z, ∑ p ∈ P, ∑ f ∈ S, ‖coef ψ L' (η z) θ p.1 p.2 f‖ ^ 2) := by
  refine (gap_le adjoint hy hw hD S).trans ((expect_le_expect fun z _ => ?_).trans
    ((expect_le_sqrt fun z => √(∑ p ∈ P, ∑ f ∈ S, ‖coef ψ L' (η z) θ p.1 p.2 f‖ ^ 2)).trans_eq ?_))
  · refine (expect_le_expect fun v _ => expect_le_sqrt _).trans ((expect_le_sqrt _).trans (Real.sqrt_le_sqrt ?_))
    have each (p : Finset I × Finset K) : (𝔼 v, 𝔼 m : (I → M) × (K → N),
        ‖rho ψ L L' (η z) θ p.1 p.2 S (fun i => y z v i (m.1 i)) (fun k => w z v k (m.2 k)) m‖ ^ 2) =
        ∑ f ∈ S, ‖coef ψ L' (η z) θ p.1 p.2 f‖ ^ 2 := by
      have h := flat z fun y w m => ((‖rho ψ L L' (η z) θ p.1 p.2 S y w m‖ ^ 2 : ℝ) : ℂ)
      simp only [rho, parseval hψ, Fintype.expect_const] at h
      exact Complex.ofReal_injective (by simpa only [Complex.ofReal_expect, rho] using h)
    simp only [← each, ← expect_sum_comm]
    refine expect_le_expect fun v _ => ?_
    rw [Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
    refine expect_le_expect fun m _ => ?_
    by_cases h : D z v m = 0
    · rw [h, abs_zero, mul_zero, sq, mul_zero]; exact sum_nonneg fun _ _ => sq_nonneg _
    · refine le_trans ?_ (single_le_sum (f := fun p : Finset I × Finset K =>
        ‖rho ψ L L' (η z) θ p.1 p.2 S (fun i => y z v i (m.1 i)) (fun k => w z v k (m.2 k)) m‖ ^ 2)
        (fun _ _ => sq_nonneg _) (hP z v m h))
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) (h1 z v m)) 2
  · exact congrArg _ (expect_congr rfl fun z _ => Real.sq_sqrt (by positivity))
end Runs

/-- A sum over sets of places, weighed by `τ` for each member. -/
theorem sum_sets (a : I → ℝ) (τ : ℝ) : ∑ p : Finset I, τ ^ #p * ∏ i ∈ pᶜ, a i = ∏ i, (a i + τ) := by
  simp only [add_comm (a _) τ]
  rw [prod_add, powerset_univ]
  exact sum_congr rfl fun p _ => by rw [prod_const, compl_eq_univ_sdiff]

/-- The sum over patterns of at most `n` places. -/
theorem capped {a : K → ℝ} {b : I → ℝ} (ha : ∀ k, 0 ≤ a k) (hb : ∀ i, 0 ≤ b i) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) (n : ℕ) :
    ∑ p ∈ ({p | #p.1 + #p.2 ≤ n} : Finset (Finset I × Finset K)), (∏ k ∈ p.2ᶜ, a k) * ∏ i ∈ p.1ᶜ, b i ≤
      τ⁻¹ ^ n * ((∏ k, (a k + τ)) * ∏ i, (b i + τ)) := by
  rw [← sum_sets, ← sum_sets, sum_mul_sum, sum_comm, ← Fintype.sum_prod_type', mul_sum, sum_filter]
  refine sum_le_sum fun p _ => ?_
  have pa := prod_nonneg fun k (_ : k ∈ p.2ᶜ) => ha k
  have pb := prod_nonneg fun i (_ : i ∈ p.1ᶜ) => hb i
  split_ifs with h
  · rw [mul_mul_mul_comm, ← mul_assoc, ← pow_add, inv_pow]
    refine le_mul_of_one_le_left (mul_nonneg pa pb) ?_
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_of_le_one h0.le h1 (by omega)
  · positivity

/-- The same for sets of places of one kind. -/
theorem capped_one {a : K → ℝ} (ha : ∀ k, 0 ≤ a k) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) (n : ℕ) :
    ∑ p ∈ ({p | #p ≤ n} : Finset (Finset K)), ∏ k ∈ pᶜ, a k ≤ τ⁻¹ ^ n * ∏ k, (a k + τ) := by
  rw [← sum_sets, mul_sum, sum_filter]
  refine sum_le_sum fun p _ => ?_
  have pa := prod_nonneg fun k (_ : k ∈ pᶜ) => ha k
  split_ifs with h
  · rw [← mul_assoc, inv_pow]
    refine le_mul_of_one_le_left pa ?_
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_of_le_one h0.le h1 h
  · positivity
end Gyre.Band.Core

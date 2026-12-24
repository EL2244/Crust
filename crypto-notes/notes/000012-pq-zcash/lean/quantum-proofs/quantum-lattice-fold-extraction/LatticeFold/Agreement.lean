import LatticeFold.PointCount
/-! Two quiet openings give a multiple of Δ in one of few ellipsoids. -/
open Finset Matrix Real
noncomputable section
namespace LatticeFold
open Classical

theorem unif_le {α ι : Type} [Fintype α] (T : Finset ι) (A : ι → α → Prop) {δ : ℝ}
    (h : ∀ i ∈ T, unif (fun x => if A i x then 1 else 0) ≤ δ) :
    unif (fun x => if ∃ i ∈ T, A i x then 1 else 0) ≤ T.card * δ := by
  refine le_trans ?_ ((sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))
  simp only [unif, ← sum_div]
  rw [sum_comm]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  split_ifs with e
  · obtain ⟨i, a, b⟩ := e
    exact le_trans (by simp [b]) (single_le_sum (f := fun i => if A i x then (1 : ℝ) else 0) (fun _ _ => by positivity) a)
  · positivity

theorem three (u v w : ℂ) {a : ℝ} (a0 : 0 < a) : ‖u + v + w‖ ^ 2 ≤ (2 * a + 1) * (‖u‖ ^ 2 / a + ‖v‖ ^ 2 / a + ‖w‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le (a := u) (b := v) (c := w)) 2).trans ?_
  obtain ⟨x, hx⟩ : ∃ x, ‖u‖ = a * x := ⟨‖u‖ / a, by field_simp⟩
  obtain ⟨y, hy⟩ : ∃ y, ‖v‖ = a * y := ⟨‖v‖ / a, by field_simp⟩
  rw [hx, hy, show (a * x) ^ 2 / a = a * x ^ 2 by field_simp, show (a * y) ^ 2 / a = a * y ^ 2 by field_simp]
  nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (x - y)), mul_nonneg a0.le (sq_nonneg (x - ‖w‖)),
    mul_nonneg a0.le (sq_nonneg (y - ‖w‖))]

theorem two {t : ℕ} (A B : ℂ) (e e' : Fin t → ℂ) {D D' : ℝ} (D0 : 0 ≤ D) (D0' : 0 ≤ D') (z : D = 0 → ∀ r, e r = 0)
    (z' : D' = 0 → ∀ r, e' r = 0) : ∑ r, ‖A * e r - B * e' r‖ ^ 2
      ≤ (‖A‖ * √D + ‖B‖ * √D') ^ 2 * ((∑ r, ‖e r‖ ^ 2) / D + (∑ r, ‖e' r‖ ^ 2) / D') := by
  have k : ∀ (e : Fin t → ℂ) {D : ℝ}, 0 ≤ D → (D = 0 → ∀ r, e r = 0) → ∃ ρ, 0 ≤ ρ ∧ (∑ r, ‖e r‖ ^ 2) / D = ρ ^ 2 ∧
      ‖WithLp.toLp 2 e‖ = √D * ρ := fun e D D0 z => by
    refine ⟨√((∑ r, ‖e r‖ ^ 2) / D), sqrt_nonneg _, (sq_sqrt (by positivity)).symm, ?_⟩
    rw [EuclideanSpace.norm_eq, ← sqrt_mul D0]
    rcases D0.eq_or_lt with a | a
    · simp [z a.symm]
    · rw [mul_div_cancel₀ _ a.ne']
  obtain ⟨ρ, ρ0, a, b⟩ := k e D0 z
  obtain ⟨ρ', ρ0', a', b'⟩ := k e' D0' z'
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (A • WithLp.toLp 2 e) (B • WithLp.toLp 2 e')) 2
  rw [norm_smul, norm_smul, b, b', EuclideanSpace.norm_sq_eq, ← mul_assoc, ← mul_assoc] at this
  rw [a, a']
  have x0 : 0 ≤ ‖A‖ * √D := by positivity
  have y0 : 0 ≤ ‖B‖ * √D' := by positivity
  refine le_trans (le_of_eq (by simp)) (this.trans ?_)
  generalize ‖A‖ * √D = x at *
  generalize ‖B‖ * √D' = y at *
  nlinarith [sq_nonneg (x * ρ' - y * ρ), mul_nonneg (mul_nonneg x0 y0) (add_nonneg (sq_nonneg ρ) (sq_nonneg ρ'))]

namespace Cyc
variable {R Rp : Type} [CommRing R] [CommRing Rp] {p h f Q : ℕ} (c : Cyc R Rp p h f Q) {m n t : ℕ} {γ : ℝ}

/-- The whole noise of a vector. -/
def total (χ : Noise γ) (σ0 σ1 : Fin t → Row χ h m n) (x : Idx m n t → R) (r : Fin t) : R :=
  c.noise χ σ0 x r + c.noise χ σ1 x r + x (.inr (.inr r))
theorem total_le (χ : Noise γ) (σ0 σ1 : Fin t → Row χ h m n) (x : Idx m n t → R) {a : ℝ} (a0 : 0 < a)
    (h0 : c.rel x (c.noise χ σ0 x) ≤ a ^ 2) (h1 : c.rel x (c.noise χ σ1 x) ≤ a ^ 2) :
    c.rel x (c.total χ σ0 σ1 x) ≤ (2 * a + 1) ^ 2 := by
  have hp := c.hpos
  have h2 : c.rel x (fun r => x (.inr (.inr r))) ≤ 1 := by
    rw [rel, div_le_one hp]
    refine (sum_le_card_nsmul _ _ 1 fun k _ => div_le_one_of_le₀ ?_ (by positivity)).trans_eq (by simp)
    simp only [Fintype.sum_sum_type, ← add_assoc]
    exact le_add_of_nonneg_left (by positivity)
  have : c.rel x (c.total χ σ0 σ1 x) ≤ (2 * a + 1) * (c.rel x (c.noise χ σ0 x) / a + c.rel x (c.noise χ σ1 x) / a
      + c.rel x fun r => x (.inr (.inr r))) := by
    simp only [rel, sum_div, ← sum_add_distrib, mul_sum, total, map_add]
    refine sum_le_sum fun k _ => sum_le_sum fun r _ => ?_
    refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (three _ _ _ a0) (by positivity)) hp.le).trans_eq ?_
    ring
  refine this.trans ?_
  rw [pow_two, ← div_le_iff₀ a0] at h0 h1
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
theorem total_zero (χ : Noise γ) (σ0 σ1 : Fin t → Row χ h m n) (x : Idx m n t → R) (k : Fin h)
    (z : ∑ j, ‖c.ζ k (x j)‖ ^ 2 = 0) (r : Fin t) : c.ζ k (c.total χ σ0 σ1 x r) = 0 := by
  have : ∀ j, c.ζ k (x j) = 0 := fun j => by
    simpa using (sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 z j (mem_univ _)
  simp [total, noise, this]
theorem total_lin (χ : Noise γ) (σ0 σ1 : Fin t → Row χ h m n) (a a' : R) (x x' : Idx m n t → R) (r : Fin t) :
    c.total χ σ0 σ1 (fun j => a * x j - a' * x' j) r = a * c.total χ σ0 σ1 x r - a' * c.total χ σ0 σ1 x' r := by
  simp only [total, noise, mul_sub, mul_add, sum_sub_distrib, mul_sum, mul_left_comm _ a, mul_left_comm _ a']; ring
/-- A vector with commitment 0 under the planted key has the noise −Δ(ℓ·x₁). -/
theorem total_red (χ : Noise γ) (A : Matrix (Fin n) (Fin m) Rp) (σ0 σ1 : Fin t → Row χ h m n) (s : Fin f) (Δ : Fin t → c.F s)
    (l : Fin m → Rp) (x : Idx m n t → R)
    (z : ∀ i, com (key A ((fun r => c.smp χ A (σ0 r)) + c.plant χ A σ1 s Δ l)) (fun j => c.red (x j)) i = 0) (r : Fin t) :
    c.red (c.total χ σ0 σ1 x r) = c.inJ s (Δ r * -c.dot s l fun j => c.red (x j)) := by
  have a : ∀ i, c.red (x (.inr (.inl i))) = -∑ j, A i j * c.red (x (.inl j)) := fun i =>
    eq_neg_of_add_eq_zero_right (z (.inl i))
  have b : c.red (x (.inr (.inr r))) = -∑ j, (c.smp χ A (σ0 r) j + (c.smp χ A (σ1 r) j + c.inJ s (Δ r) * l j))
      * c.red (x (.inl j)) := eq_neg_of_add_eq_zero_right (z (.inr r))
  have d := c.inJ_mul s (Δ r) (-∑ j, l j * c.red (x (.inl j)))
  rw [map_neg, Pi.neg_apply] at d
  rw [dot, ← d]
  have sw : ∀ σ : Row χ h m n, ∑ i, c.red (c.el χ σ (.inl i)) * ∑ j, A i j * c.red (x (.inl j))
      = ∑ j, (∑ i, c.red (c.el χ σ (.inl i)) * A i j) * c.red (x (.inl j)) := fun σ => by
    simp only [mul_sum, sum_mul, mul_assoc]; exact sum_comm
  simp only [total, noise, map_add, map_sub, map_sum, map_mul, a, b, smp, mul_neg, sum_neg_distrib, sw, add_mul,
    sum_add_distrib, mul_sum _ _ (c.inJ s (Δ r)), mul_assoc]
  ring

theorem size_le {τ β : ℝ} (τ0 : 0 < τ) (β0 : 0 < β) {a : R} {x : Idx m n t → R} (ha : c.sq a ≤ 4 * τ)
    (hx : ∑ j, c.sq (x j) ≤ 4 * (2 * β) ^ 2) :
    ∑ k, ‖c.ζ k a‖ * √(∑ j, ‖c.ζ k (x j)‖ ^ 2) ≤ h * (8 * √τ * β) := by
  have hp := c.hpos
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  rw [sum_congr rfl fun k _ => sq_sqrt (x := ∑ j, ‖c.ζ k (x j)‖ ^ 2) (by positivity), sum_comm]
  simp only [sq_eq, ← mul_sum]
  calc _ ≤ h * (4 * τ) * (h * (4 * (2 * β) ^ 2)) := by
        gcongr; exact mul_nonneg hp.le (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by simp only [mul_pow, sq_sqrt τ0.le]; ring

theorem agree' (P : Par p h Q t γ) (hl : c.Short P.lam) (s : Fin f) : ∃ Bad : (Fin t → c.F s) → Prop,
    unif (fun Δ => if Bad Δ then 1 else 0) ≤ P.δ ∧
    ∀ (χ : Noise γ) (μ2 : Idx m n t → R) (A : Matrix (Fin n) (Fin m) Rp) (σ0 σ1 : Fin t → Row χ h m n) Δ l U o o',
      ¬ Bad Δ → c.Opens μ2 P.τ P.β (key A ((fun r => c.smp χ A (σ0 r)) + c.plant χ A σ1 s Δ l)) U o →
      c.Opens μ2 P.τ P.β (key A ((fun r => c.smp χ A (σ0 r)) + c.plant χ A σ1 s Δ l)) U o' →
      ¬ c.Loud χ μ2 P.ϱ1 σ0 o → ¬ c.Loud χ μ2 P.ϱ1 σ1 o → ¬ c.Loud χ μ2 P.ϱ1 σ0 o' → ¬ c.Loud χ μ2 P.ϱ1 σ1 o' →
      c.dot s l (c.view o) = c.dot s l (c.view o') := by
  have hp := c.hpos
  have τ0 := P.τ0
  have β0 := P.β0
  have J0 : (0 : ℝ) < P.J := by exact_mod_cast P.J0
  have ϱ0 : 0 < P.ϱ1 := lt_of_lt_of_le (by have := P.γ0; have := P.u0; positivity) P.tail
  set B := 8 * √P.τ * P.β with hB
  have B0 : 0 < B := by positivity
  let sh := (univ : Finset (Option (Fin h))).finsuppAntidiag (h * P.J)
  let g : (Option (Fin h) →₀ ℕ) → Fin h → ℝ := fun F k => (F (some k) + 1) * (B / P.J)
  let T := (univ.filter fun ϑ : c.F s => ϑ ≠ 0) ×ˢ sh
  refine ⟨fun Δ => ∃ i ∈ T, c.Near s (g i.2) (√2 * (2 * P.ϱ1 + 1)) fun r => Δ r * i.1, ?_, ?_⟩
  · have one : ∀ i ∈ T, unif (fun Δ : Fin t → c.F s => if c.Near s (g i.2) (√2 * (2 * P.ϱ1 + 1)) (fun r => Δ r * i.1)
        then 1 else 0) ≤ cnt (t * (2 * h)) (√2 * (2 * P.ϱ1 + 1) * ((1 + 1 / P.J) * B)) / p ^ (t * (2 * h)) := fun i hi => by
      obtain ⟨a, b⟩ := mem_product.1 hi
      refine le_trans (le_of_eq ?_) (c.near_le hl P.lam0 P.t0 s (g i.2) (gm := B / P.J) (by positivity)
        (fun k => le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity))) (by positivity) ?_
        (by positivity) P.wide)
      · exact congrArg (· / _) ((Equiv.piCongrRight fun _ : Fin t => Equiv.mulRight₀ i.1 (mem_filter.1 a).2).sum_comp
          fun Δ => if c.Near s (g i.2) (√2 * (2 * P.ϱ1 + 1)) Δ then (1 : ℝ) else 0)
      · have e := (mem_finsuppAntidiag.1 b).1
        rw [Fintype.sum_option] at e
        have e' : ∑ k, (i.2 (some k) : ℝ) ≤ h * P.J := by exact_mod_cast (Nat.le_add_left _ _).trans_eq e
        have : ∀ k, g i.2 k ≤ exp ((i.2 (some k) + 1) / (P.J + 1) - 1) * ((1 + 1 / P.J) * B) := fun k => by
          refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity))
          simp only [g]; field_simp; ring
        refine (prod_le_prod₀ (fun k _ => by positivity) fun k _ => this k).trans ?_
        rw [prod_mul_distrib, ← exp_sum, prod_const, card_univ, Fintype.card_fin]
        refine mul_le_of_le_one_left (by positivity) (exp_le_one_iff.2 ?_)
        simp only [sum_sub_distrib, ← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [sub_nonpos, div_le_iff₀ (by positivity)]; linarith
    refine le_trans (le_of_eq ?_) ((unif_le T _ one).trans ?_)
    · congr; ext; congr
    rw [Par.δ, mul_div_assoc, ← hB]
    refine mul_le_mul_of_nonneg_right ?_ (by unfold cnt; positivity)
    rw [card_product, card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_option, Fintype.card_fin,
      show h + 1 + h * P.J - 1 = h * P.J + h by omega, Nat.choose_symm_add, ← mul_add_one, Nat.cast_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_le_univ _).trans_eq (c.card s))) (by positivity)
  · rintro χ μ2 A σ0 σ1 Δ l U ⟨z, a⟩ ⟨z', a'⟩ nb ⟨u, sa, sz, cm⟩ ⟨u', sa', sz', cm'⟩ q0 q1 q0' q1'
    dsimp only at u sa sz cm u' sa' sz' cm'
    let x : Idx m n t → R := fun j => a' * z j - a * z' j
    have red := c.total_red χ A σ0 σ1 s Δ l x fun i => by
      have k := congrFun cm i
      have k' := congrFun cm' i
      simp only [com, mulVec, dotProduct, Pi.add_apply] at k k' ⊢
      simp only [x, map_sub, map_mul, mul_sub, sum_sub_distrib, mul_left_comm _ (c.red a'), mul_left_comm _ (c.red a),
        ← mul_sum]
      linear_combination c.red a' * k - c.red a * k'
    have e : (c.dot s l fun j => c.red (x j))
        = c.e (c.red a * c.red a') s * (c.dot s l (c.view (z, a)) - c.dot s l (c.view (z', a'))) := by
      have i := Ring.mul_inverse_cancel _ u
      have i' := Ring.mul_inverse_cancel _ u'
      rw [dot, dot, dot, ← Pi.sub_apply (c.e _), ← map_sub, ← Pi.mul_apply (c.e _), ← map_mul, ← sum_sub_distrib, mul_sum]
      refine congrArg (c.e · s) (sum_congr rfl fun j _ => ?_)
      simp only [x, view, map_sub, map_mul]
      linear_combination (-(l j * c.red a' * c.red (z (.inl j)))) * i + l j * c.red a * c.red (z' (.inl j)) * i'
    by_contra ne
    have un : c.e (c.red a * c.red a') s ≠ 0 := (((u.mul u').map c.e).map (Pi.evalRingHom c.F s)).ne_zero
    set X := cen μ2 z a
    set X' := cen μ2 z' a'
    let G : Fin h → ℝ := fun k => (‖c.ζ k a'‖ * √(∑ j, ‖c.ζ k (X j)‖ ^ 2) + ‖c.ζ k a‖ * √(∑ j, ‖c.ζ k (X' j)‖ ^ 2)) / 2
    have G0 : ∀ k, 0 ≤ G k := fun k => by positivity
    have sG : ∑ k, G k ≤ h * B := by
      simp only [G, ← sum_div, sum_add_distrib]
      linarith [c.size_le τ0 β0 sa' sz, c.size_le τ0 β0 sa sz']
    let F : Fin h → ℕ := fun k => ⌊G k / (B / P.J)⌋₊
    have sF : ∑ k, F k ≤ h * P.J := by
      have : ∑ k, (F k : ℝ) ≤ h * P.J := by
        refine (sum_le_sum fun k _ => Nat.floor_le (div_nonneg (G0 k) (by positivity))).trans ?_
        rw [← sum_div, div_le_iff₀ (by positivity)]
        exact sG.trans_eq (by field_simp)
      exact_mod_cast this
    refine nb ⟨(-c.dot s l fun j => c.red (x j), Finsupp.equivFunOnFinite.symm fun o => o.elim (h * P.J - ∑ k, F k) F),
      mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_finsuppAntidiag.2 ⟨?_, subset_univ _⟩⟩, _, red, ?_⟩
    · rw [e]; exact neg_ne_zero.2 (mul_ne_zero un (sub_ne_zero.2 ne))
    · rw [Fintype.sum_option]; exact Nat.sub_add_cancel sF
    · have r := c.total_le χ σ0 σ1 X ϱ0 (not_lt.1 q0) (not_lt.1 q1)
      have r' := c.total_le χ σ0 σ1 X' ϱ0 (not_lt.1 q0') (not_lt.1 q1')
      rw [mul_pow, sq_sqrt zero_le_two, two_mul ((2 * P.ϱ1 + 1) ^ 2)]
      refine le_trans ?_ (add_le_add r r')
      rw [rel, rel, ← add_div, ← sum_add_distrib]
      refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) hp.le
      have w := two (c.ζ k a') (c.ζ k a) (fun r => c.ζ k (c.total χ σ0 σ1 X r)) (fun r => c.ζ k (c.total χ σ0 σ1 X' r))
        (by positivity) (by positivity) (c.total_zero χ σ0 σ1 X k) (c.total_zero χ σ0 σ1 X' k)
      have d : ∀ r, c.ζ k a' * c.ζ k (c.total χ σ0 σ1 X r) - c.ζ k a * c.ζ k (c.total χ σ0 σ1 X' r)
          = 2 * c.ζ k (c.total χ σ0 σ1 x r) := fun r => by
        have i := c.total_lin χ σ0 σ1 a' a X X' r
        have j := c.total_lin χ σ0 σ1 2 0 x x r
        rw [show (fun j => a' * X j - a * X' j) = fun j => 2 * x j - 0 * x j from
          funext fun j => by simp only [X, X', x, cen]; ring, j] at i
        have := congrArg (c.ζ k) i
        simpa [map_ofNat] using this.symm
      simp only [d, norm_mul, mul_pow, ← mul_sum, Complex.norm_ofNat] at w
      have lt : G k ≤ (F k + 1) * (B / P.J) := (div_le_iff₀ (by positivity)).1 (Nat.lt_floor_add_one _).le
      have lt2 := pow_le_pow_left₀ (G0 k) lt 2
      show _ / ((F k + 1) * (B / P.J)) ^ 2 ≤ _
      rw [div_le_iff₀' (by positivity)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right lt2 (by positivity))
      simp only [G, div_pow]; linarith
end Cyc
end LatticeFold

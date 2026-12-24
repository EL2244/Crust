import Glaze.Lasting.Proof.ColumnsBounds

/-! # The choice of columns after a fresh value

A union over the families of columns bounds the chance by `ε` times the mean of a product `Ψ`, and two potentials bound
this mean. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Lasting

open Finset
open scoped Classical

variable {V f n b : ℕ}

/-- The product `Ψ` over the unmarked pairs of one verifier. -/
def spread (v : Fin V) (m : Set (Fin V × Fin f)) (G : Fin V × Fin f → Fin n → Finset (Fin (2 ^ b))) : ℝ :=
  ∏ j, factor m (v, j) 1 (∏ c, (1 + inv (G (v, j) c)))

/-- The potential with the slope `a`. -/
def line (a : ℝ) (v : Fin V) (m : Set (Fin V × Fin f)) (G : Fin V × Fin f → Fin n → Finset (Fin (2 ^ b))) : ℝ :=
  ∏ j, factor m (v, j) 1 (1 + a * gain (G (v, j)))

theorem factor_le {Pair : Type} {m : Set Pair} {p : Pair} {lo lo' x x' : ℝ} (h : lo ≤ lo') (h' : x ≤ x') :
    factor m p lo x ≤ factor m p lo' x' := by
  unfold factor; split_ifs; exacts [h, h']

theorem factor_pow {Pair : Type} {m : Set Pair} {p : Pair} (x : ℝ) (k : ℕ) : factor m p 1 x ^ k = factor m p 1 (x ^ k) := by
  unfold factor; split_ifs; exacts [one_pow k, rfl]

theorem one_add_inv_nonneg (g : Fin n → Finset (Fin (2 ^ b))) : 0 ≤ ∏ c, (1 + inv (g c)) :=
  prod_nonneg fun _ _ => add_nonneg zero_le_one (inv_pos _).le

theorem spread_nonneg (v : Fin V) (m : Set (Fin V × Fin f)) (G : Fin V × Fin f → Fin n → Finset (Fin (2 ^ b))) :
    0 ≤ spread v m G := prod_nonneg fun _ _ => le_factor zero_le_one (one_add_inv_nonneg _)

theorem one_le_line {a : ℝ} (ha : 0 ≤ a) (v : Fin V) (m : Set (Fin V × Fin f))
    (G : Fin V × Fin f → Fin n → Finset (Fin (2 ^ b))) : 1 ≤ line a v m G :=
  one_le_prod_real _ fun _ => le_factor le_rfl (le_add_of_nonneg_right (mul_nonneg ha (gain_nonneg _)))

theorem super_line {a : ℝ} (ha : 0 ≤ a) (v : Fin V) : Super (line (f := f) (n := n) (b := b) a v) :=
  super_prod (fun j : Fin f => (v, j)) (fun _ _ e => (Prod.mk.inj e).2) (fun _ => 1) (fun _ x => 1 + a * gain x)
    (fun _ => zero_le_one) (fun _ _ => add_nonneg zero_le_one (mul_nonneg ha (gain_nonneg _))) fun _ x A => by
      have := mul_le_mul_of_nonneg_left (vol_mul_gain x A) ha
      linarith

theorem sum_line_le {a : ℝ} (ha : 0 ≤ a) (v : Fin V) (σ : Strategy V f n b) (t : ℕ) :
    ∑ Δ : Digits V f n b, line a v (play σ Δ start t).marked (play σ Δ start t).fits ≤
      Fintype.card (Digits V f n b) * (1 + a) ^ f := by
  refine ((super_line ha v).play σ t).all.trans (le_of_eq ?_)
  simp only [line, start, factor_not (Set.notMem_empty _), gain_univ, mul_one, prod_const, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]

theorem one_le_theta (n b : ℕ) : 1 ≤ theta n b := one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem spread_le_line (v : Fin V) (m : Set (Fin V × Fin f)) (G : Fin V × Fin f → Fin n → Finset (Fin (2 ^ b))) :
    spread v m G ≤ line (theta n b - 1) v m G :=
  prod_le_prod₀ (fun _ _ => le_factor zero_le_one (one_add_inv_nonneg _)) fun j _ => factor_le le_rfl (by
    have := prod_one_add_le (univ : Finset (Fin n)) (a := 1 / 2 ^ b) (by positivity) fun c => one_le_mul_inv (G (v, j) c)
    rw [card_univ, Fintype.card_fin n] at this
    refine le_trans (le_of_eq (prod_congr rfl fun c _ => ?_)) this
    rw [card_digit]
    field_simp)

theorem spread_pow_le_line (hb : 1 ≤ b) (v : Fin V) (m : Set (Fin V × Fin f))
    (G : Fin V × Fin f → Fin n → Finset (Fin (2 ^ b))) : spread v m G ^ b ≤ line (theta n b ^ b) v m G := by
  rw [spread, ← prod_pow]
  refine prod_le_prod₀ (fun _ _ => pow_nonneg (le_factor zero_le_one (one_add_inv_nonneg _)) _) fun j _ => ?_
  rw [factor_pow]
  refine factor_le le_rfl (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
  rw [← prod_pow, theta, ← pow_mul, mul_comm n, pow_mul, gain, ← Fin.prod_const n, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun c _ => pow_nonneg (add_nonneg zero_le_one (inv_pos _).le) _) fun c _ => ?_
  rw [card_digit]
  exact one_add_pow_le hb (card_digit b ▸ one_le_mul_inv _) (inv_le_one _)

/-- The mean of `Ψ` at a verifier that the verdicts name. -/
theorem sum_spread_le (hb : 1 ≤ b) (σ : Strategy V f n b) (t : ℕ) (v : List Bool → Fin V) :
    ∑ Δ : Digits V f n b, spread (v (play σ Δ start t).verdicts) (play σ Δ start t).marked (play σ Δ start t).fits ≤
      Fintype.card (Digits V f n b) * phi V f n b := by
  have hθ := one_le_theta n b
  have hC : (0 : ℝ) < Fintype.card (Digits V f n b) := by exact_mod_cast Fintype.card_pos
  rw [phi, mul_min_of_nonneg _ _ hC.le]
  refine le_min ?_ ?_
  · have h0 : 0 ≤ theta n b - 1 := by linarith
    calc _ ≤ ∑ Δ : Digits V f n b,
          (1 + ∑ u, (line (theta n b - 1) u (play σ Δ start t).marked (play σ Δ start t).fits - 1)) :=
          sum_le_sum fun Δ _ => by
            have := single_le_sum (f := fun u => line (theta n b - 1) u (play σ Δ start t).marked (play σ Δ start t).fits - 1)
              (fun u _ => sub_nonneg.2 (one_le_line h0 u _ _)) (mem_univ (v (play σ Δ start t).verdicts))
            have := spread_le_line (v (play σ Δ start t).verdicts) (play σ Δ start t).marked (play σ Δ start t).fits
            linarith
      _ ≤ _ := by
          rw [sum_add_distrib, sum_comm]
          have := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin V))) => sum_line_le h0 u σ t
          simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, add_sub_cancel] at this ⊢
          linarith
  · have h0 : 0 ≤ theta n b ^ b := by positivity
    have h1 : ∑ Δ : Digits V f n b, spread (v (play σ Δ start t).verdicts) (play σ Δ start t).marked
        (play σ Δ start t).fits ^ b ≤ Fintype.card (Digits V f n b) * (V * (1 + theta n b ^ b) ^ f) := by
      calc _ ≤ ∑ Δ : Digits V f n b, ∑ u, line (theta n b ^ b) u (play σ Δ start t).marked (play σ Δ start t).fits :=
            sum_le_sum fun Δ _ => (spread_pow_le_line hb _ _ _).trans (single_le_sum
              (f := fun u => line (theta n b ^ b) u (play σ Δ start t).marked (play σ Δ start t).fits)
              (fun u _ => zero_le_one.trans (one_le_line h0 u _ _)) (mem_univ _))
        _ ≤ _ := by
            rw [sum_comm]
            refine (sum_le_sum fun u _ => sum_line_le h0 u σ t).trans (le_of_eq ?_)
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    have h2 := (pow_sum_div_card_le_sum_pow (s := univ) (fun (Δ : Digits V f n (k + 1)) _ => spread_nonneg
      (v (play σ Δ start t).verdicts) (play σ Δ start t).marked (play σ Δ start t).fits) k).trans h1
    have hS := sum_nonneg fun (Δ : Digits V f n (k + 1)) (_ : Δ ∈ univ) => spread_nonneg
      (v (play σ Δ start t).verdicts) (play σ Δ start t).marked (play σ Δ start t).fits
    set S := ∑ Δ : Digits V f n (k + 1), spread (v (play σ Δ start t).verdicts) (play σ Δ start t).marked
      (play σ Δ start t).fits
    rw [card_univ] at h2
    set C : ℝ := (Fintype.card (Digits V f n (k + 1)) : ℝ)
    have h3 : (S / C) ^ (k + 1) ≤ V * (1 + theta n (k + 1) ^ (k + 1)) ^ f := by
      rw [div_pow, pow_succ C, ← div_div, div_le_iff₀' hC]
      exact h2
    rw [← div_le_iff₀' hC, div_eq_mul_one_div (f : ℝ), Real.rpow_natCast_mul (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity), one_div,
      Real.le_rpow_inv_iff_of_pos (div_nonneg hS hC.le) (by positivity) (by positivity), Real.rpow_natCast]
    exact h3

/-- After the fresh value shows, from any state. -/
theorem after_fresh {Fresh : Type} [Fintype Fresh] {ε : ℝ} (v : List Bool → Fin V) (S : List Bool → Finset (Fin f))
    (B : List Bool → (Fin f → Finset (Fin n)) → Fresh → Prop) (τ : Fresh → Strategy V f n b)
    (hB : ∀ h J, ∑ x, ind (B h J x) ≤ ε) :
    Below (fun (Δ : Digits V f n b) s₀ => ∑ x, ind (∃ t, (∀ j ∈ S s₀.verdicts, (v s₀.verdicts, j) ∉ (play (τ x) Δ s₀ t).marked) ∧
        B s₀.verdicts (fun j => if j ∈ S s₀.verdicts then (play (τ x) Δ s₀ t).known (v s₀.verdicts, j) else ∅) x))
      fun _ s₀ => ε * spread (v s₀.verdicts) s₀.marked s₀.fits := by
  intro s₀ D hD
  beta_reduce
  generalize s₀.verdicts = h
  let X : Finset (Digits V f n b) := @Fintype.piFinset _ (fun x y => Classical.propDecidable (x = y)) _ _ D
  let fam := Fintype.piFinset fun j => if j ∈ S h then (univ : Finset (Finset (Fin n))) else {∅}
  let Φ := fun (J : Fin f → Finset (Fin n)) (m : Set (Fin V × Fin f)) (G : Fin V × Fin f → Fin n → Finset (Fin (2 ^ b))) =>
    ∏ j, factor m (v h, j) (if j ∈ S h then 0 else 1) (reach (J j) (G (v h, j)))
  let E := fun (J : Fin f → Finset (Fin n)) (s : State (Fin V × Fin f) (Fin n) (Fin (2 ^ b))) =>
    ∀ j ∈ S h, (v h, j) ∉ s.marked ∧ J j ⊆ s.known (v h, j)
  have lo : ∀ j, (0 : ℝ) ≤ if j ∈ S h then 0 else 1 := fun j => by split_ifs <;> norm_num
  have pos : ∀ J m G, 0 ≤ Φ J m G := fun J m G => prod_nonneg fun j _ => le_factor (lo j) (reach_nonneg _ _)
  have out : ∀ J ∈ fam, ∀ j ∉ S h, J j = ∅ := fun J hJ j hj => by simpa [hj] using Fintype.mem_piFinset.1 hJ j
  have hit : ∀ J ∈ fam, ∀ x, ∑ Δ ∈ X, ind (∃ t, E J (play (τ x) Δ s₀ t)) ≤
      ∑ _Δ ∈ X, Φ J s₀.marked s₀.fits := fun J hJ x =>
    (super_prod (fun j : Fin f => (v h, j)) (fun _ _ e => (Prod.mk.inj e).2) _ (fun j => reach (J j)) lo
      (fun _ _ => reach_nonneg _ _) fun j g A => by
        by_cases hj : j ∈ S h
        · rw [if_pos hj, mul_zero, add_zero]
          exact vol_mul_reach _ g A
        · simp [hj, out J hJ j hj, reach]).hit (τ x) (pos J) (E J) (fun s hs => one_le_prod_real _ fun j => by
        by_cases hj : j ∈ S h
        · rw [factor_not (hs j hj).1]
          exact (prod_eq_one fun c hc => inv_of_card (mem_filter.1 ((hs j hj).2 hc)).2).ge
        · exact le_factor (if_neg hj).ge (by simp [out J hJ j hj, reach])) s₀ D hD
  have total : ∑ J ∈ fam, Φ J s₀.marked s₀.fits ≤ spread (v h) s₀.marked s₀.fits := by
    refine (prod_univ_sum _ fun j J => factor s₀.marked (v h, j) (if j ∈ S h then 0 else 1)
      (reach J (s₀.fits (v h, j)))).symm.trans_le ?_
    refine prod_le_prod₀ (fun j _ => sum_nonneg fun _ _ => le_factor (lo j) (reach_nonneg _ _)) fun j _ => ?_
    by_cases hm : (v h, j) ∈ s₀.marked
    · simp only [factor_mem hm]
      by_cases hj : j ∈ S h <;> simp [hj]
    · simp only [factor_not hm]
      by_cases hj : j ∈ S h
      · rw [if_pos hj, prod_one_add, powerset_univ]
        exact le_rfl
      · rw [if_neg hj, sum_singleton, reach, prod_empty]
        exact one_le_prod_real _ fun c => le_add_of_nonneg_right (inv_pos _).le
  have hε : 0 ≤ ε := (sum_nonneg fun x _ => ind_nonneg _).trans (hB h fun _ => ∅)
  calc _ ≤ ∑ Δ ∈ X, ∑ x, ∑ J ∈ fam, ind (B h J x) * ind (∃ t, E J (play (τ x) Δ s₀ t)) :=
        sum_le_sum fun Δ _ => sum_le_sum fun x _ => ind_le
          (sum_nonneg fun J _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)) fun ⟨t, h1, h2⟩ => by
            refine le_trans ?_ (single_le_sum (f := fun J => ind (B h J x) * ind (∃ t, E J (play (τ x) Δ s₀ t)))
              (fun J _ => mul_nonneg (ind_nonneg _) (ind_nonneg _))
              (a := fun j => if j ∈ S h then (play (τ x) Δ s₀ t).known (v h, j) else ∅)
              (Fintype.mem_piFinset.2 fun j => by by_cases hj : j ∈ S h <;> simp [hj]))
            rw [ind_pos h2, ind_pos ⟨t, fun j hj => ⟨h1 j hj, by simp [hj]⟩⟩, mul_one]
    _ = ∑ J ∈ fam, ∑ x, ind (B h J x) * ∑ Δ ∈ X, ind (∃ t, E J (play (τ x) Δ s₀ t)) := by
        rw [sum_comm, sum_congr rfl fun x _ => sum_comm, sum_comm]
        simp only [mul_sum]
    _ ≤ ∑ J ∈ fam, ε * ∑ _Δ ∈ X, Φ J s₀.marked s₀.fits := sum_le_sum fun J hJ => by
        refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hit J hJ x) (ind_nonneg _)).trans ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hB h J) (sum_nonneg fun _ _ => pos _ _ _)
    _ ≤ _ := by
        rw [← mul_sum, sum_comm, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => total) hε

theorem choiceClaim : ChoiceClaim := by
  intro V f n b Fresh _ ε σ t₀ v S B τ hb hB
  have hε : 0 ≤ ε := le_trans (by unfold chance; positivity) (hB [] fun _ => ∅)
  have hC : (0 : ℝ) < Fintype.card (Digits V f n b) := by exact_mod_cast Fintype.card_pos
  have hφ : 0 ≤ phi V f n b := le_of_mul_le_mul_left (by
    rw [mul_zero]
    exact (sum_nonneg fun _ _ => spread_nonneg _ _ _).trans (sum_spread_le hb σ t₀ v)) hC
  rcases isEmpty_or_nonempty Fresh with hF | hF
  · rw [chance, Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    exact mul_nonneg hφ hε
  have hF' : (0 : ℝ) < Fintype.card Fresh := by exact_mod_cast Fintype.card_pos
  have h1 := ((after_fresh (ε := ε * Fintype.card Fresh) v S B τ fun h J => by
    have := hB h J
    rwa [chance_eq, div_le_iff₀ hF'] at this).play σ t₀).all
  have h2 := mul_le_mul_of_nonneg_left (sum_spread_le hb σ t₀ v) (mul_nonneg hε hF'.le)
  rw [chance_eq, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (mul_pos hC hF')]
  rw [← mul_sum] at h1
  refine h1.trans (h2.trans (le_of_eq ?_))
  ring

end Glaze.Lasting

end

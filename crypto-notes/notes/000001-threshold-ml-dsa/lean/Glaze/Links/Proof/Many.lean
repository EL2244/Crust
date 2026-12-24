import Glaze.Links.Proof.Hull

/-! # Digits on many links

Each link has a slot, which holds its martingale, and zero after a failure. A line in the sum of the slots of a pair bounds the
product `Ψ` of the link that is named, and the product of these lines over the provers is a potential. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Links

open Finset Glaze.Lasting
open scoped Classical

theorem manyKnownClaim : ManyKnownClaim := by
  intro V f q n b g σ
  have hK : (0 : ℝ) < 2 ^ (g * b) := by positivity
  have sup : Super fun (m : Set (Link V f q)) (G : Link V f q → Fin n → Finset (Fin (2 ^ b))) =>
      ∑ p, ∏ _i : Unit, factor m p 0 (gain (G p) / 2 ^ (g * b)) :=
    Super.sum univ fun p => super_prod (fun _ : Unit => p) (fun _ _ _ => rfl) (fun _ => 0) (fun _ x => gain x / 2 ^ (g * b))
      (fun _ => le_rfl) (fun _ _ => div_nonneg (gain_nonneg _) hK.le) fun _ x A => by
        rw [mul_zero, add_zero, ← mul_div_assoc, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (vol_mul_gain x A) hK.le
  have pos : ∀ (m : Set (Link V f q)) (G : Link V f q → Fin n → Finset (Fin (2 ^ b))) p,
      0 ≤ ∏ _i : Unit, factor m p 0 (gain (G p) / 2 ^ (g * b)) := fun m G p =>
    prod_nonneg fun _ _ => le_factor le_rfl (div_nonneg (gain_nonneg _) hK.le)
  have := (sup.hit σ (fun m G => sum_nonneg fun p _ => pos m G p) (fun s => ∃ p, p ∉ s.marked ∧ g ≤ (s.known p).card)
    fun s ⟨p, hp, hg⟩ => le_trans (by
      rw [Fintype.prod_unique, factor_not hp, one_le_div hK, mul_comm, pow_mul, ← card_digit]
      exact pow_le_gain _ hg) (single_le_sum (fun p _ => pos _ _ p) (mem_univ p))).all
  rw [chance_eq, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  refine this.trans (le_of_eq ?_)
  simp only [start, Fintype.prod_unique, factor_not (Set.notMem_empty _), gain_univ, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  ring

section
variable {Pair Col Digit : Type} [Fintype Pair] [Fintype Col] [Fintype Digit]

/-- The slot of a link. -/
def slot (m : Set Pair) (G : Pair → Col → Finset Digit) (p : Pair) : ℝ := factor m p 0 (gain (G p))

theorem slot_nonneg (m : Set Pair) (G : Pair → Col → Finset Digit) (p : Pair) : 0 ≤ slot m G p :=
  le_factor le_rfl (gain_nonneg _)

theorem super_slot (Ψ : (Pair → ℝ) → ℝ) (hΨ : ∀ N : Pair → ℝ, (∀ p, 0 ≤ N p) → ∀ p, ∃ α β, 0 ≤ β ∧
    ∀ N' : Pair → ℝ, (∀ r, r ≠ p → N' r = N r) → Ψ N' = α + β * N' p) :
    Super fun m (G : Pair → Col → Finset Digit) => Ψ (slot m G) := fun m G p A hp => by
  obtain ⟨α, β, β0, h⟩ := hΨ _ (slot_nonneg m G) p
  beta_reduce
  rw [h (slot m G) fun _ _ => rfl, h (slot (insert p m) G) fun r e => factor_insert e _ _,
    h (slot m (Function.update G p fun c => G p c ∩ A c)) fun r e => by simp only [slot, Function.update_of_ne e]]
  simp only [slot, Function.update_self, factor_not hp, factor_mem (Set.mem_insert _ _)]
  have := mul_le_mul_of_nonneg_left (vol_mul_gain (G p) A) β0
  linarith

end

variable {V f q n b : ℕ}

theorem super_lift {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (v : Fin V) :
    Super fun m (G : Link V f q → Fin n → Finset (Fin (2 ^ b))) => lift a c v (slot m G) :=
  super_slot _ fun _ hN p => lift_affine' ha hc v hN p

/-- The product `Ψ` over named links that have not ended. -/
def spread (e : Fin f → Link V f q) (m : Set (Link V f q)) (G : Link V f q → Fin n → Finset (Fin (2 ^ b))) : ℝ :=
  ∏ j, factor m (e j) 1 (∏ c, (1 + inv (G (e j) c)))

theorem one_add_inv_nonneg (g : Fin n → Finset (Fin (2 ^ b))) : 0 ≤ ∏ c, (1 + inv (g c)) :=
  prod_nonneg fun _ _ => add_nonneg zero_le_one (inv_pos _).le

/-- A line that starts at 1 or higher lies above the product of one link, and under the hull at `q`. -/
theorem exists_line (hb : 1 ≤ b) (hq : 1 ≤ q) : ∃ a c : ℝ, 1 ≤ a ∧ 0 ≤ c ∧ a + c * q ≤ theta n b * hull (2 ^ b) q ∧
    ∀ g : Fin n → Finset (Fin (2 ^ b)), ∏ i, (1 + inv (g i)) ≤ a + c * gain g := by
  have hK : (2 : ℝ) ≤ 2 ^ b := le_self_pow₀ one_le_two (by omega)
  have hθ : 1 ≤ theta n b := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  rw [hull_eq hK]
  generalize ⌊Real.logb (2 ^ b) (q : ℝ)⌋₊ = k
  by_cases h : theta n b * cut (2 ^ b) k < 1
  · refine ⟨1, theta n b - 1, le_rfl, by linarith, ?_, fun g => ?_⟩
    · rw [mul_comm]; exact union_le_line hK k hθ (by exact_mod_cast hq) h
    · have := prod_one_add_le (univ : Finset (Fin n)) (a := 1 / 2 ^ b) (by positivity) fun c => one_le_mul_inv (g c)
      rw [card_univ, Fintype.card_fin n] at this
      refine le_trans (le_of_eq (prod_congr rfl fun c _ => ?_)) this
      rw [card_digit]
      field_simp
  · refine ⟨theta n b * cut (2 ^ b) k, theta n b * slope (2 ^ b) k, not_lt.1 h,
      mul_nonneg (by linarith) (slope_nonneg hK k), le_of_eq (by ring), fun g => ?_⟩
    have low : ∀ i, 1 ≤ (2 : ℝ) ^ b * inv (g i) := fun i => card_digit b ▸ one_le_mul_inv (g i)
    have high : ∀ i, (2 : ℝ) ^ b * inv (g i) ≤ 2 ^ b := fun i => mul_le_of_le_one_right (by positivity) (inv_le_one _)
    have := mul_le_mul_of_nonneg_left (prod_le_line hK univ low high k) (by linarith : 0 ≤ theta n b)
    rw [gain, card_digit, mul_assoc, ← mul_add]
    refine le_trans ?_ this
    rw [theta, ← Fin.prod_const n, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => add_nonneg zero_le_one (inv_pos _).le) fun i _ => ?_
    have l := low i
    generalize inv (g i) = u at l
    set K : ℝ := 2 ^ b
    have K1 : 0 < K - 1 := by linarith
    have K0 : 0 < K := by linarith
    have e : (1 + 1 / K) * (1 + (K * u - 1) / (K - 1)) - (1 + u) = 2 * (K * u - 1) / (K * (K - 1)) := by
      field_simp; ring
    have : 0 ≤ 2 * (K * u - 1) / (K * (K - 1)) := div_nonneg (by linarith) (by positivity)
    linarith

/-- After the fresh value shows, from any state. -/
theorem after_fresh {Fresh : Type} [Fintype Fresh] {ε : ℝ} (e : List Bool → Fin f → Link V f q)
    (he : ∀ h, Function.Injective (e h)) (S : List Bool → Finset (Fin f))
    (B : List Bool → (Fin f → Finset (Fin n)) → Fresh → Prop)
    (τ : Fresh → List Bool → Test (Link V f q) (Fin n) (Fin (2 ^ b))) (hB : ∀ h J, ∑ x, ind (B h J x) ≤ ε) :
    Below (fun (Δ : Digits V f q n b) s₀ => ∑ x, ind (∃ t, (∀ j ∈ S s₀.verdicts, e s₀.verdicts j ∉ (play (τ x) Δ s₀ t).marked) ∧
        B s₀.verdicts (fun j => if j ∈ S s₀.verdicts then (play (τ x) Δ s₀ t).known (e s₀.verdicts j) else ∅) x))
      fun _ s₀ => ε * spread (e s₀.verdicts) s₀.marked s₀.fits := by
  intro s₀ D hD
  beta_reduce
  generalize s₀.verdicts = h
  let X : Finset (Digits V f q n b) := @Fintype.piFinset _ (fun x y => Classical.propDecidable (x = y)) _ _ D
  let fam := Fintype.piFinset fun j => if j ∈ S h then (univ : Finset (Finset (Fin n))) else {∅}
  let Φ := fun (J : Fin f → Finset (Fin n)) (m : Set (Link V f q)) (G : Link V f q → Fin n → Finset (Fin (2 ^ b))) =>
    ∏ j, factor m (e h j) (if j ∈ S h then 0 else 1) (reach (J j) (G (e h j)))
  let E := fun (J : Fin f → Finset (Fin n)) (s : State (Link V f q) (Fin n) (Fin (2 ^ b))) =>
    ∀ j ∈ S h, e h j ∉ s.marked ∧ J j ⊆ s.known (e h j)
  have lo : ∀ j, (0 : ℝ) ≤ if j ∈ S h then 0 else 1 := fun j => by split_ifs <;> norm_num
  have pos : ∀ J m G, 0 ≤ Φ J m G := fun J m G => prod_nonneg fun j _ => le_factor (lo j) (reach_nonneg _ _)
  have out : ∀ J ∈ fam, ∀ j ∉ S h, J j = ∅ := fun J hJ j hj => by simpa [hj] using Fintype.mem_piFinset.1 hJ j
  have hit : ∀ J ∈ fam, ∀ x, ∑ Δ ∈ X, ind (∃ t, E J (play (τ x) Δ s₀ t)) ≤
      ∑ _Δ ∈ X, Φ J s₀.marked s₀.fits := fun J hJ x =>
    (super_prod (e h) (he h) _ (fun j => reach (J j)) lo
      (fun _ _ => reach_nonneg _ _) fun j g A => by
        by_cases hj : j ∈ S h
        · rw [if_pos hj, mul_zero, add_zero]
          exact vol_mul_reach _ g A
        · simp [hj, out J hJ j hj, reach]).hit (τ x) (pos J) (E J) (fun s hs => one_le_prod_real _ fun j => by
        by_cases hj : j ∈ S h
        · rw [factor_not (hs j hj).1]
          exact (prod_eq_one fun c hc => inv_of_card (mem_filter.1 ((hs j hj).2 hc)).2).ge
        · exact le_factor (if_neg hj).ge (by simp [out J hJ j hj, reach])) s₀ D hD
  have total : ∑ J ∈ fam, Φ J s₀.marked s₀.fits ≤ spread (e h) s₀.marked s₀.fits := by
    refine (prod_univ_sum _ fun j J => factor s₀.marked (e h j) (if j ∈ S h then 0 else 1)
      (reach J (s₀.fits (e h j)))).symm.trans_le ?_
    refine prod_le_prod₀ (fun j _ => sum_nonneg fun _ _ => le_factor (lo j) (reach_nonneg _ _)) fun j _ => ?_
    by_cases hm : e h j ∈ s₀.marked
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
              (a := fun j => if j ∈ S h then (play (τ x) Δ s₀ t).known (e h j) else ∅)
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

/-- A factor of this form grows with the factor of a pair, and for no provers it is 1. -/
theorem factor_mono {x y : ℝ} (pin : Fin f → Fin q) (h : 1 ≤ q → 0 ≤ x ∧ x ≤ y) :
    1 + (V : ℝ) * (x ^ f - 1) ≤ 1 + V * (y ^ f - 1) := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp
  · obtain ⟨h0, h1⟩ := h (pin ⟨0, hf⟩).pos
    exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right (pow_le_pow_left₀ h0 h1 f) 1) (Nat.cast_nonneg V)) 1

theorem manyClaim : ManyClaim := by
  intro V f q n b Fresh _ ε σ t₀ v S pin B τ hb hB
  have hε : 0 ≤ ε := le_trans (by unfold chance; positivity) (hB [] fun _ => ∅)
  have hC : (0 : ℝ) < Fintype.card (Digits V f q n b) := by exact_mod_cast Fintype.card_pos
  obtain ⟨a, c, ha, hc, top, line⟩ := exists_line (n := n) (q := max q 1) hb (le_max_right _ _)
  have a0 : 0 ≤ a := zero_le_one.trans ha
  have hφ : 1 + V * ((a + c * q) ^ f - 1) ≤ phiMany V f q n b := factor_mono (pin []) fun hq =>
    ⟨by positivity, by rwa [max_eq_left hq] at top⟩
  have h0 : 0 ≤ 1 + V * ((a + c * q) ^ f - 1) := add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg V)
    (sub_nonneg.2 (one_le_pow₀ (ha.trans (le_add_of_nonneg_right (by positivity))))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hφ hε)
  rcases isEmpty_or_nonempty Fresh with hF | hF
  · rw [chance, Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    exact mul_nonneg h0 hε
  have hF' : (0 : ℝ) < Fintype.card Fresh := by exact_mod_cast Fintype.card_pos
  have h1 := ((after_fresh (ε := ε * Fintype.card Fresh) (fun h j => (v h, j, pin h j))
    (fun _ _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1) S B τ fun h J => by
      have := hB h J
      rwa [chance_eq, div_le_iff₀ hF'] at this).play σ t₀).all
  have each : ∀ u : Fin V, ∑ Δ : Digits V f q n b, lift a c u (slot (play σ Δ start t₀).marked (play σ Δ start t₀).fits) ≤
      Fintype.card (Digits V f q n b) * (a + c * q) ^ f := fun u => by
    refine ((super_lift a0 hc u).play σ t₀).all.trans (le_of_eq ?_)
    have : slot (start : State (Link V f q) (Fin n) (Fin (2 ^ b))).marked (start : State (Link V f q) (Fin n) (Fin (2 ^ b))).fits =
        fun _ => 1 := funext fun p => (factor_not (Set.notMem_empty _) _ _).trans gain_univ
    rw [this, lift_one, sum_const, card_univ, nsmul_eq_mul]
  have h2 : ∑ Δ : Digits V f q n b, spread (fun j => (v (play σ Δ start t₀).verdicts, j, pin (play σ Δ start t₀).verdicts j))
      (play σ Δ start t₀).marked (play σ Δ start t₀).fits ≤ Fintype.card (Digits V f q n b) * (1 + V * ((a + c * q) ^ f - 1)) := by
    refine (sum_le_sum fun Δ _ => le_lift ha hc (v (play σ Δ start t₀).verdicts)
      (slot_nonneg (play σ Δ start t₀).marked (play σ Δ start t₀).fits) (pin (play σ Δ start t₀).verdicts)
      (fun j => le_factor zero_le_one (one_add_inv_nonneg _)) fun j => ?_).trans ?_
    · unfold slot factor
      split_ifs
      · linarith
      · exact line _
    · rw [sum_add_distrib, sum_comm]
      have := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin V))) => each u
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this ⊢
      linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hε hF'.le)
  rw [chance_eq, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (mul_pos hC hF')]
  rw [← mul_sum] at h1
  refine h1.trans (h3.trans (le_of_eq ?_))
  ring

end Glaze.Links

end

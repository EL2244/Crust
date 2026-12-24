import LowDegreePcd.ChargingLemma
/-! The Fourier step of Lemma 12(iv). -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle.BadLabelWeight
variable {G : Type*} [AddCommGroup G] [Fintype G]
lemma pyth {K : Type*} (N : AddSubgroup G) (s : Finset K) (θ : K → N → ℂ) (p : K → G → ℂ) (w : G → ℝ)
    (hθ : ∀ k ∈ s, ∀ n, ‖θ k n‖ = 1) (inj : ∀ k ∈ s, ∀ l ∈ s, θ k = θ l → k = l)
    (hp : ∀ k ∈ s, ∀ f (n : N), p k (f + n) = θ k n * p k f) (hw : ∀ f (n : N), w (f + n) = w f) :
    ∑ f, w f * ‖∑ k ∈ s, p k f‖ ^ 2 = ∑ k ∈ s, ∑ f, w f * ‖p k f‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', map_sum, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  refine sum_eq_single k (fun l hl ne => ?_) fun h => absurd hk h
  obtain ⟨n, hn⟩ := Function.ne_iff.1 fun e => ne (inj l hl k hk e)
  have := Equiv.sum_comp (Equiv.addRight (n : G)) fun f => (w f : ℂ) * (p k f * (starRingEnd ℂ) (p l f))
  simp only [Equiv.coe_addRight, hw, hp k hk, hp l hl, map_mul] at this
  have u : θ l n * (starRingEnd ℂ) (θ l n) = 1 := by rw [Complex.mul_conj', hθ l hl]; simp
  refine (mul_eq_zero.1 (?_ : (θ l n - θ k n) * _ = 0)).resolve_left (sub_ne_zero.2 hn)
  rw [sub_mul, sub_eq_zero]
  conv_lhs => rw [← this]
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun f _ => by linear_combination (θ k n * (w f * (p k f * (starRingEnd ℂ) (p l f)))) * u

/-- G = oracles, N1 = those vanishing on J ∪ ξ, N2 = those vanishing on J. W reads f on J ∪ ξ and has
density ≤ ε given f|J. Labels of Λ that agree mod <J ∪ ξ> agree mod <J>. -/
theorem cell_bad_weight (N1 N2 : AddSubgroup G) (W : G → Prop) (ε : ℝ) (hW : ∀ f (n : N1), W (f + n) ↔ W f)
    (den : ∀ f, LowDegreeOracle.P (fun n : N2 => W (f + n)) ≤ ε) {L : Type*} (Λ : Finset L) (χ : L → AddChar G ℂ)
    (hΛ : ∀ φ ∈ Λ, ∀ φ' ∈ Λ, (∀ n : N1, χ φ n = χ φ' n) → ∀ n : N2, χ φ n = χ φ' n) (c : L → ℂ) :
    ∑ f, (if W f then 1 else 0) * ‖∑ φ ∈ Λ, c φ * χ φ f‖ ^ 2 ≤ ε * ∑ f, ‖∑ φ ∈ Λ, c φ * χ φ f‖ ^ 2 := by
  let κ : L → N1 → ℂ := fun φ n => χ φ n
  let p : (N1 → ℂ) → G → ℂ := fun k f => ∑ φ ∈ Λ.filter (fun φ => κ φ = k), c φ * χ φ f
  have e : ∀ f, ∑ φ ∈ Λ, c φ * χ φ f = ∑ k ∈ Λ.image κ, p k f := fun f =>
    (sum_fiberwise_of_maps_to (fun φ h => mem_image_of_mem κ h) _).symm
  have py := fun w => pyth N1 (Λ.image κ) id p w
    (fun k hk n => by obtain ⟨φ, _, rfl⟩ := mem_image.1 hk; exact (χ φ).norm_apply _) (fun _ _ _ _ h => h)
    (fun k _ f n => by
      simp only [p, mul_sum]
      refine sum_congr rfl fun φ h => ?_
      rw [AddChar.map_add_eq_mul, ← (mem_filter.1 h).2]; simp only [κ, id]; ring)
  have p1 := py (fun _ => 1) fun _ _ => rfl
  simp only [one_mul] at p1
  simp only [e]
  rw [py _ fun f n => by simp only [hW], p1, mul_sum]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨φ0, h0, rfl⟩ := mem_image.1 hk
  have inv : ∀ f (n : N2), ‖p (κ φ0) (f + n)‖ = ‖p (κ φ0) f‖ := fun f n => by
    have : p (κ φ0) (f + n) = χ φ0 n * p (κ φ0) f := by
      simp only [p, mul_sum]
      refine sum_congr rfl fun φ h => ?_
      rw [AddChar.map_add_eq_mul, hΛ φ (mem_filter.1 h).1 φ0 h0 (congrFun (mem_filter.1 h).2) n]; ring
    rw [this, norm_mul, (χ φ0).norm_apply, one_mul]
  have pos : (0:ℝ) < Fintype.card N2 := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ pos
  calc _ = ∑ n : N2, ∑ f, (if W (f + n) then 1 else 0) * ‖p (κ φ0) f‖ ^ 2 := by
        rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
        refine sum_congr rfl fun n _ => ?_
        rw [← Equiv.sum_comp (Equiv.addRight (n : G))]; simp only [Equiv.coe_addRight, inv]; rfl
    _ ≤ _ := by
        rw [sum_comm, mul_sum, mul_sum]
        refine sum_le_sum fun f _ => ?_
        have := den f
        rw [P_eq_sum, div_le_iff₀ pos] at this
        rw [← sum_mul, ← mul_assoc, mul_comm _ ε]
        exact mul_le_mul_of_nonneg_right this (by positivity)
omit [Fintype G] in
/-- A homomorphism that maps N onto B makes the value uniform on every coset of N. -/
theorem coset_uniform {B : Type*} [AddCommGroup B] [Fintype B] (N : AddSubgroup G) [Fintype N] (r : G →+ B) (s : ∀ y, ∃ n ∈ N, r n = y)
    (E : B → Prop) (f : G) : LowDegreeOracle.P (fun n : N => E (r (f + n))) = LowDegreeOracle.P E := by
  have a : ∀ y, ∑ n : N, (if E (r (f + n)) then (1 : ℝ) else 0) = ∑ n : N, if E (y + r (f + n)) then 1 else 0 := fun y => by
    obtain ⟨m, hm, rfl⟩ := s y
    rw [← Equiv.sum_comp (Equiv.addLeft (⟨m, hm⟩ : N))]
    simp only [Equiv.coe_addLeft, AddSubgroup.coe_add, ← map_add, add_left_comm]
    congr!
  have c := (sum_congr rfl fun y (_ : y ∈ univ) => a y).trans (sum_comm.trans (sum_congr rfl fun (n : N) _ =>
    Equiv.sum_comp (Equiv.addRight (r (f + n))) fun y => if E y then (1 : ℝ) else 0))
  rw [sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul] at c
  rw [P_eq_sum, P_eq_sum, div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast Fintype.card_ne_zero)]
  linarith
end LowDegreeOracle.BadLabelWeight

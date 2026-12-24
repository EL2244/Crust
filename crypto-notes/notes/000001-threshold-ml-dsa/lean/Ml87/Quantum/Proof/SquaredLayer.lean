import Ml87.Quantum.Proof.SquaredAct
import Quantum.Proof.HideCoreMass
-- A copy of `Quantum.Proof.SquaredLayer` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Squared: layers -/
noncomputable section
namespace Quantum.Telling
open Classical Common Matrix Finset
variable {W : Type} {S : Regs} [Fintype W]

/-- A mean of vectors, each of which vanishes off a set that holds each basis state for a share c at most. -/
theorem mass_bar_le [Nonempty W] (r : W → S.Basis → ℂ) (M : W → S.Basis → Prop) (c : ℝ)
    (h0 : ∀ w z, ¬ M w z → r w z = 0) (hc : ∀ z, share (M · z) ≤ c) :
    mass (bar r) ≤ c * ((∑ w, mass (r w)) / Fintype.card W) := by
  have hN : (0 : ℝ) < Fintype.card W := card_pos'
  unfold mass
  rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  set G := univ.filter (M · z) with hG
  have a : ‖∑ w, r w z‖ ≤ ∑ w ∈ G, ‖r w z‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [hG, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : M w z
    · simp [h]
    · simp [h, h0 w z h]
  have b : (∑ w ∈ G, ‖r w z‖) ^ 2 ≤ #G * ∑ w ∈ G, ‖r w z‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  have d : ∑ w ∈ G, ‖r w z‖ ^ 2 ≤ ∑ w, ‖r w z‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have e : (#G : ℝ) ≤ c * Fintype.card W := by
    have k := hc z
    have : share (M · z) = #G / Fintype.card W := by unfold share; congr
    rw [this, div_le_iff₀ hN] at k; exact k
  have f : ‖bar r z‖ = ‖∑ w, r w z‖ / Fintype.card W := by
    simp [bar, Finset.sum_apply, div_eq_inv_mul]
  have s0 : 0 ≤ ∑ w ∈ G, ‖r w z‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have g : ‖∑ w, r w z‖ ^ 2 ≤ c * Fintype.card W * ∑ w, ‖r w z‖ ^ 2 :=
    ((pow_le_pow_left₀ (norm_nonneg _) a 2).trans b).trans
      (mul_le_mul e d s0 ((Nat.cast_nonneg _).trans e))
  rw [f, div_pow, div_le_iff₀ (by positivity)]
  refine g.trans (le_of_eq ?_)
  field_simp
theorem share_exists_le {ι : Type} (l : Finset ι) (P : ι → W → Prop) (ν : ℝ) (h : ∀ i ∈ l, share (P i) ≤ ν) :
    share (fun w => ∃ i ∈ l, P i w) ≤ l.card * ν := by
  have a : share (fun w => ∃ i ∈ l, P i w) ≤ ∑ i ∈ l, share (P i) := by
    unfold share
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : #(univ.filter fun w => ∃ i ∈ l, P i w) ≤ ∑ i ∈ l, #(univ.filter fun w => P i w) := by
      refine le_trans (Finset.card_le_card fun w hw => ?_) Finset.card_biUnion_le
      obtain ⟨i, hi, hp⟩ := (Finset.mem_filter.1 hw).2
      exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩
    have k := (Nat.cast_le (α := ℝ)).2 this
    rw [Nat.cast_sum] at k
    convert k
  exact a.trans ((Finset.sum_le_card_nsmul l _ ν h).trans (le_of_eq (nsmul_eq_mul _ _)))
theorem bar_add (r r' : W → S.Basis → ℂ) : bar (fun w => r w + r' w) = bar r + bar r' := by
  unfold bar; rw [Finset.sum_add_distrib, smul_add]
theorem bar_shift (l : Finset (Fin S.K)) (v : S.X → S.V) (r : W → S.Basis → ℂ) :
    bar (fun w => shift l v (r w)) = shift l v (bar r) := by
  unfold bar; rw [shift_smul, shift_sum]

theorem layerStep : LayerStep := by
  intro W _ _ S l v v' ν ψ Ψ hv hν a Ψ'
  have hN : (0 : ℝ) < Fintype.card W := card_pos'
  set c : ℝ := l.card * ν with hc
  have c0 : 0 ≤ c := by positivity
  have a0 : 0 ≤ a := by positivity
  have a2 : a ^ 2 = 4 * c := by
    show (2 * √c) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt c0]; norm_num
  let M : W → (Fin S.K → S.X) → Prop := fun w y => ∃ i ∈ l, v' w (y i) ≠ v (y i)
  have hM (y) : share (M · y) ≤ c := share_exists_le l (fun i w => v' w (y i) ≠ v (y i)) ν fun i _ => hv _
  have off (w) (z : S.Basis) (h : ¬ M w z.1) : ∀ i ∈ l, v' w (z.1 i) = v (z.1 i) := fun i hi =>
    by_contra fun k => h ⟨i, hi, k⟩
  have van (w) (χ : S.Basis → ℂ) (z : S.Basis) (h : ¬ M w z.1) : (shift l (v' w) χ - shift l v χ) z = 0 := by
    rw [Pi.sub_apply, shift_apply_congr l (v' w) χ (off w z h), sub_self]
  -- The layer moves ψ itself by a² times its squared norm, in the mean.
  have own : (∑ w, mass (shift l (v' w) ψ - shift l v ψ)) / Fintype.card W ≤ 4 * c * mass ψ := by
    have k : ∑ w, mass (shift l (v' w) ψ - shift l v ψ) ≤ ∑ w, 4 * ∑ z : S.Basis, if M w z.1 then ‖ψ z‖ ^ 2 else 0 :=
      Finset.sum_le_sum fun w _ => by convert Hiding.mass_shift_diff l (v' w) v ψ (M w) (off w)
    rw [div_le_iff₀ hN]
    refine k.trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    unfold mass
    rw [mul_assoc, mul_assoc, Finset.sum_mul, Finset.mul_sum _ _ c]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by norm_num)
    have e := hM z.1
    have e' : share (M · z.1) = #(univ.filter (M · z.1)) / Fintype.card W := by unfold share; congr
    rw [e', div_le_iff₀ hN] at e
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right e (sq_nonneg ‖ψ z‖)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
    congr
  have n0 : 0 ≤ √(mass ψ) := Real.sqrt_nonneg _
  have n2 : √(mass ψ) ^ 2 = mass ψ := Real.sq_sqrt (mass_nonneg ψ)
  have g0 := spread_nonneg ψ Ψ
  have g2 : spread ψ Ψ ^ 2 = (∑ w, mass (Ψ w - ψ)) / Fintype.card W :=
    Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => mass_nonneg _) hN.le)
  have split (w) : Ψ' w - shift l v ψ = shift l (v' w) (Ψ w - ψ) + (shift l (v' w) ψ - shift l v ψ) := by
    rw [shift_sub]; simp [Ψ']
  have h1 : spread (shift l v ψ) Ψ' ≤ spread ψ Ψ + a * √(mass ψ) := by
    have k := sqrt_sum_le_of_sqrt_le univ (fun w => mass (Ψ' w - shift l v ψ) / Fintype.card W)
      (fun w => mass (Ψ w - ψ) / Fintype.card W) (fun w => mass (shift l (v' w) ψ - shift l v ψ) / Fintype.card W)
      (fun _ _ => div_nonneg (mass_nonneg _) hN.le) (fun _ _ => div_nonneg (mass_nonneg _) hN.le) fun w _ => by
        rw [Real.sqrt_div' _ hN.le, Real.sqrt_div' _ hN.le, Real.sqrt_div' _ hN.le, ← add_div, split]
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        have := sqrt_mass_add_le (shift l (v' w) (Ψ w - ψ)) (shift l (v' w) ψ - shift l v ψ)
        rwa [mass_shift] at this
    simp only [← Finset.sum_div] at k
    refine k.trans (add_le_add le_rfl (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩))
    rw [mul_pow, a2, n2]; exact own
  have h2 : drift (shift l v ψ) Ψ' ≤ drift ψ Ψ + a ^ 2 / 2 * √(mass ψ) + a * spread ψ Ψ := by
    have e : (fun w => Ψ' w - shift l v ψ) = fun w => (shift l v (Ψ w - ψ) + (shift l (v' w) ψ - shift l v ψ)) +
        (shift l (v' w) (Ψ w - ψ) - shift l v (Ψ w - ψ)) := by
      funext w; rw [split]; abel
    have p1 : √(mass (bar fun w => shift l (v' w) ψ - shift l v ψ)) ≤ a ^ 2 / 2 * √(mass ψ) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      refine (mass_bar_le _ (fun w z => M w z.1) c (fun w z h => van w ψ z h) fun z => hM z.1).trans ?_
      refine (mul_le_mul_of_nonneg_left own c0).trans (le_of_eq ?_)
      rw [mul_pow, n2, a2]; ring
    have p2 : √(mass (bar fun w => shift l (v' w) (Ψ w - ψ) - shift l v (Ψ w - ψ))) ≤ a * spread ψ Ψ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      refine (mass_bar_le _ (fun w z => M w z.1) c (fun w z h => van w _ z h) fun z => hM z.1).trans ?_
      have k : ∑ w, mass (shift l (v' w) (Ψ w - ψ) - shift l v (Ψ w - ψ)) ≤ 4 * ∑ w, mass (Ψ w - ψ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun w _ => ?_
        have p := mass_parallelogram (shift l (v' w) (Ψ w - ψ)) (shift l v (Ψ w - ψ))
        have := mass_nonneg (shift l (v' w) (Ψ w - ψ) + shift l v (Ψ w - ψ))
        simp only [mass_shift] at p
        linarith
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right k hN.le) c0).trans (le_of_eq ?_)
      rw [mul_pow, a2, g2]; ring
    rw [drift_eq, drift_eq, e, bar_add, bar_add, bar_shift]
    refine (sqrt_mass_add_le _ _).trans (add_le_add ((sqrt_mass_add_le _ _).trans ?_) p2)
    rw [mass_shift]; exact add_le_add le_rfl p1
  refine ⟨h1, h2, fun u hu => ?_⟩
  unfold slack
  rw [mass_shift]
  have t1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hu n0)
  have t2 := mul_le_mul_of_nonneg_left h2 n0
  generalize √(mass ψ) = n at *
  rw [← n2]
  nlinarith
end Quantum.Telling

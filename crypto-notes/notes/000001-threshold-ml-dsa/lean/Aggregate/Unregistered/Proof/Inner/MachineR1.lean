import Aggregate.Inner.Proof.Machine.R1
import Aggregate.Unregistered.Proof.Inner.MachineBase

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open scoped Classical

namespace Aggregate.Iop.Inner.Any

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]

theorem factors_nil {k0 m : ℕ} (h : 52 ≤ m) : factors k0 m = [] := by
  unfold factors
  split_ifs <;> first | rfl | omega

theorem Rm.linkVec_zero (M : Rm K) (a b : Tab K) (π : Fin 2) (k0 : ℕ) {ρ : ℕ} (h : 64 * 52 ≤ ρ)
    (t : ℕ) : M.linkVec a b π k0 ρ t = 0 := by
  simp [Rm.linkVec, factors_nil (show 52 ≤ ρ / 64 by omega)]

variable [CharP E 2]

noncomputable def Rm.linkFull (M : Rm K) (T : Fin 2 → ℕ → E) (p : ℕ → E) : E :=
  (∏ i ∈ Ico 12 M.lr, (1 + p i)) * extHalves 12 p (p M.lr) T + 1 + ∏ i ∈ Ico 12 M.lr, (1 + p i)

omit [CharP E 2] in
theorem Rm.aff_linkFull (M : Rm K) (h : 12 ≤ M.lr) (T : Fin 2 → ℕ → E) :
    AffOn (Set.Iio (M.lr + 1)) (M.linkFull T) :=
  ((aff_mul (aff_prod_Ico 12 M.lr) (aff_halves h T)
    (fun k hk => by simp only [Set.mem_Ico, Set.mem_setOf_eq] at hk ⊢; omega)
    (fun k hk => by simp only [Set.mem_Ico, Set.mem_Iio] at hk ⊢; omega)
    (fun k hk => by simp only [Set.mem_setOf_eq, Set.mem_Iio] at hk ⊢; omega)).add
    (AffOn.const _ _)).add ((aff_prod_Ico 12 M.lr).mono fun k hk => by
      simp only [Set.mem_Ico, Set.mem_Iio] at hk ⊢; omega)

theorem Rm.linkFull_at (M : Rm K) (h : 12 ≤ M.lr) (η : ℕ → E) (a b : Tab K) (k0 : ℕ) {ρ : ℕ}
    (hρ : ρ < 2 ^ M.lr) {P : ℕ → E} (hP : ∀ k < M.lr, P k = bitsOf ρ k) :
    M.linkFull (M.LN η a b k0) P =
      (1 + P M.lr) * M.LN η a b k0 0 ρ + P M.lr * M.LN η a b k0 1 ρ := by
  unfold Rm.linkFull
  by_cases h12 : ρ < 2 ^ 12
  · rw [prod_eq_one fun i hi => by
      have hi := mem_Ico.1 hi
      rw [hP i hi.2, bitsOf, Nat.testBit_lt_two_pow (h12.trans_le (Nat.pow_le_pow_right
        (by norm_num) hi.1))]; simp,
      extHalves_at h12 fun k hk => hP k (by omega), one_mul, add_assoc, Front.one_add_one, add_zero]
  · obtain ⟨i, hi, hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (not_lt.1 h12)
    have hi2 : i < M.lr := by
      by_contra hc
      rw [Nat.testBit_lt_two_pow (hρ.trans_le (Nat.pow_le_pow_right (by norm_num)
        (not_lt.1 hc)))] at hb
      exact absurd hb (by simp)
    rw [prod_eq_zero (mem_Ico.2 ⟨hi, hi2⟩) (by rw [hP i hi2, bitsOf, hb]; simpa using Front.one_add_one)]
    have e : ∀ π, M.LN η a b k0 π ρ = 1 := fun π => by
      simp [Rm.LN, mono, M.linkVec_zero a b π k0 (show 64 * 52 ≤ ρ by omega)]
    rw [e, e]
    linear_combination (-P M.lr) * (CharTwo.two_eq_zero (R := E))

noncomputable def Rm.b2Poly (M : Rm K) (η : ℕ → E) (xi : ℕ → E) (a b : Tab K) (p : ℕ → E) : E :=
  eqPt (M.lr + 1) xi p * (extHalves M.lr p (p M.lr) (M.LT η b) + M.linkFull (M.LN η a b 0) p + 1 +
    eqv M.lr p M.one * (η 0 + 1) + extHalves M.lr p (p M.lr) (M.Rt η b) *
      extHalves M.lr p (p M.lr) (M.Rk η b) * M.linkFull (M.LN η a b 1) p)

theorem Rm.b2Poly_sum (M : Rm K) (hM : M.Ok) (η xi : ℕ → E) (a b : Tab K) (p : ℕ → E) :
    wSum wtOne (M.b2Poly η xi a b) (List.range (M.lr + 1)) p =
      extHalves M.lr xi (xi M.lr) (M.summand η a b) := by
  have h12 := hM.sizes.1
  have hone := hM.blocks.2.2.2.2.2.2
  rw [wSum_one (List.Perm.refl _) fun p p' h => by
    have h' : ∀ b ∈ Set.Iio (M.lr + 1), p b = p' b := h
    unfold Rm.b2Poly
    rw [(AffOn.eqPt_right _ xi).reads p p' h', (aff_extHalves _ _).reads p p' h',
      (aff_extHalves _ (M.Rt η b)).reads p p' h', (aff_extHalves _ (M.Rk η b)).reads p p' h',
      (M.aff_linkFull h12 _).reads p p' h', (M.aff_linkFull h12 (M.LN η a b 1)).reads p p' h',
      eqv_congr fun k hk => h k (by omega)], sum_pow_succ, extHalves]
  refine sum_congr rfl fun ρ hρ => ?_
  have hρ := mem_range.1 hρ
  have key : ∀ P : ℕ → E, (∀ k < M.lr, P k = bitsOf ρ k) → ∀ π : Fin 2,
      (∀ T : Fin 2 → E, (1 + P M.lr) * T 0 + P M.lr * T 1 = T π) →
      M.b2Poly η xi a b P = eqPt (M.lr + 1) xi P * M.summand η a b π ρ := by
    intro P hP π hπ
    unfold Rm.b2Poly Rm.summand
    rw [extHalves_at hρ hP, extHalves_at hρ hP, extHalves_at hρ hP, M.linkFull_at h12 η a b 0 hρ hP,
      M.linkFull_at h12 η a b 1 hρ hP, hπ fun π => M.LT η b π ρ, hπ fun π => M.Rt η b π ρ,
      hπ fun π => M.Rk η b π ρ, hπ fun π => M.LN η a b 0 π ρ, hπ fun π => M.LN η a b 1 π ρ,
      eqv_congr hP, eqv_bits hρ hone]
    split_ifs <;> simp
  rw [key (bitsOf ρ) (fun _ _ => rfl) 0 fun T => by simp [bitsOf, testBit_low hρ],
    key (bitsOf (2 ^ M.lr + ρ)) (fun k hk => by simp only [bitsOf, testBit_add_lt ρ hk]) 1
      fun T => by simp [bitsOf, testBit_high hρ, Front.one_add_one],
    eqPt_bits, eqPt_bits, eqv_low hρ, eqv_high hρ]
  ring

omit [CharP E 2] in
theorem Rm.b2Poly_deg (M : Rm K) (hM : M.Ok) (η xi : ℕ → E) (a b : Tab K) :
    MDeg 4 (M.b2Poly η xi a b) := by
  have h12 := hM.sizes.1
  have up : ∀ {Q : (ℕ → E) → E}, MDeg 1 Q → MDeg 3 Q := fun h p k => (h p k).mono (by norm_num)
  exact (mdeg_of_aff (AffOn.eqPt_right _ xi)).mul
    (((((up (mdeg_of_aff (aff_extHalves _ _))).add (up (mdeg_of_aff (M.aff_linkFull h12 _)))).add
      (MDeg.const 3 1)).add (up (mdeg_of_aff ((AffOn.eqv _ _).mul_const _)))).add
      (((mdeg_of_aff (aff_extHalves _ _)).mul (mdeg_of_aff (aff_extHalves _ _))).mul
        (mdeg_of_aff (M.aff_linkFull h12 _))))

theorem r1_owes [Algebra K E] [Fintype E] : R1Owes K E := by
  intro M η u₁ a b hM
  have hs := M.b2Poly_sum hM η (fun k => u₁ ^ 2 ^ k) a b fun _ => 0
  have hd := M.b2Poly_deg hM η (fun k => u₁ ^ 2 ^ k) a b
  refine ⟨fun κ hκ hin => ?_, fun δ h0 hδ hin => ?_⟩
  · refine Doomed.bind (fun o ho => ?_) (over_sound (poly_sound (d := 4) (by norm_num)) hd
      (small_le (d := 4) (by norm_num) hκ) List.nodup_range _ (by rw [hs]; exact fun e => hin e.symm))
    intro v
    refine doomed_check.2 fun hc => doomed_ret.2 fun ⟨h0, h1, h2, h3, h4⟩ => ho ?_
    simp only at h0 h1 h2 h3 h4
    rw [h0, h1, h2, h3, h4] at hc
    exact hc
  · refine nd_bind (fun o ho => ?_) (over_live' (poly_live (d := 4) (by norm_num)) hd h0
      (lt_one_of hδ) List.nodup_range _ (by rw [hs]; exact hin.symm))
    refine nd_send ![extHalves M.lr o.2 (o.2 M.lr) (M.LT η b),
      extHalves 12 o.2 (o.2 M.lr) (M.LN η a b 0), extHalves 12 o.2 (o.2 M.lr) (M.LN η a b 1),
      extHalves M.lr o.2 (o.2 M.lr) (M.Rt η b), extHalves M.lr o.2 (o.2 M.lr) (M.Rk η b)] ?_
    exact nd_check (ho.trans (by simp [Rm.b2Poly, Rm.linkFull])) fun h => doomed_ret.1 h (by simp [Rm.B2True])

end Aggregate.Iop.Inner.Any

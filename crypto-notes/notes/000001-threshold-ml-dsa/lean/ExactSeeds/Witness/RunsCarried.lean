import ExactSeeds.Proof.RunsClaims
/-! # Witnesses for the claims on honest runs

The premises of the claims can be met, and the second attempt on a carried part can sign. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common Completes ExactSeeds.Proof ExactSeeds.Proof.Loop
open LowerBounds.Exact (fixedHash)

/-- For each valid profile, rule, corrupt set of at most `f` parties, short key and message, there are preparers, online parties,
approvers and named values that fit. -/
theorem fits_met {Γ : Profile} {ρ : Rule} (hΓ : Γ.Valid) (z : ρ.Z) {C : Finset (Fin Γ.N)} (hC : #C ≤ Γ.f) {s : Pair}
    (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (msg : Bytes) : ∃ x : Session Γ ρ, x.msg = msg ∧ Fits C s x := by
  obtain ⟨prep, -, hp⟩ := exists_subset_card_eq (s := (univ : Finset (Fin Γ.N))) (n := Γ.M) (by simpa using hΓ.online.2.2)
  obtain ⟨O, hO, hT⟩ := exists_subset_card_eq (s := prep) (n := Γ.T) (hp ▸ hΓ.online.2.1)
  obtain ⟨S, hS, hA⟩ := exists_subset_card_eq (s := O) (n := Γ.approvers) (hT ▸ hΓ.approvers.2)
  exact ⟨⟨prep, O, S, msg, z, 0⟩, rfl, hΓ, hC, ⟨hp, hO, hT, hS, hA⟩, fun _ _ => ⟨le_rfl, by simp⟩, h1, h2⟩

/-- The draws of `Completes.carried`: a kept part, a fresh part, the hidden summand of a gate, and a second fresh part. -/
def carriedDraws : PMF (Vec 3 ℤ × Vec 2 ℤ × Gate × Vec 2 ℤ) := do
  pure (← nonce 3, ← nonce 2, ← unif Gate, ← nonce 2)
/-- `Completes.carried` makes these draws, and runs the steps on true values on the second fresh part if the first attempt has a mark
on its low part. -/
theorem carried_draws (H : Bytes → Out) (σ : Slots) (B : ℤ) (A : Mat) (s : Pair) (mu : Bytes) (named : Vec 6 ℤ) :
    LowerBounds.Exact.law (carried (fixedHash H) σ B A s mu named) = carriedDraws.bind fun x =>
      LowerBounds.Exact.law (honest (fixedHash H) σ B A s mu
        (join x.1 (if LowClear H σ A s mu (join x.1 x.2.1) then x.2.1 else x.2.2.2)) fun p => (x.2.2.1 p).val + named p) := by
  refine ext_mean fun g => ?_
  simp only [carried_eq, carriedDraws, mean_bind, mean_bind', mean_pure']
/-- A fresh part with one coefficient 1. -/
def freshOne : Vec 2 ℤ := Pi.single 0 1
/-- Under the matrix with all coefficients at the lone point, this fresh part puts the first coefficient of `A y` at the lone
point. -/
theorem app_freshOne : Mat.app (fun _ _ _ => point 15 (-1)) (modq (join 0 freshOne)) 0 = point 15 (-1) := by
  have v (i : Fin (5 * 256)) : modq (join 0 freshOne) i = if i = finProdFinEquiv ((3 : Fin 5), (0 : Fin 256)) then 1 else 0 := by
    have e : (finProdFinEquiv ((3 : Fin 5), (0 : Fin 256))).val = 768 := rfl
    simp only [modq, join, freshOne, Fin.ext_iff, e, Pi.single_apply, Pi.zero_apply, Fin.val_zero]
    split_ifs <;> first | rfl | (exfalso; omega)
  simp only [Mat.app, ringMul, v, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single 3 (fun j _ hj => by simp [hj]) (by simp), sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
  simp
/-- For some matrix, and for every hash, short key, message digest and named summand, at the design's slots: with positive
chance the first attempt has a mark on its low part, and the second attempt signs on the same kept part and gate. -/
theorem second_signs : ∃ A : Mat, ∀ (H : Bytes → Out) (Γ : Profile) (s : Pair) (mu : Bytes) (named : Vec 6 ℤ),
    size s.1 ≤ 4 → size s.2 ≤ 4 → (∀ p, 0 ≤ named p ∧ named p ≤ Γ.f * 1023) →
    0 < carriedDraws.toOuterMeasure {x | ¬ LowClear H design A s mu (join x.1 x.2.1) ∧ ∃ σ,
      honest (fixedHash H) design Γ.setting.B A s mu (join x.1 x.2.2.2) (fun p => (x.2.2.1 p).val + named p) =
        pure (some σ)} := by
  refine ⟨fun _ _ _ => point 15 (-1), fun H Γ s mu named h1 h2 hn => ?_⟩
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
  refine ⟨(0, freshOne, 0, 0), ?_, fun c => c.2 0 ?_, ?_⟩
  · have f : freshOne ∈ (nonce 2).support := by
      rw [PMF.mem_support_iff, nonce_apply, if_pos fun i => by simp only [freshOne, Pi.single_apply]; split_ifs <;> omega]
      simp
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨0, zero_mem_nonce 3, (PMF.mem_support_bind_iff _ _ _).2 ⟨_, f, ?_⟩⟩
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, zero_mem_nonce 2, (PMF.mem_support_pure_iff _ _).2 rfl⟩
  · rw [leakW, app_freshOne]
    exact (refused_leakAt ..).2 (.inl (kindW_lone.2 (kappa_point (.inr ⟨rfl, rfl⟩))))
  · rw [join_zero]
    exact zero_signs_honest H _ h1 h2 mu (gate_range hn 0)
end ExactSeeds.Witness

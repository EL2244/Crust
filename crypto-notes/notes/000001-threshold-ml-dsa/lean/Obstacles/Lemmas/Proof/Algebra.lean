import Obstacles.Lemmas.Statement
/-! The valve, the product form, the secret choice and the omitted signer. -/
noncomputable section
namespace Obstacles.Lemmas
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem map_uniform_of_surjective {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    (f : G →+ H) (hf : Function.Surjective f) (z : H) :
    (PMF.uniformOfFintype G).map (fun g => z + f g) = PMF.uniformOfFintype H := by
  classical
  have hfib : ∀ y : H, (univ.filter fun g => f g = y).card = (univ.filter fun g => f g = 0).card := fun y =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf 0)
  have hsum : Fintype.card G = Fintype.card H * (univ.filter fun g => f g = 0).card := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
    simp [hfib]
  ext y
  rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  simp only [PMF.uniformOfFintype_apply]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h1 : (univ.filter fun g => y = z + f g) = univ.filter fun g => f g = y - z := by
    ext g; simp only [mem_filter, mem_univ, true_and]; constructor
    · intro h; rw [h]; abel
    · intro h; rw [h]; abel
  have hk : (univ.filter fun g => f g = 0).card ≠ 0 := card_ne_zero.2 ⟨0, by simp⟩
  have hk' : (((univ.filter fun g => f g = 0).card : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
  have h2 : (univ.filter fun g => y = z + f g).card = (univ.filter fun g => f g = 0).card := by rw [h1, hfib]
  have h3 : ∀ inst : DecidablePred fun g => y = z + f g,
      (@filter _ (fun g => y = z + f g) inst univ).card = (univ.filter fun g => f g = 0).card := by
    intro inst; rw [← h2]; congr
  rw [h3, hsum, Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr hk'), mul_comm, mul_assoc,
    ENNReal.inv_mul_cancel hk' (ENNReal.natCast_ne_top _), mul_one]

theorem valve_holds : Valve := by
  intro F ι κ _ _ _ _ _ _ z δ
  refine ⟨fun h r => by funext i; simp [valve, h], fun h => ?_⟩
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 h
  let f : (ι → κ → F) →+ (ι → F) :=
    { toFun := fun r i => ∑ k, r i k * δ k
      map_zero' := by funext i; simp
      map_add' := fun r s => by funext i; simp [add_mul, sum_add_distrib] }
  have hf : Function.Surjective f := fun u =>
    ⟨fun i k => if k = k₀ then u i / δ k₀ else 0, by
      funext i
      have : δ k₀ ≠ 0 := hk₀
      simp [f, ite_mul, this]⟩
  exact map_uniform_of_surjective f hf z

theorem selected_zero {I : Type} [Fintype I] (r : I → ℝ) (hr : ∀ k, 0 ≤ r k) (S : I → Bool) :
    Measure.pi (fun k => poissonMeasure (r k).toNNReal) {n | (∑ k, if S k then n k else 0) = 0} =
      ENNReal.ofReal (Real.exp (-∑ k, if S k then r k else 0)) := by
  have hs : {n : I → ℕ | (∑ k, if S k then n k else 0) = 0} =
      Set.pi Set.univ fun k => if S k then ({0} : Set ℕ) else Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, sum_eq_zero_iff, mem_univ, true_imp_iff, Set.mem_pi, Set.mem_univ]
    refine forall_congr' fun k => ?_
    cases S k <;> simp
  have h1 : ∀ k, poissonMeasure (r k).toNNReal (if S k then ({0} : Set ℕ) else Set.univ) =
      ENNReal.ofReal (Real.exp (-(if S k then r k else 0))) := fun k => by
    cases S k
    · simp
    · simp only [if_true]; rw [poissonMeasure_singleton]; simp [Real.coe_toNNReal _ (hr k)]
  rw [hs, Measure.pi_pi]
  simp only [h1]
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le, ← Real.exp_sum, sum_neg_distrib]

theorem four_bits : ∀ n < 16, (∑ i : Fin 4, if n.testBit i then 2 ^ (i : ℕ) else 0) = n := by decide

theorem lag_rate (cap Γ : ℝ) (a : ℤ) (ha : |a| ≤ 15) :
    (∑ up : Bool, ∑ i : Fin 4, if decide (up = decide (0 < a) ∧ a.natAbs.testBit i) then
      2 ^ (i : ℕ) * (cap + if up then Γ else -Γ) else 0) = cap * |(a : ℝ)| + a * Γ := by
  have hn : a.natAbs < 16 := by have := abs_le.1 ha; omega
  have hb : ∀ x : ℝ, (∑ i : Fin 4, if a.natAbs.testBit i then 2 ^ (i : ℕ) * x else 0) = |(a : ℝ)| * x := fun x => by
    have h : ((∑ i : Fin 4, if a.natAbs.testBit i then 2 ^ (i : ℕ) else 0 : ℕ) : ℝ) = |(a : ℝ)| := by
      rw [four_bits _ hn, Nat.cast_natAbs, Int.cast_abs]
    rw [← h, Nat.cast_sum, sum_mul]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [Fintype.sum_bool]
  by_cases h : 0 < a
  · have h' : (0 : ℝ) < a := by exact_mod_cast h
    simp only [h, decide_true, true_and, Bool.false_eq_true, false_and, decide_false, if_false, if_true, sum_const_zero,
      add_zero, decide_eq_true_eq, hb, abs_of_pos h']
    ring
  · have h' : (a : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 h
    simp only [h, decide_true, true_and, Bool.false_eq_true, Bool.true_eq_false, false_and, decide_false, if_false,
      if_true, sum_const_zero, zero_add, decide_eq_true_eq, hb, abs_of_nonpos h']
    ring

theorem place_rate {J D : Type} [Fintype J] (t : Table J D) (c : J → SignType) (hc : #{j | c j ≠ 0} = t.τ) :
    (∑ j, if c j = 0 then t.α j - t.α₀ else t.α j + c j * t.φ j) = t.offsets + ∑ j, c j * t.φ j := by
  have h0 : (#{j | c j = 0} : ℝ) = Fintype.card J - t.τ := by
    have := card_filter_add_card_filter_not (s := (univ : Finset J)) fun j => c j = 0
    rw [← hc, ← card_univ, ← this]; push_cast; ring
  have h1 : ∀ j, (if c j = 0 then t.α j - t.α₀ else t.α j + c j * t.φ j) =
      t.α j + c j * t.φ j - if c j = 0 then t.α₀ else 0 := fun j => by
    split_ifs with h
    · simp [h]
    · simp
  simp only [h1, sum_sub_distrib, sum_add_distrib]
  rw [← sum_filter, sum_const, nsmul_eq_mul, h0, Table.offsets]
  ring

theorem productForm_holds : ProductForm := by
  intro J D _ _ t c a hα hΓ hc ha
  have hr : ∀ k, 0 ≤ t.rate k := by
    rintro (⟨j, v⟩ | _ | ⟨d, up, i⟩)
    · have h₀ := (max_le_iff.1 (hα j)).1
      have h₁ := abs_le.1 (max_le_iff.1 (hα j)).2
      cases v <;> simp [Table.rate] <;> linarith [h₁.1, h₁.2]
    · exact le_max_left _ _
    · have h := abs_le.1 (hΓ d)
      refine mul_nonneg (by positivity) ?_
      split_ifs <;> linarith [h.1, h.2]
  have hsum : (∑ k, if selected c a k then t.rate k else 0) =
      t.offsets + ∑ j, c j * t.φ j + (max 0 (t.Φ - t.offsets + t.τ * t.Γ₀ / 2) +
        (t.cap * ∑ d, |(a d : ℝ)| + ∑ d, a d * t.Γ d)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← place_rate t c hc, mul_sum, ← sum_add_distrib,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    · exact sum_congr rfl fun j _ => by simp [selected, Table.rate]
    · congr 1
      · simp [selected, Table.rate]
      · refine sum_congr rfl fun d _ => ?_
        rw [Fintype.sum_prod_type, ← lag_rate _ _ _ (ha d)]
        rfl
  rw [Table.pass, selected_zero _ hr, hsum, publicRate, ← Real.exp_add, Table.θ]
  refine ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_), fun h => ?_⟩
  · linarith [le_max_right 0 (t.Φ - t.offsets + t.τ * t.Γ₀ / 2)]
  · rw [max_eq_right (by linarith)]; congr 2; ring

theorem secretChoice_holds : SecretChoice := by
  intro G J _ _ D v M hM0 hM
  refine ⟨fun y hy hle => ?_, fun k z hz => ?_⟩
  · simp only [pick, div_eq_mul_inv]
    rw [← sum_mul, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by simpa using hle)
  · have ht := PMF.apply_ne_top D (z - v k)
    simp only [pick, sub_add_cancel, div_eq_mul_inv]
    rw [ENNReal.mul_inv (Or.inl hM0) (Or.inl hM)]
    calc D (z - v k) * (D z * (M⁻¹ * (D (z - v k))⁻¹)) = D (z - v k) * (D (z - v k))⁻¹ * (D z * M⁻¹) := by ring
      _ = D z * M⁻¹ := by rw [ENNReal.mul_inv_cancel hz ht, one_mul]

theorem dropSilent_holds : DropSilent := by
  intro R N G ι _ _ _ _ _ A F c y s₁ y' s₂ wj
  simp only [map_sum, map_add, map_smul, smul_sub, smul_smul, Units.mul_inv, one_smul, sum_add_distrib, smul_add,
    smul_sum]
  abel

theorem strongNeedsUnique_holds : StrongNeedsUnique := by
  intro Msg Sig honest verify strong hex hh hu m σ hσ
  obtain ⟨τ, hτ⟩ := hex m
  have : σ = τ := hu m σ τ hσ (hh m τ hτ).2
  subst this
  exact ⟨hτ, (hh m σ hτ).1, fun σ' h' => hu m σ' σ (hh m σ' h').2 hσ⟩

end Obstacles.Lemmas

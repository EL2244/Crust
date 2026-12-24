import LowerBounds.Reductions.Proof.Stock
/-! # Sessions with few possible outputs -/
set_option maxRecDepth 100000
noncomputable section
namespace LowerBounds.Reductions
open Common Classical Finset Function
open scoped ENNReal

theorem one_nonce (w : Vec 5 Fq) : chance (boxInt 5 (-524287) 1048575) (fun y => modq y = w) ≤ (2 ^ 25600)⁻¹ := by
  have := mean_unif_set {v : Fin (5 * 256) → Fin (1048575 + 1) | (modq fun i => -524287 + ((v i).val : ℤ)) = w} 1
    (Set.encard_le_one_iff.2 fun a b ha hb => funext fun i => Fin.ext (by
      have e : ((-524287 + ((a i).val : ℤ) : ℤ) : Fq) = ((-524287 + ((b i).val : ℤ) : ℤ) : Fq) :=
        congrFun (ha.trans hb.symm) i
      have := (ZMod.intCast_eq_intCast_iff' _ _ q).1 e
      have := (a i).2; have := (b i).2
      simp only [q] at *; omega))
  rw [chance_eq, boxInt, mean_map']
  refine this.trans ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  refine frac (pow_pos (by norm_num) _) (le_of_eq ?_)
  rw [one_mul, show 1048575 + 1 = 2 ^ 20 from rfl, ← pow_mul]

theorem freshSignature : FreshSignature := fun H expandA L sk m σ₀ => by
  refine (sign_le sk m (fun σ => σ = σ₀) (fun y => modq y = σ₀.z - scale (sampleInBall (H σ₀.ct)) (modq sk.2.1))
    fun y _ ct _ _ _ e => ?_).trans ?_
  · subst e; exact (add_sub_cancel_right _ _).symm
  · rw [div_eq_mul_inv]; exact mul_le_mul_right (one_nonce _) _

theorem fewOutputs : FewOutputs := fun H expandA L _ _ _ P ν n φ δ R C forge outs Q N b K κ h hR hb hK hC hκ => by
  refine (shownSignatures _ _ _ _ _ _ P _ _ ν n φ δ R _ forge h.proves h.forges h.test h.follow
    (fun _ _ _ => id) fun pk v g f e => ?_).trans ?_
  · split_ifs at e with he
    cases e; exact (C.sound pk v g he).1
  · refine add_le_add_left (φ.mono (add_le_add_right ?_ _)) _
    refine (chosenKind _ _ _ _ _ _ _ ν R C (fun _ => True) Q N b κ (K * (L / 2 ^ 25600)) hR hb hκ fun k hk _ v => ?_).trans_eq ?_
    · rw [chance_eq, mean_bind]
      refine mean_le _ fun g _ => ?_
      rw [mean_map]
      refine (mean_ind_mono _ (E' := fun o => ∃ u ∈ outs k.1 v g, ∃ σ, o = some σ ∧ σ = u)
        fun o _ ⟨σ, e, hσ⟩ => ⟨_, hC _ _ _ _ hσ, σ, e, rfl⟩).trans ((mean_ind_exists_le _ _ _).trans ?_)
      refine (sum_le_card_nsmul _ _ _ fun u _ => (chance_eq _ _).ge.trans (freshSignature H expandA L k.2 _ u)).trans ?_
      rw [nsmul_eq_mul]; gcongr; exact hK _ _ _
    · rw [chance_eq, ind_neg (not_not_intro trivial), mean_const, zero_add]

/-- The strings of at most `ℓ` bits. -/
def strings (ℓ : ℕ) : Finset (List Bool) := (range (ℓ + 1)).biUnion fun n => univ.image (List.ofFn (n := n))
theorem mem_strings {ℓ : ℕ} {x : List Bool} (h : x.length ≤ ℓ) : x ∈ strings ℓ :=
  mem_biUnion.2 ⟨x.length, mem_range.2 (by omega), mem_image.2 ⟨x.get, mem_univ _, List.ofFn_get x⟩⟩
theorem card_strings (ℓ : ℕ) : #(strings ℓ) ≤ 2 ^ (ℓ + 1) :=
  card_biUnion_le.trans ((sum_le_sum fun n _ => card_image_le.trans (by simp)).trans
    (Nat.geomSum_lt le_rfl fun _ => mem_range.1).le)

theorem small_term {a K L i j : ℕ} (ha : a ≤ 2 ^ 128) (hK : K ≤ 2 ^ i) (hL : L ≤ 2 ^ 64) (h : i + 320 ≤ j) :
    (a : ℝ≥0∞) * (1 / 2 ^ 256 + K * (L / 2 ^ j)) ≤ 1 / 2 ^ 127 := by
  have e : (K : ℝ≥0∞) * (L / 2 ^ j) ≤ 1 / 2 ^ 256 := by
    rw [← mul_div_assoc, ← Nat.cast_mul, one_div, show (2 : ℝ≥0∞) ^ j = (2 ^ j : ℕ) by simp]
    refine frac (by positivity) ((Nat.mul_le_mul_right _ (Nat.mul_le_mul hK hL)).trans ?_)
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  refine (mul_le_mul' (Nat.cast_le.2 ha) (add_le_add_right e _)).trans ?_
  rw [← two_mul, ← mul_assoc, mul_one_div, show ((2 ^ 128 : ℕ) : ℝ≥0∞) * 2 = (2 ^ 129 : ℕ) by norm_num,
    show (2 : ℝ≥0∞) ^ 256 = (2 ^ 256 : ℕ) by rw [Nat.cast_pow]; rfl, one_div]
  exact frac (by positivity) (by norm_num)

theorem shortMessages : ShortMessages := fun H expandA L _ _ _ P ν n φ δ R C forge out Q N b h hR hb hL hQ hC hκ => by
  have hℓ : 8 * 3159 + 1 + 320 ≤ 25600 := by norm_num
  generalize 8 * 3159 = ℓ at hC hℓ
  refine (fewOutputs H expandA L _ _ _ P ν n φ δ R C forge (fun k v g => (strings ℓ).image (out k v g)) Q N b
    (2 ^ (ℓ + 1)) _ h hR hb (fun _ _ _ => card_image_le.trans (card_strings _))
    (fun k v g σ hσ => by obtain ⟨x, hx, rfl⟩ := hC k v g σ hσ; exact mem_image_of_mem _ (mem_strings hx)) hκ).trans
    (add_le_add_left (φ.mono (add_le_add_right ?_ _)) _)
  have := small_term hQ (le_refl (2 ^ (ℓ + 1))) hL hℓ
  rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_succ] at this

end LowerBounds.Reductions

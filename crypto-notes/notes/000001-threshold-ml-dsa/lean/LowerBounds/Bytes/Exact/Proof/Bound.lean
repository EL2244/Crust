import Common.Tools.Mean
import Common.Tools.Ring
import Common.LowBits.Proof.Divisor
import LowerBounds.Bytes.Exact.Proof.Grid
/-! # From the grid to the chance of a pass -/
set_option exponentiation.threshold 20000
noncomputable section
namespace LowerBounds.Bytes.Exact
open Common Finset Classical Function
open scoped ENNReal Pointwise
variable {n D : ℕ}

/-- The bound holds for the image of a box under a one-to-one additive map, coset by coset. -/
theorem image_sum (f : (Fin n → ℤ) →+ (Fin n → ℤ)) (hf : Injective f) (X : Finset (Fin n → ℤ)) {ρ : ℝ} (ρ0 : 0 < ρ)
    (hX : (#X : ℝ) ≤ ρ ^ n) : #X * (1 + D / ρ) ^ n ≤ #(X + (box n D).image f) := by
  let π : (Fin n → ℤ) → (Fin n → ℤ) ⧸ f.range := QuotientAddGroup.mk
  have same : ∀ x y, π (x + f y) = π x := fun x y => Eq.symm (QuotientAddGroup.eq.2 ⟨y, by simp⟩)
  have maps : ((X + (box n D).image f : Finset _) : Set _).MapsTo π (X.image π) := fun z hz => by
    obtain ⟨x, hx, _, hw, rfl⟩ := mem_add.1 hz
    obtain ⟨w, -, rfl⟩ := mem_image.1 hw
    exact mem_image.2 ⟨x, hx, (same x w).symm⟩
  rw [card_eq_sum_card_fiberwise maps, card_eq_sum_card_image π X, Nat.cast_sum, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨x₀, -, rfl⟩ := mem_image.1 hq
  have inj : Injective fun y => x₀ + f y := fun _ _ e => hf (add_left_cancel e)
  let Y := X.preimage (fun y => x₀ + f y) inj.injOn
  have e : {x ∈ X | π x = π x₀} = Y.image fun y => x₀ + f y := by
    ext x
    simp only [mem_filter, mem_image, Y, mem_preimage]
    refine ⟨fun ⟨hx, e⟩ => ?_, ?_⟩
    · obtain ⟨y, hy⟩ := QuotientAddGroup.eq.1 e.symm
      have : x₀ + f y = x := by rw [hy]; abel
      exact ⟨y, this ▸ hx, this⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, same _ _⟩
  have c : #{x ∈ X | π x = π x₀} = #Y := by rw [e, card_image_of_injective _ inj]
  rw [c]
  refine (gridSum n D Y ρ ρ0 (le_trans (by rw [← c]; exact_mod_cast card_filter_le _ _) hX)).trans (Nat.cast_le.2 ?_)
  refine card_le_card_of_injOn (fun y => x₀ + f y) (fun z hz => ?_) inj.injOn
  obtain ⟨y, hy, w, hw, rfl⟩ := mem_add.1 hz
  refine mem_filter.2 ⟨mem_add.2 ⟨_, mem_preimage.1 hy, _, mem_image_of_mem f hw, by simp [add_assoc]⟩, ?_⟩
  exact same _ _

/-- A measure on at most `ρ^n` points whose shifts all lie under one distribution has small mass. -/
theorem mass_le (f : (Fin n → ℤ) →+ (Fin n → ℤ)) (hf : Injective f) (O : Finset (Fin n → ℤ)) {ρ : ℝ} (ρ0 : 0 < ρ)
    (hO : (#O : ℝ) ≤ ρ ^ n) (μ : PMF (Fin n → ℤ)) (G : (Fin n → ℤ) → ℝ≥0∞) (b : Fin n → ℤ)
    (h : ∀ z, ∀ w ∈ box n D, G z ≤ μ (z - f (b + w))) : (∑ z ∈ O, G z).toReal * (1 + D / ρ) ^ n ≤ 1 := by
  let e : Fin n → ℤ := f (b + fun _ : Fin n => (D : ℤ))
  let T := (O + (box n D).image f).image (· - e)
  have fin : ∀ z, G z ≠ ⊤ := fun z => ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (h z 0 (zero_mem_box n D))
  have key := layers T (fun z y => ∃ w ∈ box n D, y = z + f w - e) (κ := (1 + D / ρ) ^ n) (δ := 0) le_rfl O
    (fun X hX _ => by
      refine ⟨(X + (box n D).image f).image (· - e), fun y hy => ?_, ?_⟩
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
        obtain ⟨x, hx, _, hw, rfl⟩ := mem_add.1 hz
        obtain ⟨w, hw', rfl⟩ := mem_image.1 hw
        exact ⟨mem_image_of_mem _ (add_mem_add (hX hx) hw), x, hx, w, hw', rfl⟩
      · rw [add_zero, mul_comm, card_image_of_injective _ sub_left_injective]
        exact image_sum f hf X ρ0 (le_trans (by exact_mod_cast card_le_card hX) hO))
    (fun z => (G z).toReal) (fun y => (μ y).toReal) (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => ENNReal.toReal_nonneg)
    (fun z _ y _ ⟨w, hw, hy⟩ => by
      have := h z ((fun _ : Fin n => (D : ℤ)) - w) (Fintype.mem_piFinset.2 fun i => by
        have := mem_Icc.1 (Fintype.mem_piFinset.1 hw i)
        exact mem_Icc.2 ⟨by simp only [Pi.sub_apply]; omega, by simp only [Pi.sub_apply]; omega⟩)
      rw [← add_sub_assoc, f.map_sub, ← sub_add, sub_add_eq_add_sub, ← hy] at this
      exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) this) 0 (.inl le_rfl)
  rw [ENNReal.toReal_sum fun z _ => fin z, mul_comm]
  refine le_trans (by simpa using key) ?_
  rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (ENNReal.sum_le_tsum T).trans_eq μ.tsum_coe)

theorem exactBound : ExactBound := fun View n A Ω D ρ hadd hinj hS ⟨G, hG⟩ ⟨corner, hB⟩ ρ0 hΩ => by
  have κ0 : 0 < (1 + D / ρ) ^ n := by positivity
  rw [← le_div_iff₀ κ0]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun v hv => mean_le _ fun u hu => ?_)
  have m := mass_le (D := D) (AddMonoidHom.mk' _ (hadd v)) (hinj v) (A.outs v) ρ0
    (le_trans (by exact_mod_cast hS.few v) hΩ) (A.nonce v) (G v) (A.known v + corner) fun z w hw => by
      rw [← hG v hv _ (hB w hw), add_assoc]
      exact mul_le_of_le_one_right' (hS.inside _ _ _).2
  have fin : ∑ z ∈ A.outs v, G v z ≠ ⊤ := ENNReal.sum_ne_top.2 fun z _ => by
    rw [← hG v hv u hu]
    exact ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (mul_le_of_le_one_right' (hS.inside _ _ _).2)
  refine le_trans ?_ ((ENNReal.le_ofReal_iff_toReal_le fin (by positivity)).2 ((le_div_iff₀ κ0).2 m))
  rw [mean, ← (Equiv.subRight (A.shift v u)).tsum_eq, ← hG v hv u hu,
    tsum_eq_sum (s := A.outs v) fun z hz => ?_]
  · exact sum_le_sum fun z _ => mul_le_mul_right (hS.inside _ _ _).1 _
  · refine mul_eq_zero_of_right _ (by_contra fun ne => hz ?_)
    simpa using hS.lands v u _ ne

theorem scale_injective {c : Fin 256 → ℤ} (hc : c ≠ 0) : Injective (scale (S := ℤ) (n := n) c) := fun x y e => by
  rw [← sub_eq_zero, ← scale_sub] at e
  rw [← sub_eq_zero]
  generalize x - y = v at e
  funext i
  by_contra ne
  obtain ⟨k, hk⟩ := LowBits.exists_ne_zero (LowBits.irreducible_modulus (n := 256) (k := 8) (by norm_num)) hc
    (δ := fun e => (v (finProdFinEquiv (i.divNat, e)) : ℝ)) fun h => ne (by
      have := congrFun h i.modNat
      rw [Negacyclic.pair_div_mod, Pi.zero_apply] at this
      exact Int.cast_eq_zero.1 this)
  have := congrFun e (finProdFinEquiv (i.divNat, k))
  simp only [scale, Negacyclic.divNat_pair, Negacyclic.modNat_pair, ringMul, Int.cast_id, Pi.zero_apply] at this
  exact hk (by exact_mod_cast this)

theorem row {View : Type} (A : Attempt View (5 * 256)) (c : View → Fin 256 → ℤ)
    (hc : ∀ v, c v ≠ 0 ∧ A.times v = scale (n := 5) (c v)) (hK : A.KeyFree) (D B k r s : ℕ) (hB : A.HoldsBox D)
    (hS : A.Sound (2 ^ B)) (r0 : 0 < r) (s0 : 0 < s) (k0 : 0 < k) (h1 : 2 ^ B * s ^ 1280 ≤ r ^ 1280)
    (h2 : k * r ^ 1280 < (r + D * s) ^ 1280) : A.rate.toReal < 1 / (k : ℕ) := by
  have r' : (0 : ℝ) < r := by exact_mod_cast r0
  have s' : (0 : ℝ) < s := by exact_mod_cast s0
  have := exactBound View _ A _ D (r / s) (fun v x y => by rw [(hc v).2]; exact scale_add _ _ _)
    (fun v => by rw [(hc v).2]; exact scale_injective (hc v).1) hS hK hB (by positivity) (by
      rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast h1)
  have e : (k : ℝ) < (1 + D / (r / s)) ^ (5 * 256) := by
    rw [show (1 : ℝ) + D / (r / s) = (r + D * s) / r by field_simp, div_pow, lt_div_iff₀ (by positivity)]
    exact_mod_cast h2
  have k' : (0 : ℝ) < k := by exact_mod_cast k0
  generalize (1 + D / (r / s) : ℝ) ^ (5 * 256) = P at this e
  rw [lt_div_iff₀ k']
  rcases (ENNReal.toReal_nonneg (a := A.rate)).eq_or_lt with z | z
  · rw [← z]; simp
  · nlinarith

theorem mldsa65 : Mldsa65 := fun View A c hc hK r hr hB hS => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row A c hc hK _ _ _ 14769 1 hB hS (by norm_num) one_pos (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact row A c hc hK _ _ _ 6358 1 hB hS (by norm_num) one_pos (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact row A c hc hK _ _ _ 5700 1 hB hS (by norm_num) one_pos (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact row A c hc hK _ _ _ 1473 1 hB hS (by norm_num) one_pos (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact row A c hc hK _ _ _ 734 1 hB hS (by norm_num) one_pos (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact row A c hc hK _ _ _ 14769 4 hB hS (by norm_num) four_pos (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact row A c hc hK _ _ _ 6358 4 hB hS (by norm_num) four_pos (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact row A c hc hK _ _ _ 1473 4 hB hS (by norm_num) four_pos (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact row A c hc hK _ _ _ 734 4 hB hS (by norm_num) four_pos (by norm_num) (by decide +kernel) (by decide +kernel)

theorem fewStrings : FewStrings := fun α ℓ out => by
  classical
  refine ⟨((range (ℓ + 1)).biUnion fun n => univ.image (List.ofFn (n := n))).image out, card_image_le.trans
    (card_biUnion_le.trans ((sum_le_sum fun n _ => card_image_le.trans (by simp)).trans
      (Nat.geomSum_lt le_rfl fun _ => mem_range.1).le)), fun x h => mem_image_of_mem _ ?_⟩
  exact mem_biUnion.2 ⟨x.length, mem_range.2 (by omega), mem_image.2 ⟨x.get, mem_univ _, List.ofFn_get x⟩⟩

end LowerBounds.Bytes.Exact

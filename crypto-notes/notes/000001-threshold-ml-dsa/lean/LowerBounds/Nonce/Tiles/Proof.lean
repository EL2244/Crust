import LowerBounds.Bytes.Exact.Proof.Bound
import Common.Tools.Norm
import LowerBounds.Nonce.Tiles.Statement
/-! # Proofs on tiles -/
set_option exponentiation.threshold 2000
set_option maxRecDepth 100000
noncomputable section
namespace LowerBounds.Nonce.Tiles
open Common Classical Finset Function LowerBounds.Bytes.Exact
open scoped ENNReal Pointwise
variable {n : ℕ}

theorem sharedMass : SharedMass := fun n T s hK hs => by
  have e : T.rate s = ∑ z ∈ T.tile.image (· - scale T.c s), T.shown s z := by
    rw [sum_image fun _ _ _ _ => sub_left_injective.eq_iff.1, Test.rate, div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun x hx => by rw [Test.shown, sub_add_cancel, if_pos hx, div_eq_mul_inv]
  rw [e, ← sum_filter_ne_zero]
  refine (sum_le_card_nsmul _ _ ((1 : ℝ≥0∞) / #T.tile) fun z _ => ?_).trans ?_
  · unfold Test.shown; split_ifs
    exacts [ENNReal.div_le_div_right (T.pass_le _ _) _, zero_le]
  · rw [nsmul_eq_mul, mul_one_div]
    refine ENNReal.div_le_div_right (Nat.cast_le.2 (card_le_card fun z hz => ?_)) _
    have all : ∀ s', size s' ≤ 4 → z + scale T.c s' ∈ T.tile := fun s' hs' => by_contra fun h =>
      (mem_filter.1 hz).2 (by rw [hK s s' hs hs', Test.shown, if_neg h])
    exact mem_filter.2 ⟨by simpa [scale_zero] using all 0 (by simp [size_zero]), all⟩

theorem split {ι : Type} (T : Finset ι) (t : ℤ) (h : |t| ≤ 4 * #T) : ∃ u : ι → ℤ, (∀ e, |u e| ≤ 4) ∧ ∑ e ∈ T, u e = t := by
  induction T using Finset.induction_on generalizing t with
  | empty => exact ⟨0, by simp, by simpa using (abs_nonpos_iff.1 (by simpa using h)).symm⟩
  | insert a T ha ih =>
    rw [card_insert_of_notMem ha] at h
    push_cast at h
    obtain ⟨d, hd, hd'⟩ : ∃ d : ℤ, |d| ≤ 4 ∧ |t - d| ≤ 4 * #T := by
      refine ⟨max (-4) (min t 4), ?_, ?_⟩ <;> rw [abs_le] at * <;> omega
    obtain ⟨u, hu, e⟩ := ih _ hd'
    refine ⟨update u a d, fun x => ?_, ?_⟩
    · rw [update_apply]; split_ifs; exacts [hd, hu x]
    · rw [sum_insert ha, update_self, sum_congr rfl fun x hx => update_of_ne (ne_of_mem_of_not_mem hx ha) _ _, e]; ring

/-- Each shift in `[-196, 196]` occurs at each coefficient. -/
theorem shift_attained {c : Fin 256 → ℤ} (hc : c ∈ Ball) (i : Fin (n * 256)) {t : ℤ} (ht : |t| ≤ 196) :
    ∃ s : Vec n ℤ, size s ≤ 4 ∧ scale c s i = t := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hc
  have tri : ∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1 := fun k => by simpa using Fintype.mem_piFinset.1 h1 k
  let g : Fin 256 → ℤ := fun e => if e ≤ i.modNat then c (i.modNat - e) else -c (i.modNat - e)
  let T : Finset (Fin 256) := {e | c (i.modNat - e) ≠ 0}
  have cT : #T = 49 := h2 ▸ card_equiv (Equiv.subLeft i.modNat) fun e => by simp [T]
  obtain ⟨u, hu, e⟩ := split T t (by rw [cT]; exact ht)
  have g2 : ∀ x, g x * (g x * u x) = if x ∈ T then u x else 0 := fun x => by
    simp only [g, T, mem_filter, mem_univ, true_and]
    rcases tri (i.modNat - x) with h | h | h <;> simp [h] <;> split_ifs <;> simp
  refine ⟨fun j => g j.modNat * u j.modNat, size_le_iff_abs.2 fun j => ?_, ?_⟩
  · have := hu j.modNat
    simp only [g]
    rcases tri (i.modNat - j.modNat) with h | h | h <;> split_ifs <;> simp [h, this]
  · simp only [scale, ringMul, Int.cast_id, Negacyclic.modNat_pair]
    refine (sum_congr rfl fun x _ => g2 x).trans ?_
    rw [sum_ite_mem, univ_inter, e]

theorem line {S X : Finset ℤ} (h : ∀ x ∈ X, ∀ t, |t| ≤ 196 → x + t ∈ S) : #X ≤ #S - 392 := by
  rcases X.eq_empty_or_nonempty with rfl | ne
  · simp
  have := cauchy_davenport_add_of_linearOrder_isCancelAdd ne (t := Icc (-196) 196) ⟨0, by simp⟩
  have sub : X + Icc (-196) 196 ⊆ S := fun z hz => by
    obtain ⟨x, hx, t, ht, rfl⟩ := mem_add.1 hz
    exact h x hx t (abs_le.2 (mem_Icc.1 ht))
  have := card_le_card sub
  simp only [Int.card_Icc] at *
  omega

theorem productTiles : ProductTiles := fun n S c hc => by
  refine (card_le_card (t := Fintype.piFinset fun i => (core (Fintype.piFinset S) c).image (· i)) fun z hz =>
    Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ hz).trans ?_
  rw [Fintype.card_piFinset]
  refine prod_le_prod' fun i _ => line fun x hx t ht => ?_
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
  obtain ⟨s, hs, rfl⟩ := shift_attained hc i ht
  exact Fintype.mem_piFinset.1 ((mem_filter.1 hz).2 s hs) i

theorem uniformBox : UniformBox := fun n T a w s hc hP hK hs => by
  have h : T.rate s ≤ ((w - 392 : ℕ) / w : ℝ≥0∞) ^ (n * 256) := by
    refine (sharedMass n T s hK hs).trans ?_
    have := productTiles n (fun i => Ico (a i) (a i + w)) T.c hc
    rw [hP, Fintype.card_piFinset, div_eq_mul_inv, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow]
    simp only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast, prod_const, card_univ, Fintype.card_fin] at this ⊢
    push_cast
    exact mul_le_mul_left (by exact_mod_cast this) _
  refine ⟨h, ?_⟩
  rintro rfl rfl
  refine h.trans ?_
  have num : 1000 * (2 ^ 19 - 392) ^ (5 * 256) ≤ 385 * (2 ^ 19) ^ (5 * 256) := by decide +kernel
  generalize 5 * 256 = m at num
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv,
    ENNReal.div_le_iff (by simp) (by finiteness), mul_comm, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), mul_comm, mul_comm _ (385 : ℝ≥0∞)]
  exact_mod_cast num

/-- One coset: a set whose sum with a box of side 8 has at most `N ≤ ρ^m` points. -/
theorem one_coset {m : ℕ} (Y : Finset (Fin m → ℤ)) {N ρ : ℝ} (ρ0 : 0 < ρ) (h : (#(Y + Bytes.Exact.box m 8) : ℝ) ≤ N)
    (hN : N ≤ ρ ^ m) :
    (#Y : ℝ) ≤ N * max (1 - 8 / ρ) 0 ^ m := by
  have N0 : 0 ≤ N := (Nat.cast_nonneg _).trans h
  rcases Y.eq_empty_or_nonempty with rfl | ne
  · simp only [card_empty, Nat.cast_zero]; positivity
  rcases m.eq_zero_or_pos with rfl | m0
  · simpa using le_trans (by exact_mod_cast card_le_card_add_right ⟨0, zero_mem_box 0 8⟩) h
  have Y0 : (0 : ℝ) < #Y := by exact_mod_cast ne.card_pos
  obtain ⟨σ, σ0, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ^ m = #Y :=
    ⟨_, Real.rpow_pos_of_pos Y0 _, Real.rpow_inv_natCast_pow Y0.le m0.ne'⟩
  have g := (gridSum m 8 Y σ σ0 hσ.ge).trans h
  rw [← hσ, ← mul_pow, show σ * (1 + (8 : ℕ) / σ) = σ + 8 by field_simp; norm_num] at g
  have le : σ + 8 ≤ ρ := le_of_pow_le_pow_left₀ m0.ne' ρ0.le (g.trans hN)
  rw [← hσ]
  refine le_trans (le_of_eq ?_) (mul_le_mul g (pow_le_pow_left₀ (b := max (1 - 8 / ρ) 0) (a := σ / (σ + 8)) (by positivity)
    (le_max_of_le_left ?_) m) (by positivity) N0)
  · rw [← mul_pow]; congr 1; field_simp
  · have : 8 / ρ ≤ 8 / (σ + 8) := by gcongr
    have : σ / (σ + 8) = 1 - 8 / (σ + 8) := by field_simp; ring
    linarith

theorem anyTile : AnyTile := fun n P c ρ hc ρ0 hP => by
  let f := (scaleLin ℤ n c).toAddMonoidHom
  have hf : Injective f := scale_injective hc
  let π : Vec n ℤ → Vec n ℤ ⧸ f.range := QuotientAddGroup.mk
  have same : ∀ x y, π (x + f y) = π x := fun x y => Eq.symm (QuotientAddGroup.eq.2 ⟨y, by simp⟩)
  have maps : ((core P c : Finset _) : Set _).MapsTo π (P.image π) := fun z hz => mem_image_of_mem _ (mem_filter.1 hz).1
  rw [card_eq_sum_card_fiberwise maps, card_eq_sum_card_image π P, Nat.cast_sum, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨x₀, -, rfl⟩ := mem_image.1 hq
  have inj : ∀ x, Injective fun y => x + f y := fun _ _ _ e => hf (add_left_cancel e)
  have back : ∀ x, π x = π x₀ → ∃ y, x = x₀ + f y := fun x e => by
    obtain ⟨y, hy⟩ := QuotientAddGroup.eq.1 e.symm
    exact ⟨y, by rw [hy]; abel⟩
  let Y := (core P c).preimage (fun y => x₀ + f y) (inj x₀).injOn
  have e : {x ∈ core P c | π x = π x₀} = Y.image fun y => x₀ + f y := by
    ext x
    simp only [mem_filter (p := fun x => π x = π x₀), mem_image, Y, mem_preimage]
    refine ⟨fun ⟨hx, e⟩ => ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := back x e; exact ⟨y, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨hy, same _ _⟩
  rw [e, card_image_of_injective _ (inj x₀)]
  refine one_coset Y ρ0 (Nat.cast_le.2 ?_) (le_trans (Nat.cast_le.2 (card_le_card fun x hx => ?_)) (hP x₀))
  · refine card_le_card_of_injOn (fun y => x₀ + f (y - fun _ => 4)) (fun z hz => ?_) fun _ _ _ _ e =>
      sub_left_injective (inj x₀ e)
    obtain ⟨y, hy, w, hw, rfl⟩ := mem_add.1 hz
    refine mem_filter.2 ⟨?_, same _ _⟩
    show x₀ + f (y + w - fun _ => 4) ∈ P
    rw [add_sub_assoc, f.map_add, ← add_assoc]
    refine (mem_filter.1 (mem_preimage.1 hy)).2 _ (size_le_iff.2 fun i => ?_)
    have := mem_Icc.1 (Fintype.mem_piFinset.1 hw i)
    simp only [Pi.sub_apply]; omega
  · exact mem_filter.2 ⟨(mem_filter.1 hx).1, back x (mem_filter.1 hx).2⟩

end LowerBounds.Nonce.Tiles

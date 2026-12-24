import ExactSeeds.Proof.OnePlan
/-! # Means in the middle run

The counts of values that pass, and the invariance of leaks under shifts, in the form of means. -/
noncomputable section
namespace ExactSeeds.Proof.One
open Classical Finset Common Common.Regularity Online
open scoped BigOperators ENNReal

theorem mean_pair {α β : Type} (p : PMF α) (p' : PMF β) (g : α × β → ℝ≥0∞) :
    mean (do pure (← p, ← p')) g = mean p fun y => mean p' fun w => g (y, w) := by
  simp only [mean_bind', mean_pure']
/-- The middle draw is a product. -/
theorem mean_middle (g : Draw → ℝ≥0∞) :
    mean middleDraw g = mean (nonce 5) fun y => mean (unif (Vec 6 Fq)) fun w => g (y, w) :=
  mean_pair _ _ g
theorem mean_middle' (g : Draw → ℝ≥0∞) :
    mean middleDraw g = mean (unif (Vec 6 Fq)) fun w => mean (nonce 5) fun y => g (y, w) :=
  (mean_middle g).trans (mean_comm _ _ fun y w => g (y, w))

/-- A function of the high bits and of both leaks has one mean for all shifts. -/
theorem mean_leaks (h : MiddleLeaks) (eW : Tops → Vec 6 ℤ) (eY : Tops → Vec 5 ℤ) (F : Tops × Leak 6 × Leak 5 → ℝ≥0∞) :
    mean middleDraw (fun x => F (tops x.2, leakW x.2 (eW (tops x.2)), leakY x.1 (eY (tops x.2)))) =
      mean middleDraw fun x => F (tops x.2, leakW x.2 0, leakY x.1 0) :=
  (mean_map' _ _ F).symm.trans ((congrArg (fun p => mean p F) (h eW eY)).trans (mean_map' _ _ F))

theorem nonceLeak_of (h : MiddleLeaks) : NonceLeak := by
  intro e F
  have h1 := mean_leaks h 0 (fun _ => e) fun r => F r.2.2
  rw [mean_middle, mean_middle] at h1
  calc _ = mean (nonce 5) fun y => mean (unif (Vec 6 Fq)) fun _ => F (leakY y e) :=
        mean_congr _ fun y _ => (mean_const _ _).symm
    _ = mean (nonce 5) fun y => mean (unif (Vec 6 Fq)) fun _ => F (leakY y 0) := h1
    _ = _ := mean_congr _ fun y _ => mean_const _ _

/-- A function of the high bits and of the leak of the low part has one mean for all shifts. -/
theorem mean_lowLeak (h : MiddleLeaks) (e : Tops → Vec 6 ℤ) (F : Tops → Leak 6 → ℝ≥0∞) :
    mean (unif (Vec 6 Fq)) (fun w => F (tops w) (leakW w (e (tops w)))) =
      mean (unif (Vec 6 Fq)) fun w => F (tops w) (leakW w 0) := by
  have h1 := mean_leaks h e 0 fun r => F r.1 r.2.1
  rw [mean_middle', mean_middle'] at h1
  calc _ = mean (unif (Vec 6 Fq)) fun w => mean (nonce 5) fun _ => F (tops w) (leakW w (e (tops w))) :=
        mean_congr _ fun y _ => (mean_const _ _).symm
    _ = mean (unif (Vec 6 Fq)) fun w => mean (nonce 5) fun _ => F (tops w) (leakW w 0) := h1
    _ = _ := mean_congr _ fun y _ => mean_const _ _

/-- A mean under a uniform draw, where all fibres of `φ` hold `n` values with the property `P`. -/
theorem mean_fibers {α β : Type} [Fintype α] [Nonempty α] (P : α → Prop) (φ : α → β) (T : Finset β) (n : ℝ≥0∞)
    (maps : ∀ a, P a → φ a ∈ T) (count : ∀ b ∈ T, (#{a | P a ∧ φ a = b} : ℝ≥0∞) = n) (F : β → ℝ≥0∞) :
    mean (unif α) (fun a => ind (P a) * F (φ a)) = n * (∑ b ∈ T, F b) / Fintype.card α := by
  rw [mean_unif]
  congr 1
  have e : ∑ a, ind (P a) * F (φ a) = ∑ a with P a, F (φ a) := by
    rw [sum_filter]
    exact sum_congr rfl fun a _ => by by_cases h : P a <;> simp [ind, h]
  rw [e, ← sum_fiberwise_of_maps_to' (t := T) (g := φ) (fun a ha => maps a (mem_filter.1 ha).2), mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_const, nsmul_eq_mul, filter_filter, ← count b hb]

/-- The same for fibres of the high bits. -/
theorem mean_tops {α τ : Type} [Fintype α] [Nonempty α] [Fintype τ] (P : τ → α → Prop) (top : α → τ) (n : ℝ≥0∞)
    (count : ∀ a, ∃ s : Finset α, (∀ w, w ∈ s ↔ top w = a ∧ P a w) ∧ (#s : ℝ≥0∞) = n) (F : τ → ℝ≥0∞) :
    mean (unif α) (fun w => ind (P (top w) w) * F (top w)) = n * (∑ a, F a) / Fintype.card α := by
  refine mean_fibers (fun w => P (top w) w) top univ n (fun _ _ => mem_univ _) (fun a _ => ?_) F
  obtain ⟨s, hs, e⟩ := count a
  rw [← e]
  refine congrArg (fun s : Finset α => ((#s : ℕ) : ℝ≥0∞)) (Finset.ext fun w => ?_)
  rw [hs, mem_filter]
  exact ⟨fun ⟨_, h, e⟩ => ⟨e, e ▸ h⟩, fun ⟨e, h⟩ => ⟨mem_univ _, e ▸ h, e⟩⟩
/-- The same where the high bits and a value in `T` name one point. -/
theorem mean_tops_pair {α τ β : Type} [Fintype α] [Nonempty α] [Fintype τ] (P : τ → α → Prop) (top : α → τ)
    (φ : τ → α → β) (T : Finset β) (maps : ∀ a w, P a w → φ a w ∈ T)
    (count : ∀ a, ∀ b ∈ T, ∃ s : Finset α, (∀ w, w ∈ s ↔ top w = a ∧ P a w ∧ φ a w = b) ∧ #s = 1) (F : τ → β → ℝ≥0∞) :
    mean (unif α) (fun w => ind (P (top w) w) * F (top w) (φ (top w) w)) = 1 * (∑ a, ∑ b ∈ T, F a b) / Fintype.card α := by
  refine (mean_fibers (fun w => P (top w) w) (fun w => (top w, φ (top w) w)) (univ ×ˢ T) 1
    (fun w h => mem_product.2 ⟨mem_univ _, maps _ w h⟩) (fun b hb => ?_) fun b => F b.1 b.2).trans (by rw [sum_product])
  obtain ⟨s, hs, e⟩ := count b.1 b.2 (mem_product.1 hb).2
  rw [← Nat.cast_one, ← e]
  refine congrArg (fun s : Finset α => ((#s : ℕ) : ℝ≥0∞)) (Finset.ext fun w => ?_)
  simp only [hs, mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨h, e⟩ => ?_, fun ⟨e, h, e'⟩ => ?_⟩
  · subst e
    exact ⟨rfl, h, rfl⟩
  · rw [e]
    exact ⟨h, Prod.ext rfl e'⟩

/-- The vectors with coefficients in `[lo, lo + w]`. -/
def boxSet (n : ℕ) (lo : ℤ) (w : ℕ) : Finset (Vec n ℤ) := Fintype.piFinset fun _ => Icc lo (lo + w)
theorem mem_boxSet {n : ℕ} {lo : ℤ} {w : ℕ} {u : Vec n ℤ} : u ∈ boxSet n lo w ↔ ∀ k, lo ≤ u k ∧ u k ≤ lo + w := by
  simp only [boxSet, Fintype.mem_piFinset, mem_Icc]
theorem mean_box (n : ℕ) (lo : ℤ) (w : ℕ) (F : Vec n ℤ → ℝ≥0∞) :
    mean (boxInt n lo w) F = (∑ u ∈ boxSet n lo w, F u) / (w + 1) ^ (n * 256) := by
  rw [boxInt, mean_map', mean_unif, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one]
  congr 1
  refine sum_nbij (fun v i => lo + (v i).val) (fun v _ => ?_) (fun v _ v' _ h => ?_) (fun u hu => ?_) fun _ _ => rfl
  · refine mem_boxSet.2 fun i => ?_
    have := (v i).2
    omega
  · exact funext fun i => Fin.ext (by have := congrFun h i; simp only at this; omega)
  · have r := mem_boxSet.1 hu
    refine ⟨fun i => ⟨(u i - lo).toNat, by have := r i; omega⟩, by simp, funext fun i => ?_⟩
    have := r i
    simp only
    omega

theorem card_vec (n : ℕ) (β : Type) [Fintype β] :
    (Fintype.card (Vec n β) : ℝ≥0∞) = (Fintype.card β : ℝ≥0∞) ^ (n * 256) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
theorem card_Fq : (Fintype.card Fq : ℝ≥0∞) = 8380417 := by rw [ZMod.card]; norm_num [q]
theorem card_low : (Fintype.card (Vec 6 Fq) : ℝ≥0∞) = 8380417 ^ 1536 :=
  (card_vec 6 Fq).trans (congrArg₂ (fun (x : ℝ≥0∞) (n : ℕ) => x ^ n) card_Fq (by norm_num))
theorem box_size : (((523382 : ℕ) : ℝ≥0∞) + 1) ^ (6 * 256) = 523383 ^ 1536 :=
  congrArg₂ (fun (x : ℝ≥0∞) (n : ℕ) => x ^ n) (by norm_num) (by norm_num)

theorem div_pow_mul (N Q X : ℝ≥0∞) (n : ℕ) : N ^ n * X / Q ^ n = (N / Q) ^ n * X := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow, mul_right_comm]
theorem sum_div_pow {ι : Type} (s : Finset ι) (x : ι → ℝ≥0∞) {N : ℝ≥0∞} (Q : ℝ≥0∞) (n : ℕ) (h0 : N ≠ 0) (h1 : N ≠ ⊤) :
    1 * (∑ a ∈ s, x a) / Q ^ n = (N / Q) ^ n * ∑ a ∈ s, x a / N ^ n := by
  simp only [div_eq_mul_inv (x _), ← sum_mul]
  rw [← div_pow_mul, mul_comm (∑ a ∈ s, x a), ← mul_assoc,
    ENNReal.mul_inv_cancel (pow_ne_zero n h0) (ENNReal.pow_ne_top h1)]

/-- A low part that passes lies in the range of passing values. -/
theorem pass_range (hT : LowTest) {w : Vec 6 Fq} {e : Vec 6 ℤ} (he : ∀ k, |e k| ≤ 196) (h : AllPass (leakW w e))
    (k : Fin (6 * 256)) : 197 ≤ lowPart w e k ∧ lowPart w e k ≤ G - 197 :=
  ((hT (w k) (e k) (he k)).2 (h k)).2.2.2

set_option linter.constructorNameAsVariable false in
theorem lowBox_of (hT : LowTest) (hM : MiddleLow) : LowBox := by
  intro e F he
  refine (mean_tops_pair (fun a (w : Vec 6 Fq) => AllPass (leakW w (e a))) tops (fun a w => lowPart w (e a))
    (boxSet 6 197 523382) (fun a w hw => ?_) (fun a u hu => ?_) F).trans ?_
  · rw [mem_boxSet]
    intro k
    have := pass_range hT (he _) hw k
    simp only [G] at this
    omega
  · rw [mem_boxSet] at hu
    have r : ∀ k, 197 ≤ u k ∧ u k ≤ G - 197 := fun k => by
      have := hu k
      simp only [G]
      omega
    refine ⟨_, fun w => ?_, (hM ⟨1, one_pos, fun _ => True, fun _ _ => trivial⟩ a (e a) (he a)).1 u r⟩
    rw [mem_filter_univ]
    exact and_congr_right fun _ => and_congr_right fun _ => funext_iff.symm
  · rw [card_low, sum_div_pow _ _ _ _ (N := 523383) (by norm_num) (by norm_num)]
    simp only [mean_box, box_size]

theorem lowOver_of (hM : MiddleLow) : LowOver := by
  intro σ e F he
  refine (mean_tops (fun a (w : Vec 6 Fq) => AllPass (leakW w (e a)) ∧ σ.Over (near (leakW w (e a)))) tops
    (523383 ^ 1536 * .ofReal (σ.rate (631 / 523383))) (fun a => ?_) F).trans ?_
  · have h1 := (hM σ a (e a) (he a)).2
    have h2 : ENNReal.ofReal (523383 ^ 1536 * σ.rate (631 / 523383)) =
        523383 ^ 1536 * .ofReal (σ.rate (631 / 523383)) := by
      rw [ENNReal.ofReal_mul (pow_nonneg (by norm_num) _), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    refine ⟨_, fun w => ?_, (ENNReal.ofReal_natCast _).symm.trans ((congrArg _ h1).trans h2)⟩
    rw [mem_filter_univ]
    exact Iff.rfl
  · rw [card_low, mul_assoc, div_pow_mul, mul_assoc]
end ExactSeeds.Proof.One

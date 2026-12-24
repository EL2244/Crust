import LowerBounds.Reject.Proof.Local
/-! # Boxes: the envelope and the exact formula

A key part of size `η` moves each coefficient of the response by at most `49 η`, and some key part moves a given
coefficient by exactly `49 η` or `-49 η`. So the envelope of a box is the inner box, and the bound factors over the
1,280 coefficients. -/
noncomputable section
namespace LowerBounds.Reject
open Classical Common Function Finset
open scoped ENNReal

theorem boxInt_apply (n : ℕ) (lo : ℤ) (w : ℕ) (v : Vec n ℤ) :
    boxInt n lo w v = if ∀ i, lo ≤ v i ∧ v i ≤ lo + w then (((w + 1 : ℕ) : ℝ≥0∞) ^ (n * 256))⁻¹ else 0 := by
  unfold boxInt
  rw [PMF.monad_map_eq_map, PMF.map_apply]
  split_ifs with h
  · let k : Vec n (Fin (w + 1)) := fun i => ⟨(v i - lo).toNat, by have := h i; omega⟩
    rw [tsum_eq_single k]
    · have hk : v = fun i => lo + ((k i : ℕ) : ℤ) := by
        funext i; simp only [k]; have := h i; omega
      rw [if_pos hk]
      simp [unif, PMF.uniformOfFintype_apply, Fintype.card_fin]
    · intro k' hk'
      rw [if_neg]
      intro hv; apply hk'; funext i; ext
      have := congrFun hv i
      simp only [k] at this ⊢
      omega
  · refine ENNReal.tsum_eq_zero.2 fun k => ?_
    rw [if_neg]
    intro hv; apply h; intro i; rw [hv]
    have := (k i).isLt
    constructor <;> push_cast <;> omega

theorem box_key_support (s : Vec 5 ℤ) : s ∈ (boxInt 5 (-4) 8).support ↔ ∀ i, -4 ≤ s i ∧ s i ≤ 4 := by
  rw [PMF.mem_support_iff, boxInt_apply]
  split_ifs with h
  · simp only [ne_eq, ENNReal.inv_eq_zero, ENNReal.pow_eq_top_iff, ENNReal.natCast_ne_top, false_and,
      not_false_eq_true, true_iff]
    intro i; have := h i; constructor <;> omega
  · simp only [ne_eq, not_true_eq_false, false_iff]
    intro h'; apply h; intro i; have := h' i; constructor <;> push_cast <;> omega

theorem stock_full (s : Vec 5 ℤ) (hs : ∀ i, s i = -((4 : ℕ) : ℤ) ∨ s i = 0 ∨ s i = (4 : ℕ)) :
    s ∈ (boxInt 5 (-4) 8).support := by
  rw [box_key_support]
  intro i
  rcases hs i with h | h | h <;> rw [h] <;> norm_num

theorem box_shown (c : Fin 256 → ℤ) (κ : PMF (Vec 5 ℤ)) (a : ℕ) (s z : Vec 5 ℤ) :
    (boxParty c κ a).shown 1 s z = boxInt 5 (-(a : ℤ) + 1) (2 * a - 1) (z - scale c s) := by
  unfold Party.shown
  rw [tsum_eq_single (z - scale c s)]
  · simp [boxParty]
  · intro y hy
    rw [if_neg]
    intro h; apply hy
    simp only [boxParty] at h
    rw [← h]; abel

/-- The factor of a challenge on coefficient `e` of a key part, for the response's coefficient `k`. -/
def coef (c : Fin 256 → ℤ) (k e : Fin 256) : ℤ := if e ≤ k then c (k - e) else -c (k - e)

theorem scale_apply (c : Fin 256 → ℤ) (v : Vec 5 ℤ) (i : Fin (5 * 256)) :
    scale c v i = ∑ e, coef c i.modNat e * v (finProdFinEquiv (i.divNat, e)) := by
  simp [scale, ringMul, coef]

theorem coef_abs (c : Fin 256 → ℤ) (hc : IsChallenge c) (k e : Fin 256) :
    |coef c k e| = if c (k - e) ≠ 0 then 1 else 0 := by
  unfold coef
  rcases hc.1 (k - e) with h | h | h <;> split_ifs <;> simp_all

theorem coef_sq (c : Fin 256 → ℤ) (hc : IsChallenge c) (k e : Fin 256) : coef c k e * coef c k e = |coef c k e| := by
  unfold coef
  rcases hc.1 (k - e) with h | h | h <;> split_ifs <;> simp_all

theorem sum_abs_coef (c : Fin 256 → ℤ) (hc : IsChallenge c) (k : Fin 256) : ∑ e, |coef c k e| = 49 := by
  simp_rw [coef_abs c hc]
  rw [Fintype.sum_equiv (Equiv.subLeft k) (fun e => if c (k - e) ≠ 0 then (1 : ℤ) else 0)
    (fun e => if c e ≠ 0 then (1 : ℤ) else 0) (fun e => rfl), sum_boole]
  rw [hc.2]; rfl

theorem divNat_modNat (j : Fin 5) (e : Fin 256) :
    (finProdFinEquiv (j, e) : Fin (5 * 256)).divNat = j ∧ (finProdFinEquiv (j, e) : Fin (5 * 256)).modNat = e := by
  have := finProdFinEquiv.symm_apply_apply (j, e)
  simp only [finProdFinEquiv_symm_apply] at this
  exact Prod.ext_iff.1 this

theorem shift_le (c : Fin 256 → ℤ) (hc : IsChallenge c) (η : ℕ) (s : Vec 5 ℤ) (hs : ∀ i, |s i| ≤ η)
    (i : Fin (5 * 256)) : |scale c s i| ≤ 49 * η := by
  rw [scale_apply]
  calc |∑ e, coef c i.modNat e * s (finProdFinEquiv (i.divNat, e))|
      ≤ ∑ e, |coef c i.modNat e * s (finProdFinEquiv (i.divNat, e))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, |coef c i.modNat e| * η := by
        refine sum_le_sum fun e _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hs _) (abs_nonneg _)
    _ = 49 * η := by rw [← sum_mul, sum_abs_coef c hc]

/-- The key part that moves coefficient `i` of the response by `49 m`. -/
def extreme (c : Fin 256 → ℤ) (i : Fin (5 * 256)) (m : ℤ) : Vec 5 ℤ :=
  fun idx => if idx.divNat = i.divNat then m * coef c i.modNat idx.modNat else 0

theorem extreme_shift (c : Fin 256 → ℤ) (hc : IsChallenge c) (i : Fin (5 * 256)) (m : ℤ) :
    scale c (extreme c i m) i = 49 * m := by
  rw [scale_apply]
  have h : ∀ e, coef c i.modNat e * extreme c i m (finProdFinEquiv (i.divNat, e)) = m * |coef c i.modNat e| := by
    intro e
    obtain ⟨h1, h2⟩ := divNat_modNat i.divNat e
    simp only [extreme, h1, h2, if_true]
    rw [← coef_sq c hc]; ring
  simp_rw [h]
  rw [← mul_sum, sum_abs_coef c hc]; ring

theorem extreme_mem (c : Fin 256 → ℤ) (hc : IsChallenge c) {κ : PMF (Vec 5 ℤ)} {η : ℕ}
    (hκ : ∀ s : Vec 5 ℤ, (∀ i, s i = -(η : ℤ) ∨ s i = 0 ∨ s i = η) → s ∈ κ.support)
    (i : Fin (5 * 256)) (m : ℤ) (hm : m = η ∨ m = -η) : extreme c i m ∈ κ.support := by
  refine hκ _ fun idx => ?_
  unfold extreme coef
  rcases hm with rfl | rfl <;> split_ifs <;>
    rcases hc.1 (i.modNat - idx.modNat) with h | h | h <;> simp [h]

/-- A bounded key part that can be any vector over `{-η, 0, η}` has size `η`. -/
theorem hasSize_of_full {κ : PMF (Vec 5 ℤ)} {η : ℕ} (hb : ∀ s ∈ κ.support, ∀ i, |s i| ≤ η)
    (hκ : ∀ s : Vec 5 ℤ, (∀ i, s i = -(η : ℤ) ∨ s i = 0 ∨ s i = η) → s ∈ κ.support) : HasSize κ η :=
  ⟨hb, fun c hc i => ⟨⟨_, extreme_mem c hc hκ i η (Or.inl rfl), extreme_shift c hc i _⟩,
    _, extreme_mem c hc hκ i (-η) (Or.inr rfl), (extreme_shift c hc i _).trans (by ring)⟩⟩

theorem stock_hasSize : HasSize (boxInt 5 (-4) 8) 4 :=
  hasSize_of_full (fun s hs i => by have := (box_key_support s).1 hs i; rw [abs_le]; constructor <;> omega) stock_full

theorem iInf_ite_const {ι : Type} [Nonempty ι] (P : ι → Prop) [∀ i, Decidable (P i)] [Decidable (∀ i, P i)]
    (M : ℝ≥0∞) : (⨅ i, if P i then M else 0) = if ∀ i, P i then M else 0 := by
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact le_antisymm ((iInf_le _ i).trans (by simp [hi])) zero_le

theorem box_envelope (c : Fin 256 → ℤ) (hc : IsChallenge c) {κ : PMF (Vec 5 ℤ)} {η : ℕ} (hκ : HasSize κ η) (a : ℕ)
    (ha : 1 ≤ a) (z : Vec 5 ℤ) :
    (boxParty c κ a).envelope z =
      if ∀ i, -(a : ℤ) + 1 + 49 * η ≤ z i ∧ z i ≤ a - 49 * η then (((2 * a : ℕ) : ℝ≥0∞) ^ (5 * 256))⁻¹ else 0 := by
  unfold Party.envelope
  have hne : Nonempty (boxParty c κ a).key.support := (boxParty c κ a).key.support_nonempty.to_subtype
  have hw : 2 * a - 1 + 1 = 2 * a := by omega
  have e1 : ∀ s : (boxParty c κ a).key.support, (boxParty c κ a).shown 1 s.1 z =
      if ∀ i, -(a : ℤ) + 1 ≤ (z - scale c s.1) i ∧ (z - scale c s.1) i ≤ -(a : ℤ) + 1 + ((2 * a - 1 : ℕ) : ℤ)
      then (((2 * a : ℕ) : ℝ≥0∞) ^ (5 * 256))⁻¹ else 0 := by
    intro s
    rw [box_shown, boxInt_apply, hw]
  simp_rw [e1]
  refine (iInf_ite_const _ _).trans ?_
  have key : (∀ s : (boxParty c κ a).key.support, ∀ i, -(a : ℤ) + 1 ≤ (z - scale c s.1) i ∧
      (z - scale c s.1) i ≤ -(a : ℤ) + 1 + ((2 * a - 1 : ℕ) : ℤ)) ↔ ∀ i, -(a : ℤ) + 1 + 49 * η ≤ z i ∧ z i ≤ a - 49 * η := by
    constructor
    · intro h i
      obtain ⟨⟨s₁, m1, e1⟩, s₂, m2, e2⟩ := hκ.2 c hc i
      have h1 := h ⟨s₁, m1⟩ i
      have h2 := h ⟨s₂, m2⟩ i
      simp only [Pi.sub_apply, e1, e2] at h1 h2
      constructor <;> omega
    · intro h s i
      have h1 := shift_le c hc η s.1 (hκ.1 _ s.2) i
      rw [abs_le] at h1
      have h2 := h i
      simp only [Pi.sub_apply]
      constructor <;> omega
  by_cases hQ : ∀ i, -(a : ℤ) + 1 + 49 * η ≤ z i ∧ z i ≤ a - 49 * η
  · rw [if_pos (key.2 hQ), if_pos hQ]
  · rw [if_neg (mt key.1 hQ), if_neg hQ]

theorem tsum_interval (l h : ℤ) :
    ∑' t : ℤ, (if l ≤ t ∧ t ≤ h then (1 : ℝ≥0∞) else 0) = ((h + 1 - l).toNat : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := Finset.Icc l h) (fun t ht => by rw [if_neg]; simpa [Finset.mem_Icc] using ht)]
  rw [sum_boole, Finset.filter_true_of_mem (fun t ht => Finset.mem_Icc.1 ht), Int.card_Icc]

theorem boxEnvelope_holds : BoxEnvelope := by
  intro c κ η a hc hκ ha1 ha
  simp_rw [box_envelope c hc hκ a ha1]
  have e2 : ∀ z : Vec 5 ℤ, (if ∀ i, -(a : ℤ) + 1 + 49 * η ≤ z i ∧ z i ≤ a - 49 * η then
      (((2 * a : ℕ) : ℝ≥0∞) ^ (5 * 256))⁻¹ else 0) = (((2 * a : ℕ) : ℝ≥0∞) ^ (5 * 256))⁻¹ *
        ∏ i, (if -(a : ℤ) + 1 + 49 * η ≤ z i ∧ z i ≤ a - 49 * η then (1 : ℝ≥0∞) else 0) := by
    intro z
    rw [prod_boole]
    split_ifs with h1 h2 h2 <;> simp_all
  simp_rw [e2]
  rw [ENNReal.tsum_mul_left, tsum_pi_prod (fun _ t => if -(a : ℤ) + 1 + 49 * η ≤ t ∧ t ≤ a - 49 * η then (1 : ℝ≥0∞) else 0)]
  simp_rw [tsum_interval]
  rw [prod_const, card_univ, Fintype.card_fin]
  have hn : ((a : ℤ) - 49 * η + 1 - (-(a : ℤ) + 1 + 49 * η)).toNat = 2 * (a - 49 * η) := by omega
  have h3 : ∀ (n : ℕ) (N M : ℝ≥0∞), (M ^ n)⁻¹ * N ^ n = (N / M) ^ n := by
    intro n N M; rw [div_eq_mul_inv, mul_pow, ENNReal.inv_pow, mul_comm]
  rw [hn, h3, show (1280 : ℕ) = 5 * 256 by norm_num]
  refine congrArg (fun t : ℝ≥0∞ => t ^ (5 * 256)) ?_
  rw [Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

theorem size_lt_iff (v : Vec 5 ℤ) : size v < 524288 - 196 ↔ ∀ i, |v i| < 524092 := by
  unfold size
  rw [Finset.sup_lt_iff (by norm_num)]
  simp only [mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  rw [Int.abs_eq_natAbs]
  omega

theorem boxExact_holds : BoxExact := by
  intro T c κ η a hc hκ ha
  unfold ceiling
  have henv : ∀ j (v : Vec 5 ℤ), (boxParty c (κ j) (a j)).envelope v =
      if ∀ i, -(a j : ℤ) + 1 + 49 * η j ≤ v i ∧ v i ≤ a j - 49 * η j then (((2 * a j : ℕ) : ℝ≥0∞) ^ (5 * 256))⁻¹ else 0 :=
    fun j v => box_envelope c hc (hκ j) (a j) (ha j) v
  simp_rw [henv]
  let g : (Fin T → ℤ) → ℝ≥0∞ := fun v => if (∀ j, -(a j : ℤ) + 1 + 49 * η j ≤ v j ∧ v j ≤ a j - 49 * η j) ∧ |∑ j, v j| < 524092
    then ∏ j, ((2 * a j : ℕ) : ℝ≥0∞)⁻¹ else 0
  have hg : ∀ z : Fin T → Vec 5 ℤ, (if z ∈ Verifies then ∏ j, (if ∀ i, -(a j : ℤ) + 1 + 49 * η j ≤ z j i ∧ z j i ≤ a j - 49 * η j
      then (((2 * a j : ℕ) : ℝ≥0∞) ^ (5 * 256))⁻¹ else 0) else 0) = ∏ i, g (fun j => z j i) := by
    intro z
    have e1 : ∀ v : Fin T → ℤ, g v = (if (∀ j, -(a j : ℤ) + 1 + 49 * η j ≤ v j ∧ v j ≤ a j - 49 * η j) ∧ |∑ j, v j| < 524092
        then 1 else 0) * ∏ j, ((2 * a j : ℕ) : ℝ≥0∞)⁻¹ := by
      intro v; simp only [g]; split_ifs <;> simp
    simp_rw [e1]
    rw [prod_mul_distrib, prod_boole, prod_const, card_univ, Fintype.card_fin, ← prod_pow]
    simp_rw [ENNReal.inv_pow]
    have hV : z ∈ Verifies ↔ ∀ i, |∑ j, z j i| < 524092 := by
      show size (∑ j, z j) < 524288 - 196 ↔ _
      rw [size_lt_iff]
      simp only [Finset.sum_apply]
    by_cases h1 : ∀ i, (∀ j, -(a j : ℤ) + 1 + 49 * η j ≤ z j i ∧ z j i ≤ a j - 49 * η j) ∧ |∑ j, z j i| < 524092
    · rw [if_pos (hV.2 fun i => (h1 i).2), if_pos (fun i _ => h1 i), one_mul]
      refine prod_congr rfl fun j _ => ?_
      rw [if_pos (fun i => (h1 i).1 j)]
    · have hn : ¬ ∀ i ∈ (univ : Finset (Fin (5 * 256))), (∀ j, -(a j : ℤ) + 1 + 49 * η j ≤ z j i ∧ z j i ≤ a j - 49 * η j) ∧
          |∑ j, z j i| < 524092 := fun h => h1 fun i => h i (mem_univ i)
      rw [if_neg hn, zero_mul]
      by_cases h2 : z ∈ Verifies
      · rw [if_pos h2]
        push Not at h1
        obtain ⟨i, hi⟩ := h1
        have hi' : ¬ ∀ j, -(a j : ℤ) + 1 + 49 * η j ≤ z j i ∧ z j i ≤ a j - 49 * η j := fun h => absurd (hV.1 h2 i) (not_lt.2 (hi h))
        push Not at hi'
        obtain ⟨j, hj⟩ := hi'
        refine prod_eq_zero (mem_univ j) ?_
        rw [if_neg]
        intro h; have := h i; exact absurd this.2 (not_le.2 (hj this.1))
      · rw [if_neg h2]
  simp_rw [hg]
  rw [← (Equiv.piComm fun (_ : Fin T) (_ : Fin (5 * 256)) => ℤ).symm.tsum_eq]
  simp only [Equiv.piComm_symm, Equiv.piComm_apply]
  rw [tsum_pi_prod (fun _ v => g v), prod_const, card_univ, Fintype.card_fin,
    show (1280 : ℕ) = 5 * 256 by norm_num]
  rfl

end LowerBounds.Reject

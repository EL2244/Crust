import LowerBounds.Reject.Witness.Basic
import LowerBounds.Reject.Check.Witness.Stock
/-! # Key parts from a seed, and the bound on FIPS 204's nonce

A key part that is expanded from a 32-byte seed of its own is not uniform: for a fixed hash at most `2^256` of the `9^1280`
vectors are possible, and exact simulation reads which. For a random table in place of the hash the possible vectors still reach every largest shift,
so `HasSize` holds, while the vector 0 that `Many.BoxManyExact` needs is almost never among them.

The bound of `FipsIsBest` is reached by a key-free test and broken by a test that is not key-free. -/
noncomputable section
namespace LowerBounds.Reject.Witness
open Classical Common Function Finset
open scoped ENNReal

variable {n : ℕ}

/-! ## Key parts from a seed -/

/-- The key part that the table `f` gives for a uniform seed among `n`. -/
def seeded [NeZero n] (f : Fin n → Vec 5 ℤ) : PMF (Vec 5 ℤ) := (PMF.uniformOfFintype (Fin n)).map f

theorem mem_seeded [NeZero n] (f : Fin n → Vec 5 ℤ) (s : Vec 5 ℤ) : s ∈ (seeded f).support ↔ ∃ j, f j = s := by
  simp [seeded, PMF.support_map]

theorem mean_sum {D ι : Type} (s : Finset ι) (p : PMF D) (f : ι → D → ℝ≥0∞) :
    mean p (fun d => ∑ i ∈ s, f i d) = ∑ i ∈ s, mean p (f i) := by
  unfold mean
  simp only [mul_sum]
  exact Summable.tsum_finsetSum fun i _ => ENNReal.summable

theorem mean_each_prod {Y : Type} (σ : Fin n → PMF Y) (g : Fin n → Y → ℝ≥0∞) :
    mean (each n σ) (fun f => ∏ j, g j (f j)) = ∏ j, mean (σ j) (g j) := by
  rw [mean_each]
  simp only [← prod_mul_distrib]
  exact tsum_pi_prod fun j y => σ j y * g j y

theorem half_pow (m : ℕ) (hm : 1 ≤ m) : (1 - (m : ℝ≥0∞)⁻¹) ^ m ≤ 2⁻¹ := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hle : (m : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by exact_mod_cast hm)
  rw [← ENNReal.toReal_le_toReal (ENNReal.pow_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)) (by simp),
    ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  rw [← one_div (m : ℝ)]
  refine (Real.one_sub_div_pow_le_exp_neg hm').trans ?_
  rw [Real.exp_neg]
  exact inv_anti₀ (by norm_num) (by have := Real.add_one_le_exp (1 : ℝ); linarith)

/-- An event of mass `1/m` is missed by all of `780 m` or more draws with chance at most `2^-780`. -/
theorem all_miss {Y : Type} (κ : PMF Y) (P : Y → Prop) [DecidablePred P] (m : ℕ) (hm : 1 ≤ m) (hn : m * 780 ≤ n)
    (h : (m : ℝ≥0∞)⁻¹ ≤ mean κ fun s => if P s then 1 else 0) :
    mean (each n fun _ => κ) (fun f => ∏ j, if P (f j) then 0 else 1) ≤ 2⁻¹ ^ 780 := by
  rw [mean_each_prod (fun _ => κ) fun _ s => if P s then 0 else 1, prod_const, card_univ, Fintype.card_fin]
  have h1 : mean κ (fun s => if P s then 0 else 1) ≤ 1 - (m : ℝ≥0∞)⁻¹ := by
    refine ENNReal.le_sub_of_add_le_right (ENNReal.inv_ne_top.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hm)) ?_
    refine (add_le_add_right h _).trans ?_
    rw [← mean_add]
    exact mean_le_one _ fun s => by split_ifs <;> simp
  calc _ ≤ (1 - (m : ℝ≥0∞)⁻¹) ^ n := pow_le_pow_left' h1 n
    _ ≤ (1 - (m : ℝ≥0∞)⁻¹) ^ (m * 780) := pow_le_pow_right_of_le_one' tsub_le_self hn
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left' (half_pow m hm) _

/-- There are at most `2^512` challenges. -/
theorem few_challenges : ∃ S : Finset (Fin 256 → ℤ), #S ≤ 2 ^ 512 ∧ ∀ c, c ∈ S ↔ IsChallenge c := by
  refine ⟨(Fintype.piFinset fun _ => ({0, 1, -1} : Finset ℤ)).filter IsChallenge, (card_filter_le _ _).trans ?_, fun c => ?_⟩
  · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, show 512 = 2 * 256 from rfl, pow_mul]
    exact Nat.pow_le_pow_left (card_le_three.trans (by norm_num)) _
  · rw [mem_filter, Fintype.mem_piFinset]
    exact ⟨fun h => h.2, fun hc => ⟨fun k => by rcases hc.1 k with h | h | h <;> simp [h], hc⟩⟩

/-- Let a key distribution be bounded by `η` and reach each largest shift with mass `1/m`. A table of `780 m` or more
independent draws from it fails to give key parts of size `η` with chance at most `2^-256`. -/
theorem seeded_of_reaches [NeZero n] (κ : PMF (Vec 5 ℤ)) (η m : ℕ) (hb : ∀ s ∈ κ.support, ∀ i, |s i| ≤ η) (hm : 1 ≤ m)
    (hr : ∀ c, IsChallenge c → Check.Reaches c κ (49 * η) (m : ℝ≥0∞)⁻¹) (hn : m * 780 ≤ n) :
    mean (each n fun _ => κ) (fun f => if HasSize (seeded f) η then 0 else 1) ≤ 2⁻¹ ^ 256 := by
  obtain ⟨S, hS, hmem⟩ := few_challenges
  let up (c : Fin 256 → ℤ) (i : Fin (5 * 256)) (f : Fin n → Vec 5 ℤ) : ℝ≥0∞ :=
    ∏ j, if ((49 * η : ℕ) : ℤ) ≤ scale c (f j) i then 0 else 1
  let down (c : Fin 256 → ℤ) (i : Fin (5 * 256)) (f : Fin n → Vec 5 ℤ) : ℝ≥0∞ :=
    ∏ j, if scale c (f j) i ≤ -((49 * η : ℕ) : ℤ) then 0 else 1
  refine (mean_mono (g := fun f => ∑ c ∈ S, ∑ i, (up c i f + down c i f)) _ fun f hf => ?_).trans ?_
  · split_ifs with hs
    · exact zero_le
    have hf' : ∀ j i, |f j i| ≤ η := fun j => hb _ (by
      rw [PMF.mem_support_iff, each_apply] at hf
      exact fun h0 => hf (prod_eq_zero (mem_univ j) h0))
    by_contra hlt
    refine hs ⟨fun s h => ?_, fun c hc i => ?_⟩
    · obtain ⟨j, rfl⟩ := (mem_seeded f s).1 h
      exact hf' j
    have hterm : up c i f + down c i f < 1 := by
      refine lt_of_le_of_lt ?_ (not_le.1 hlt)
      refine le_trans ?_ (single_le_sum (f := fun c => ∑ i, (up c i f + down c i f)) (fun _ _ => zero_le) ((hmem c).2 hc))
      exact single_le_sum (f := fun i => up c i f + down c i f) (fun _ _ => zero_le) (mem_univ i)
    have hsh := fun j => abs_le.1 (shift_le c hc η (f j) (hf' j) i)
    constructor
    · by_contra hno
      refine (lt_of_le_of_lt le_self_add hterm).ne (prod_eq_one fun j _ => if_neg fun h => hno ?_)
      exact ⟨f j, (mem_seeded f _).2 ⟨j, rfl⟩, by have := hsh j; omega⟩
    · by_contra hno
      refine (lt_of_le_of_lt le_add_self hterm).ne (prod_eq_one fun j _ => if_neg fun h => hno ?_)
      exact ⟨f j, (mem_seeded f _).2 ⟨j, rfl⟩, by have := hsh j; omega⟩
  · rw [mean_sum]
    have hone : ∀ c ∈ S, mean (each n fun _ => κ) (fun f => ∑ i, (up c i f + down c i f)) ≤
        2 ^ 12 * 2⁻¹ ^ 780 := by
      intro c hc
      have hr' := hr c ((hmem c).1 hc)
      rw [mean_sum]
      refine (sum_le_card_nsmul _ _ (2 * 2⁻¹ ^ 780) fun i _ => ?_).trans ?_
      · rw [mean_add, two_mul]
        exact add_le_add (all_miss κ (fun s => ((49 * η : ℕ) : ℤ) ≤ scale c s i) m hm hn (hr' i).1)
          (all_miss κ (fun s => scale c s i ≤ -((49 * η : ℕ) : ℤ)) m hm hn (hr' i).2)
      · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        exact mul_le_mul_left (by norm_num) _
    refine (sum_le_card_nsmul _ _ _ hone).trans ?_
    have hc : (#S : ℝ≥0∞) ≤ 2 ^ 512 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ≥0∞)).2 hS
    rw [nsmul_eq_mul]
    refine (mul_le_mul_left hc _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← pow_add, show 780 = (512 + 12) + 256 from rfl, pow_add (2⁻¹ : ℝ≥0∞), ← mul_assoc, ← mul_pow,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]

/-- With `2^170` seeds or more, a table of independent uniform keys gives key parts of size 4, but for a chance of `2^-256`. -/
theorem seeded_hasSize [NeZero n] (hn : 2 ^ 170 ≤ n) :
    mean (each n fun _ => boxInt 5 (-4) 8) (fun f => if HasSize (seeded f) 4 then 0 else 1) ≤ 2⁻¹ ^ 256 := by
  refine seeded_of_reaches _ 4 (9 ^ 49) stock_hasSize.1 (Nat.one_le_pow _ _ (by norm_num)) (fun c hc => ?_)
    (le_trans (by norm_num) hn)
  have h := Check.stock_reaches c hc 1 (by norm_num)
  rwa [Nat.cast_one, mul_one, ← ENNReal.inv_pow, show (9 : ℝ≥0∞) ^ 49 = ((9 ^ 49 : ℕ) : ℝ≥0∞) by
    rw [Nat.cast_pow, Nat.cast_ofNat]] at h

/-- Control: with `2^256` seeds or fewer, such a table holds a given vector, 0 for instance, with chance at most `2^-3584`. -/
theorem seeded_lacks [NeZero n] (hn : n ≤ 2 ^ 256) (v : Vec 5 ℤ) :
    mean (each n fun _ => boxInt 5 (-4) 8) (fun f => if v ∈ (seeded f).support then 1 else 0) ≤ 2⁻¹ ^ 3584 := by
  let g (j k : Fin n) (s : Vec 5 ℤ) : ℝ≥0∞ := if k = j then (if s = v then 1 else 0) else 1
  refine (mean_mono (g := fun f => ∑ j, ∏ k, g j k (f k)) _ fun f _ => ?_).trans ?_
  · split_ifs with h
    · obtain ⟨j, hj⟩ := (mem_seeded f v).1 h
      refine le_trans (le_of_eq (prod_eq_one fun k _ => ?_).symm)
        (single_le_sum (f := fun j => ∏ k, g j k (f k)) (fun _ _ => zero_le) (mem_univ j))
      by_cases hk : k = j
      · simp [g, hk, hj]
      · simp [g, hk]
    · exact zero_le
  · rw [mean_sum]
    refine (sum_le_card_nsmul _ _ (2⁻¹ ^ (256 + 3584)) fun j _ => ?_).trans ?_
    · rw [mean_each_prod (fun _ => boxInt 5 (-4) 8) (g j), prod_eq_single j (fun k _ hk => by
        simp only [g, if_neg hk]; exact mean_const _ 1) (fun h => absurd (mem_univ j) h)]
      simp only [g, if_true]
      unfold mean
      beta_reduce
      rw [tsum_eq_single v (fun s hs => by rw [if_neg hs, mul_zero]), if_pos rfl, mul_one, boxInt_apply]
      split_ifs
      · rw [ENNReal.inv_pow, show 256 + 3584 = 3 * (5 * 256) from rfl, pow_mul (2⁻¹ : ℝ≥0∞)]
        refine pow_le_pow_left' ?_ _
        rw [← ENNReal.inv_pow]
        exact ENNReal.inv_le_inv.2 (by norm_num)
      · exact zero_le
    · have hc : (n : ℝ≥0∞) ≤ 2 ^ 256 := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ≥0∞)).2 hn
      rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_left hc _).trans (le_of_eq ?_)
      rw [pow_add, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]

/-! ## FIPS 204's test -/

/-- The local test that keeps the whole inner box is key-free and reaches the bound of `FipsIsBest`. -/
theorem fips_bound_reached : KeyFree (fipsParty c₀) (localTest (fipsParty c₀) Set.univ) ∧
    passRate (fipsParty c₀) (localTest (fipsParty c₀) Set.univ) = ((1048184 : ℝ≥0∞) / 1048576) ^ 1280 :=
  ⟨localTest_keyFree _ _, (local_attains _ _).trans (fips_ceiling c₀ c₀_ok)⟩

/-- Control: without key-freeness the bound of `FipsIsBest` fails, since the test that always passes lies above it. -/
theorem fips_needs_keyFree : ((1048184 : ℝ≥0∞) / 1048576) ^ 1280 < passRate (fipsParty c₀) fun _ => 1 := by
  rw [passRate, passUnder, mean_const]
  refine pow_lt_one₀ zero_le ?_ (by norm_num)
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

end LowerBounds.Reject.Witness

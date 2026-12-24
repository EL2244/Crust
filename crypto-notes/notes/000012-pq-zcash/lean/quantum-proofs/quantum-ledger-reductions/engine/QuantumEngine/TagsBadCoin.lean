import QuantumEngine.TagFirstFactor
/-! Tags are a bad coin. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
namespace TagCount
theorem esym_le {ι : Type} [DecidableEq ι] (m : ι → ℕ) (s : Finset ι) :
    ∀ R, ∑ t ∈ powersetCard R s, ∏ i ∈ t, m i ≤ (∑ i ∈ s, m i).choose R := by
  have c : ∀ n R k : ℕ, n.choose (R + 1) + k * n.choose R ≤ (k + n).choose (R + 1) := fun n R k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := Nat.choose_le_choose R (Nat.le_add_left n k)
      rw [Nat.add_right_comm, Nat.choose_succ_succ', add_mul]; omega
  induction s using Finset.induction_on with
  | empty => rintro (_ | R) <;> simp [powersetCard_eq_empty.2]
  | insert j s h ih =>
    rintro (_ | R)
    · simp
    have n : ∀ t ∈ powersetCard R s, j ∉ t := fun t ht c => h ((mem_powersetCard.1 ht).1 c)
    rw [powersetCard_succ_insert h, sum_insert h]
    refine le_trans (le_trans (Nat.le_add_right _ _) sum_union_inter.le) (le_trans (add_le_add (ih _)
      ((sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ?_)) (c _ _ _))
    rw [sum_congr rfl fun t ht => prod_insert (n t ht), ← mul_sum]
    exact Nat.mul_le_mul_left _ (ih R)
theorem choose_pow {y : ℝ} (y0 : 0 ≤ y) {R : ℕ} (h : (R + 1) * y ≤ 1) (n : ℕ) : n.choose R * y ^ n ≤ y ^ R := by
  rcases lt_or_ge n R with c | c
  · rw [Nat.choose_eq_zero_of_lt c, Nat.cast_zero, zero_mul]; positivity
  induction n, c using Nat.le_induction with
  | base => simp
  | succ n c ih =>
    have a : (n + 1).choose R ≤ (R + 1) * n.choose R := by
      refine Nat.le_of_mul_le_mul_right ?_ (show 0 < n + 1 - R by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le c
      rw [← Nat.choose_mul_succ_eq, show R + d + 1 - R = d + 1 by omega]
      nlinarith [Nat.zero_le ((R + d).choose R * R * d)]
    have a' : ((n + 1).choose R : ℝ) ≤ (R + 1) * n.choose R := by exact_mod_cast a
    have b := mul_le_mul_of_nonneg_right a' (show 0 ≤ y ^ n * y by positivity)
    have d := mul_le_mul_of_nonneg_right h (show 0 ≤ n.choose R * y ^ n by positivity)
    rw [pow_succ]; linarith
variable {St Ps : Type} [Fintype St] [DecidableEq St] [Fintype Ps] [DecidableEq Ps]
/-- The columns off O, O a point in each stratum. -/
def off (O : St → Ps) : Finset (St × Ps) := univ.filter fun j => j.2 ≠ O j.1
def wt (a : ℕ) (S : Finset (St × Ps)) (O : St → Ps) (T : Finset St) : ℝ :=
  if ∀ i ∈ T, (i, O i) ∈ S then (16 ^ (((off O).filter (· ∈ S)).card + 1 - a))⁻¹ else 0
theorem wt0 (a : ℕ) (S : Finset (St × Ps)) (O : St → Ps) (T : Finset St) : 0 ≤ wt a S O T := by
  unfold wt; split_ifs <;> positivity
variable (hs : 256 ≤ Fintype.card Ps)
include hs
set_option maxHeartbeats 600000 in
theorem plain (R : ℕ) (S : Finset (St × Ps)) {y : ℝ} (hy : y = 16⁻¹ * (1 + 16 / Fintype.card Ps)) :
    ∑ T ∈ powersetCard R univ, ∑ O, wt 1 S O T
      ≤ Fintype.card Ps ^ Fintype.card St / Fintype.card Ps ^ R * (S.card.choose R * y ^ S.card / y ^ R) := by
  have s0 : (0 : ℝ) < Fintype.card Ps := by exact_mod_cast (by omega : 0 < Fintype.card Ps)
  have y0 : 0 < y := by rw [hy]; positivity
  set r : St → Finset Ps := fun i => univ.filter fun o => (i, o) ∈ S with hr
  have eS : S.card = ∑ i, (r i).card := by
    simp only [hr, card_filter]; rw [← Fintype.sum_prod_type (f := fun j => if j ∈ S then 1 else 0)]; simp
  have e : ∀ T O, wt 1 S O T = ∏ i, if O i ∈ r i then 16 * 16⁻¹ ^ (r i).card else if i ∈ T then 0 else (16⁻¹ : ℝ) ^ (r i).card :=
    fun T O => by
    unfold wt; split_ifs with c
    · rw [Nat.add_sub_cancel, ← inv_pow, off, filter_filter, card_filter, Fintype.sum_prod_type, ← prod_pow_eq_pow_sum]
      refine prod_congr rfl fun i _ => ?_
      rw [← card_filter, show (univ.filter fun o => o ≠ O i ∧ (i, o) ∈ S) = (r i).erase (O i) by ext; simp [hr]]
      split_ifs with c1 c2
      · rw [← card_erase_add_one c1, pow_succ]; ring
      · exact absurd (by simpa [hr] using c i c2) c1
      · rw [erase_eq_of_notMem c1]
    · push Not at c
      obtain ⟨i, h1, h2⟩ := c
      exact (prod_eq_zero (mem_univ i) (by rw [if_neg (by simpa [hr] using h2), if_pos h1])).symm
  clear_value r
  have k : ∀ T ∈ powersetCard R univ, ∑ O, wt 1 S O T ≤ Fintype.card Ps ^ Fintype.card St / Fintype.card Ps ^ R
      * (((∏ i ∈ T, (r i).card : ℕ) : ℝ) * y ^ S.card / y ^ R) := fun T hT => by
    simp only [e]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i o =>
      if o ∈ r i then 16 * 16⁻¹ ^ (r i).card else if i ∈ T then 0 else (16⁻¹ : ℝ) ^ (r i).card]
    refine (prod_le_prod₀ (g := fun i => Fintype.card Ps * y ^ (r i).card
      * if i ∈ T then (r i).card / (Fintype.card Ps * y) else 1)
      (fun i _ => sum_nonneg fun o _ => by split_ifs <;> positivity) fun i _ => ?_).trans_eq ?_
    · rw [sum_ite, sum_const, sum_const, filter_univ_mem, nsmul_eq_mul, nsmul_eq_mul]
      have c : ((univ.filter fun o => o ∉ r i).card : ℝ) ≤ Fintype.card Ps := by exact_mod_cast card_le_univ _
      generalize (r i).card = m
      have x0 : (0 : ℝ) < 16⁻¹ ^ m := by positivity
      split_ifs
      · rcases m with _ | m
        · simp
        rw [mul_zero, add_zero, show Fintype.card Ps * y ^ (m + 1) * ((m + 1 : ℕ) / (Fintype.card Ps * y))
          = (m + 1 : ℕ) * y ^ m by field_simp; ring, show (16 : ℝ) * 16⁻¹ ^ (m + 1) = 16⁻¹ ^ m by ring]
        gcongr
        rw [hy]; exact le_mul_of_one_le_right (by norm_num) (le_add_of_nonneg_right (by positivity))
      · have b := mul_le_mul_of_nonneg_left (one_add_mul_le_pow (a := (16 / Fintype.card Ps : ℝ))
          (le_trans (by norm_num) (div_pos (by norm_num) s0).le) m) (mul_pos s0 x0).le
        rw [show Fintype.card Ps * 16⁻¹ ^ m * (1 + m * (16 / Fintype.card Ps : ℝ))
          = Fintype.card Ps * 16⁻¹ ^ m + m * (16 * 16⁻¹ ^ m) by field_simp] at b
        rw [hy, mul_pow]
        linarith [mul_le_mul_of_nonneg_right c x0.le]
    · rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, ← eS, ← prod_filter, filter_univ_mem,
        prod_div_distrib, prod_const, (mem_powersetCard.1 hT).2, card_univ, mul_pow, Nat.cast_prod]
      ring
  refine (sum_le_sum k).trans ?_
  rw [← mul_sum, ← sum_div, ← sum_mul, ← Nat.cast_sum, eS]
  gcongr
  exact esym_le _ _ _
/-- The second factor. -/
theorem second {a R : ℕ} (ha : a = 1 ∨ a = 2) (hR : R + a ≤ 15) (S : Finset (St × Ps)) :
    ∑ T ∈ powersetCard R univ, ∑ O, wt a S O T
      ≤ Fintype.card Ps ^ Fintype.card St / Fintype.card Ps ^ R * (R + a - 1).choose R := by
  have s0 : (256 : ℝ) ≤ Fintype.card Ps := by exact_mod_cast hs
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 16⁻¹ * (1 + 16 / Fintype.card Ps) := ⟨_, rfl⟩
  have y0 : 0 < y := by rw [hy]; positivity
  have y1 : ∀ k : ℕ, k + 1 ≤ 15 → (k + 1) * y ≤ 1 := fun k hk => by
    have : (16 : ℝ) / Fintype.card Ps ≤ 16 / 256 := by gcongr
    have k1 : (k + 1 : ℝ) ≤ 15 := by exact_mod_cast hk
    linarith [mul_le_mul_of_nonneg_right k1 y0.le]
  have one : ∑ T ∈ powersetCard R univ, ∑ O, wt 1 S O T ≤ Fintype.card Ps ^ Fintype.card St / Fintype.card Ps ^ R * 1 :=
    (plain hs R S hy).trans (mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2
      (choose_pow y0.le (y1 R (by omega)) _)) (by positivity))
  rcases ha with rfl | rfl
  · simpa using one
  rw [show R + 2 - 1 = R + 1 from rfl, Nat.choose_succ_self_right]
  have gr : ∀ T ∈ powersetCard R (univ : Finset St), ∀ O : St → Ps, (T.image fun i => (i, O i)).card = R := fun T hT O => by
    rw [card_image_of_injective _ fun _ _ e => congrArg Prod.fst e, (mem_powersetCard.1 hT).2]
  rcases le_or_gt S.card R with c | c
  · refine le_trans (le_of_eq (sum_congr rfl fun T hT => sum_congr rfl fun O _ => ?_)) (one.trans
      (mul_le_mul_of_nonneg_left (by simp) (by positivity)))
    unfold wt; split_ifs with d
    · have := eq_of_subset_of_card_le (image_subset_iff.2 d) (c.trans (gr T hT O).ge)
      rw [filter_eq_empty_iff.2 fun j hj m => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 (this ▸ m); simp [off] at hj]; rfl
    · rfl
  have k : ∀ T ∈ powersetCard R (univ : Finset St), ∀ O, wt 2 S O T ≤ ∑ e ∈ S, wt 1 (S.erase e) O T := fun T hT O => by
    by_cases d : ∀ i ∈ T, (i, O i) ∈ S
    swap; · rw [wt, if_neg d]; exact sum_nonneg fun _ _ => wt0 _ _ _ _
    obtain ⟨e, m, n, l⟩ : ∃ e ∈ S, (∀ i ∈ T, (i, O i) ≠ e) ∧
        (((off O).filter (· ∈ S)).erase e).card = ((off O).filter (· ∈ S)).card - 1 := by
      rcases ((off O).filter (· ∈ S)).eq_empty_or_nonempty with z | ⟨e, he⟩
      · obtain ⟨e, m, n⟩ := exists_mem_notMem_of_card_lt_card ((gr T hT O).trans_lt c)
        exact ⟨e, m, fun i hi q => n (mem_image.2 ⟨i, hi, q⟩), by rw [z]; rfl⟩
      · exact ⟨e, (mem_filter.1 he).2, fun i _ q => by simp [← q, off] at he, card_erase_of_mem he⟩
    refine le_trans (le_of_eq ?_) (single_le_sum (fun e _ => wt0 1 (S.erase e) O T) m)
    rw [wt, wt, if_pos d, if_pos fun i hi => mem_erase.2 ⟨n i hi, d i hi⟩,
      show (off O).filter (· ∈ S.erase e) = ((off O).filter (· ∈ S)).erase e by ext; simp; tauto, l]; rfl
  refine (sum_le_sum fun T hT => (sum_le_sum fun O _ => k T hT O).trans_eq sum_comm).trans (sum_comm.trans_le
    ((sum_le_sum fun e _ => plain hs R (S.erase e) hy).trans ?_))
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by omega⟩
  rw [sum_congr rfl fun e he => by rw [card_erase_of_mem he, hn, Nat.add_sub_cancel], sum_const, hn, nsmul_eq_mul,
    mul_left_comm, ← mul_div_assoc, ← mul_assoc ((n + 1 : ℕ) : ℝ), ← Nat.cast_mul, Nat.add_one_mul_choose_eq]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).2 (le_of_mul_le_mul_right ?_ y0)) (by positivity)
  have := mul_le_mul_of_nonneg_left (choose_pow y0.le (y1 (R + 1) hR) (n + 1)) (Nat.cast_nonneg (R + 1))
  rw [pow_succ, pow_succ] at this
  rw [Nat.cast_mul]; linarith
omit hs
variable {A Val : Type} [Fintype A] [Fintype Val] [DecidableEq Val] [Nonempty Val] (Y : St × Ps → Val)
/-- N_O M_R. -/
def hit (a : ℕ) (O : St → Ps) (T : Finset St) : Sp A (St × Ps) Val →ₗ[ℂ] Sp A (St × Ps) Val :=
  few a (off O) * pj fun b => ∀ i ∈ T, b.2 (i, O i) = Y (i, O i)
/-- A contraction that is diagonal in the cells. -/
def Keeps (X : Sp A (St × Ps) Val →ₗ[ℂ] Sp A (St × Ps) Val) : Prop :=
  (∀ x, ‖X x‖ ^ 2 ≤ ‖x‖ ^ 2) ∧ ∀ f : (St × Ps → Val) → ℂ, Commute (dg fun b => f b.2) X
variable {a R : ℕ} (ha : a = 1 ∨ a = 2) (hl : Fintype.card (St × Ps) * 2 ^ 16 ≤ Fintype.card Val)
include ha hl
theorem term (O : St → Ps) (T : Finset St) {X : Sp A (St × Ps) Val →ₗ[ℂ] Sp A (St × Ps) Val} (hX : Keeps X)
    (ψ : Sp A (St × Ps) Val) : ‖hit Y a O T (X ψ)‖ ^ 2 ≤ 1.003 * Q (fun g => wt a (univ.filter fun j => g j = Y j) O T) ψ := by
  have v0 : (0 : ℝ) < Fintype.card Val := by exact_mod_cast Fintype.card_pos
  set w : (St × Ps → Val) → ℝ := fun g => 16 ^ (((off O).filter fun j => g j = Y j).card + 1 - a) with hw
  have f := adj_bound (T := rt w * few a (off O)) (by norm_num) fun x : Sp A (St × Ps) Val =>
    (rt_norm (fun g => by positivity) _).trans_le (first Y (inv_mul_cancel₀ v0.ne').ge ha (off O) (by
      rw [← div_eq_mul_inv, div_le_div_iff₀ v0 (by positivity), one_mul]
      exact_mod_cast (Nat.mul_le_mul_right _ (card_le_univ _)).trans hl) x)
  rw [adj_mul, sym_adj (few_proj _ _).sym, rt, sym_adj (dg_sym fun b => Complex.conj_ofReal _)] at f
  have c := LinearMap.congr_fun (hX.2 fun g => ((√(wt a (univ.filter fun j => g j = Y j) O T) : ℝ) : ℂ)).eq ψ
  rw [← rt_norm fun g => wt0 _ _ _ _]
  refine le_trans (le_of_eq ?_) ((f _).trans (mul_le_mul_of_nonneg_left (hX.1 _) (by norm_num)))
  rw [rt, ← Module.End.mul_apply X, ← c, hit]
  simp only [Module.End.mul_apply]
  congr 3
  ext b
  simp only [pj_ap, dg_ap, wt, hw, mem_filter, mem_univ, true_and, ← mul_assoc]
  split_ifs
  · rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), mul_inv_cancel₀ (by positivity)]; simp
  · simp
include hs
/-- The tag bound, for any law π of the coins under which each pair (O, R) has chance at most c. -/
theorem tags (hR : R + a ≤ 15) {Co : Type} (s : Finset Co) (π : Co → ℝ) (π0 : ∀ ρ, 0 ≤ π ρ) (O : Co → St → Ps)
    (T : Co → Finset St) (hT : ∀ ρ ∈ s, (T ρ).card = R) {c : ℝ} (hc : ∀ o t, ∑ ρ ∈ s with (T ρ, O ρ) = (t, o), π ρ ≤ c)
    {X : Co → Sp A (St × Ps) Val →ₗ[ℂ] Sp A (St × Ps) Val} (hX : ∀ ρ ∈ s, Keeps (X ρ)) (ψ : Sp A (St × Ps) Val) :
    ∑ ρ ∈ s, π ρ * ‖hit Y a (O ρ) (T ρ) (X ρ ψ)‖ ^ 2
      ≤ 1.003 * (R + a - 1).choose R * (c * Fintype.card Ps ^ Fintype.card St / Fintype.card Ps ^ R) * ‖ψ‖ ^ 2 := by
  have : Nonempty Ps := Fintype.card_pos_iff.1 (by omega)
  have c0 : 0 ≤ c := (sum_nonneg fun ρ _ => π0 ρ).trans (hc (Classical.arbitrary _) ∅)
  refine (sum_le_sum fun ρ h => mul_le_mul_of_nonneg_left (term Y ha hl _ _ (hX ρ h) ψ) (π0 ρ)).trans ?_
  simp only [Q, mul_sum]
  rw [sum_comm, reg_norm, mul_sum]
  refine sum_le_sum fun b _ => ?_
  simp only [mul_left_comm (π _) 1.003, ← mul_assoc (π _), ← mul_sum, ← sum_mul]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans_eq (mul_assoc _ _ _).symm)
    (sq_nonneg _)
  have k := mul_le_mul_of_nonneg_left (second hs ha hR (univ.filter fun j => b.2 j = Y j)) c0
  refine le_trans ?_ (k.trans_eq (by ring))
  rw [← sum_product', mul_sum, ← sum_fiberwise_of_maps_to (s := s) (g := fun ρ => (T ρ, O ρ)) (t := powersetCard R univ ×ˢ univ)
    fun ρ h => by simp [hT ρ h]]
  refine sum_le_sum fun x _ => le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hc x.2 x.1) (wt0 _ _ _ _))
  rw [sum_mul]
  exact sum_congr rfl fun ρ h => by rw [← show (T ρ, O ρ) = x from (mem_filter.1 h).2]
/-- |S° X P̄|² ≤ e.  The outer register is C_z; the image of P̄ holds the vectors that are ψ on ok and 0 elsewhere;
Derive succeeds on s. -/
theorem tags_cell (hR : R + a ≤ 15) {Co : Type} [Fintype Co] (ok s : Finset Co) (O : Co → St → Ps) (T : Co → Finset St)
    (hT : ∀ ρ ∈ s, (T ρ).card = R) {c : ℝ} (hc : ∀ o t, (((ok ∩ s).filter fun ρ => (T ρ, O ρ) = (t, o)).card : ℝ) ≤ c * ok.card)
    {X : Co → Sp A (St × Ps) Val →ₗ[ℂ] Sp A (St × Ps) Val} (hX : ∀ ρ, Keeps (X ρ)) (ψ : Sp A (St × Ps) Val)
    (y : Reg Co (Sp A (St × Ps) Val)) (hy : ∀ ρ, y ρ = if ρ ∈ ok then ψ else 0) :
    ‖blk (fun ρ => if ρ ∈ s then hit Y a (O ρ) (T ρ) else 0) (blk X y)‖ ^ 2
      ≤ 1.003 * (R + a - 1).choose R * (c * Fintype.card Ps ^ Fintype.card St / Fintype.card Ps ^ R) * ‖y‖ ^ 2 := by
  have k := tags hs Y ha hl hR (ok ∩ s) (fun _ => 1) (fun _ => one_pos.le) O T (fun ρ h => hT ρ (mem_inter.1 h).2)
    (c := c * ok.card) (fun o t => by simpa using hc o t) (fun ρ _ => hX ρ) ψ
  have n : ‖y‖ ^ 2 = ok.card * ‖ψ‖ ^ 2 := by
    rw [reg_norm, ← nsmul_eq_mul, ← sum_const, ← sum_subset (subset_univ ok) fun ρ _ h => by simp [hy, h]]
    exact sum_congr rfl fun ρ h => by rw [hy, if_pos h]
  rw [n, reg_norm, ← sum_subset (subset_univ (ok ∩ s)) fun ρ _ h => by
    rw [blk_ap, blk_ap, hy]; split_ifs with c1 c2; exacts [absurd (mem_inter.2 ⟨c2, c1⟩) h, by simp, by simp, by simp]]
  refine le_trans (le_of_eq (sum_congr rfl fun ρ h => ?_)) (k.trans_eq (by ring))
  rw [blk_ap, blk_ap, hy, if_pos (mem_inter.1 h).1, if_pos (mem_inter.1 h).2, one_mul]
end TagCount
/-- The test-vector bound for D = D₁ + D₂ under Π, from bounds frame by frame. -/
theorem bad_two {T : Type} [Fintype T] (f : Frames T E) {Pi Pb D1 D2 : E →ₗ[ℂ] E} (hPi : Proj Pi) (hPb : Proj Pb)
    (h1 : Proj D1) (h2 : Proj D2) (o : D1 * D2 = 0) (c : (D1 + D2) * Pi = D1 + D2) {τ ε e : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε + e)
    (b1 : ∀ t x, ‖D1 (f.A t (Pb x))‖ ^ 2 ≤ ε * ‖x‖ ^ 2) (b2 : ∀ t x, ‖D2 (f.A t (Pb x))‖ ^ 2 ≤ e * ‖x‖ ^ 2) :
    D1 + D2 ≼ ((1 + (ε + e) / τ : ℝ) : ℂ) • f.filt Pi Pb τ := fun φ => by
  have o' : D2 * D1 = 0 := by simpa [adj_mul, sym_adj h1.sym, sym_adj h2.sym] using congrArg LinearMap.adjoint o
  have hD : Proj (D1 + D2) := ⟨h1.sym.add h2.sym, by simp [mul_add, add_mul, o, o', h1.idem, h2.idem]⟩
  have b : ∀ t x, ‖((D1 + D2) * fr (f.A t) Pb) x‖ ^ 2 ≤ (ε + e) * ‖x‖ ^ 2 := fun t x => by
    rw [Module.End.mul_apply, ← hD.ev_eq, ev_add, h1.ev_eq, h2.ev_eq, add_mul, ← (f.uni t).adj.norm x]
    exact add_le_add (b1 t _) (b2 t _)
  generalize D1 + D2 = D at *
  generalize ε + e = η at *
  have c' : Pi * D = D := by simpa [adj_mul, sym_adj hPi.sym, sym_adj hD.sym] using congrArg LinearMap.adjoint c
  have s : ∀ y, ‖((f.S Pi Pb)† ∘ₗ D) y‖ ^ 2 ≤ η * ‖y‖ ^ 2 := fun y => by
    rw [comp_apply, f.adjS_norm hPi hPb, ← Module.End.mul_apply Pi, c', ← one_mul (η * _), ← f.sum, sum_mul]
    refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (f.pos t).le
    have := adj_bound hε (b t) y
    rwa [adj_mul, sym_adj hD.sym, sym_adj (fr_proj (f.uni t) hPb).sym] at this
  obtain ⟨ξ, e⟩ := ridge_attain hτ (f.S Pi Pb) (Pi φ)
  have s' := adj_bound hε s ξ
  rw [adjoint_comp, adjoint_adjoint, sym_adj hD.sym, comp_apply] at s'
  rw [ev_smul, f.ev_filt hPi hPb hτ, e, hD.ev_eq, show D φ = D (Pi φ - f.S Pi Pb ξ) + D (f.S Pi Pb ξ) by
    rw [← map_add, sub_add_cancel, ← Module.End.mul_apply, c], nadd]
  have l := hD.le (Pi φ - f.S Pi Pb ξ)
  rcases hε.eq_or_lt with rfl | η0
  · rw [zero_mul, sq_nonpos_iff, norm_eq_zero] at s'
    have := mul_nonneg hτ.le (sq_nonneg ‖ξ‖)
    simp only [s', inner_zero_right, Complex.zero_re, norm_zero, zero_div]; linarith
  have r := two_re (D (Pi φ - f.S Pi Pb ξ)) (D (f.S Pi Pb ξ)) (div_pos hτ η0)
  have r1 := mul_le_mul_of_nonneg_left s' (div_pos hτ η0).le
  have r2 := mul_le_mul_of_nonneg_left l (div_pos η0 hτ).le
  rw [← mul_assoc, div_mul_cancel₀ _ η0.ne'] at r1
  rw [div_div_eq_mul_div, mul_div_assoc, mul_comm _ (η / τ)] at r
  rw [add_mul, mul_add (η / τ), ← mul_assoc, div_mul_cancel₀ _ hτ.ne']
  linarith

end QueryEngine

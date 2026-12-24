import Glaze.BlockKeys.Proof.Bound
/-! # Replicated pieces, and the value at 3 of 5 -/
noncomputable section
namespace Glaze.BlockKeys.Proof
open Finset Matrix LowerBounds.FewVectors
variable {N T : ℕ} {cut : Fin N → Fin 2}

variable (cut) in
/-- The products of the piece of `U`. -/
def product (b : Fin 2) (U : Finset (Fin N)) (J : Sets N (T - 1)) : ℝ :=
  if side cut J.1 b ⊆ U then ((#(side cut univ b) - #(side cut J.1 b)).choose (#U - #(side cut J.1 b)) : ℝ)⁻¹ else 0
theorem side_sub (S : Finset (Fin N)) (b) : side cut S b ⊆ side cut univ b := filter_subset_filter _ (subset_univ _)
theorem product_zero {U : Finset (Fin N)} {i} (h : i ∉ U) {J : Sets N (T - 1)} (hJ : i ∈ J.1) : product cut (cut i) U J = 0 := if_neg fun s => h (s (mem_filter.2 ⟨hJ, rfl⟩))
theorem target_eq (S : Sets N T) {i} (hi : i ∈ S.1) : target cut S i =
    ∑ U ∈ powersetCard (#(side cut S.1 (cut i)) - 1) (side cut univ (cut i)) with i ∉ U, (#(side cut S.1 (cut i) \ U) : ℝ)⁻¹ • product cut (cut i) U := funext fun J => by
  have pos : 0 < #(side cut S.1 (cut i)) := card_pos.2 ⟨i, mem_filter.2 ⟨hi, rfl⟩⟩
  rw [Finset.sum_apply, ← one_mul (target ..)]
  refine (pin S J hi (q := fun j => ∑ U ∈ powersetCard (#(side cut S.1 (cut i)) - 1) (side cut univ (cut i)) with j ∉ U, (#(side cut S.1 (cut i) \ U) : ℝ)⁻¹ * product cut (cut i) U J)
    (fun j hj a => sum_eq_zero fun U hU => by rw [← (mem_filter.1 hj).2, product_zero (mem_filter.1 hU).2 a, mul_zero]) (fun j hj a => ?_) ?_).symm
  · obtain ⟨c, d⟩ := mem_sdiff.1 hj
    have fix {A : Finset (Fin N)} (x : i ∈ A ↔ j ∈ A) : A.map (Equiv.swap i j).toEmbedding = A := ext fun l => by
      rw [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]; split_ifs with p q
      exacts [by rw [p, x], by rw [q, x], Iff.rfl]
    have f₁ := fix (A := side cut S.1 (cut i)) (iff_of_true (mem_filter.2 ⟨hi, rfl⟩) c)
    have f₂ := fix (iff_of_true (side_sub _ _ (mem_filter.2 ⟨hi, rfl⟩)) (side_sub _ _ c))
    have f₃ := fix (A := side cut J.1 (cut i)) (iff_of_false (fun x => a (mem_filter.1 x).1) fun x => d (mem_filter.1 x).1)
    refine sum_equiv (Equiv.swap i j).finsetCongr (fun U => ?_) fun U _ => ?_
    · simp only [mem_filter, mem_powersetCard, Equiv.finsetCongr_apply, card_map, mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_left]
      rw [← map_subset_map (f := (Equiv.swap i j).toEmbedding), f₂]
    · simp only [Equiv.finsetCongr_apply, product, card_map]
      rw [← card_map (Equiv.swap i j).toEmbedding (s := _ \ U), map_sdiff, f₁]
      exact congrArg _ (if_congr (by rw [← map_subset_map (f := (Equiv.swap i j).toEmbedding), f₃]) rfl rfl)
  · simp only [sum_filter]
    rw [sum_comm, sum_congr rfl (g := fun U => product cut (cut i) U J) fun U hU => ?_]
    · simp only [product]
      rw [← sum_filter, sum_congr rfl fun U hU => by rw [(mem_powersetCard.1 (mem_filter.1 hU).1).2], sum_const, nsmul_eq_mul]
      split_ifs with lt
      · have := card_le_card (side_sub (cut := cut) S.1 (cut i))
        rw [card_filter_powersetCard_subset _ _ _ (side_sub ..) (by omega), mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne')]
      · rw [filter_eq_empty_iff.2 fun U hU s => by have := (card_le_card s).trans_eq (mem_powersetCard.1 hU).2; omega]; simp
    · obtain ⟨l, a, b⟩ := exists_mem_notMem_of_card_lt_card (s := U) (t := side cut S.1 (cut i)) (by rw [(mem_powersetCard.1 hU).2]; omega)
      rw [← sum_filter, ← sdiff_eq_filter, sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (card_ne_zero_of_mem (mem_sdiff.2 ⟨a, b⟩))), one_mul]
theorem approached : Approached := fun N T cut ε h₁ h₂ e0 e1 => by
  obtain ⟨Γ, ⟨p, d, -⟩, r⟩ := (least_mem (cut := cut) h₁ h₂).1
  have F0 := values_nonneg h₁ h₂ _ (least_mem (cut := cut) h₁ h₂).1
  have n : 0 < 1 - ε := by linarith
  have pd : ((1 - ε) • Γ + ε • (1 : Matrix _ _ ℝ)).PosDef := .posSemidef_add (p.smul n.le) (PosDef.one.smul e0)
  obtain ⟨y, s, held, part, two, hid, under⟩ := build (cut := cut) h₁ h₂ pd.posSemidef (fun J => by simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul]; nlinarith [d J])
    (F := least T cut / (1 - ε)) (fun S i hi => (reads_iff pd.posSemidef (div_nonneg F0 n.le) _).2 fun x => ((reads_iff p F0 _).1 (r S i hi) x).trans (by
      have : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _
      rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_add, ← mul_assoc, div_mul_cancel₀ _ n.ne']
      exact le_add_of_nonneg_right (by positivity)))
    (fun i => {f | ∃ U ⊆ side cut univ (cut i), i ∉ U ∧ product cut (cut i) U = f})
    (by rintro i _ ⟨U, -, h, rfl⟩; exact ⟨mulVec_surjective_iff_isUnit.2 pd.isUnit _, fun J => product_zero h⟩)
    fun S i hi => target_eq S hi ▸ Submodule.sum_mem _ fun U hU => Submodule.smul_mem _ _ (Submodule.subset_span ⟨U, (mem_powersetCard.1 (mem_filter.1 hU).1).1, (mem_filter.1 hU).2, rfl⟩)
  refine ⟨s, fun b U => y (product cut b U), ⟨fun i => (held i).trans (congrArg _ (Set.ext fun v => ?_)), fun S i hi => ?_⟩, two, hid, under⟩
  · exact ⟨fun ⟨_, ⟨U, a, b, e⟩, f⟩ => ⟨U, a, b, (congrArg y e).trans f⟩, fun ⟨U, a, b, e⟩ => ⟨_, ⟨U, a, b, rfl⟩, e⟩⟩
  · rw [part, target_eq S hi, map_sum]; simp only [map_smul]

/-! ## 3 of 5 -/
/-- A table in units of `10⁻⁵`, with one column for each pair of parties. -/
def table (A : List (List ℤ)) (r : Fin 10) (J : Sets 5 (3 - 1)) : ℚ := (A.getD r []).getD (∑ i ∈ J.1, ![0, 1, 2, 4, 7] i - 1) 0 / 10 ^ 5
def row (J : Sets 5 (3 - 1)) : Fin 10 := let k := ∑ i ∈ J.1, ![0, 1, 2, 4, 7] i; Fin.ofNat 10 (if k = 11 then 9 else k - 1)
def small : Fin 5 → Fin 2 := ![0, 0, 1, 1, 1]
def aim (S : Sets 5 3) (i : Fin 5) (J : Sets 5 (3 - 1)) : ℚ := if #(side small J.1 (small i)) < #(side small S.1 (small i)) ∧ i ∉ J.1 then (#(side small S.1 (small i) \ J.1) : ℚ)⁻¹ else 0
theorem aim_eq (S i J) : target small S i J = aim S i J := by rw [target, aim]; split_ifs <;> simp
def R : List (List ℤ) := [[97609, 8576, 8576, 8576, 8576, -3144, 8576, 8576, -3144, 0, -3144],
  [8576, 79699, 36886, 29871, -12942, 6735, 29871, -12942, 6735, 0, 1464],
  [8576, 36886, 79699, -12942, 29871, 6735, -12942, 29871, 6735, 0, 1464],
  [8576, 29871, -12942, 79699, 36886, 6735, 29871, -12942, 1464, 0, 6735],
  [8576, -12942, 29871, 36886, 79699, 6735, -12942, 29871, 1464, 0, 6735],
  [-3144, 6735, 6735, 6735, 6735, 94604, 1464, 1464, 20652, 0, 20652],
  [8576, 29871, -12942, 29871, -12942, 1464, 79699, 36886, 6735, 0, 6735],
  [8576, -12942, 29871, -12942, 29871, 1464, 36886, 79699, 6735, 0, 6735],
  [-3144, 6735, 6735, 1464, 1464, 20652, 6735, 6735, 94604, 0, 20652],
  [-3144, 1464, 1464, 6735, 6735, 20652, 6735, 6735, 20652, 0, 94604]]
def W : List (List ℤ) := [[106218, -6439, -6439, -6439, -6439, 3873, -6439, -6439, 3873, 0, 3873],
  [-6439, 58395, 32442, 7841, -18112, -5126, 7841, -18112, -5126, 0, 2080],
  [-6439, 32442, 58395, -18112, 7841, -5126, -18112, 7841, -5126, 0, 2080],
  [-6439, 7841, -18112, 58395, 32442, -5126, 7841, -18112, 2080, 0, -5126],
  [-6439, -18112, 7841, 32442, 58395, -5126, -18112, 7841, 2080, 0, -5126],
  [3873, -5126, -5126, -5126, -5126, 116049, 2080, 2080, -20203, 0, -20203],
  [-6439, 7841, -18112, 7841, -18112, 2080, 58395, 32442, -5126, 0, -5126],
  [-6439, -18112, 7841, -18112, 7841, 2080, 32442, 58395, -5126, 0, -5126],
  [3873, -5126, -5126, 2080, 2080, -20203, -5126, -5126, 116049, 0, -20203],
  [3873, 2080, 2080, -5126, -5126, -20203, -5126, -5126, -20203, 0, 116049]]
def Y : List (List ℤ) := [[115743, -11681, -11681, -11681, -11681, 8094, -11681, -11681, 8094, 0, 8094],
  [-11681, 53390, 33187, 1764, -18439, -9925, 1764, -18439, -9925, 0, 7178],
  [-11681, 33187, 53390, -18439, 1764, -9925, -18439, 1764, -9925, 0, 7178],
  [-11681, 1764, -18439, 53390, 33187, -9925, 1764, -18439, 7178, 0, -9925],
  [-11681, -18439, 1764, 33187, 53390, -9925, -18439, 1764, 7178, 0, -9925],
  [8094, -9925, -9925, -9925, -9925, 144103, 7178, 7178, -42553, 0, -42553],
  [-11681, 1764, -18439, 1764, -18439, 7178, 53390, 33187, -9925, 0, -9925],
  [-11681, -18439, 1764, -18439, 1764, 7178, 33187, 53390, -9925, 0, -9925],
  [8094, -9925, -9925, 7178, 7178, -42553, -9925, -9925, 144103, 0, -42553],
  [8094, 7178, 7178, -9925, -9925, -42553, -9925, -9925, -42553, 0, 144103]]
def Q : List (List ℤ) := [[365, 33, 33, 33, 33, -39, 33, 33, -39, 0, -39],
  [33, 15352, -14813, -7455, 7477, 5, -7455, 7477, 5, 0, 40],
  [33, -14813, 15352, 7477, -7455, 5, 7477, -7455, 5, 0, 40],
  [33, -7455, 7477, 15352, -14813, 5, -7455, 7477, 40, 0, 5],
  [33, 7477, -7455, -14813, 15352, 5, 7477, -7455, 40, 0, 5],
  [-39, 5, 5, 5, 5, 211, 40, 40, -37, 0, -37],
  [33, -7455, 7477, -7455, 7477, 40, 15352, -14813, 5, 0, 5],
  [33, 7477, -7455, 7477, -7455, 40, -14813, 15352, 5, 0, 5],
  [-39, 5, 5, 40, 40, -37, 5, 5, 211, 0, -37],
  [-39, 40, 40, 5, 5, -37, 5, 5, -37, 0, 211]]
def via (A : List (List ℤ)) (S : Sets 5 3) (i : Fin 5) (r : Fin 10) : ℚ := ∑ J, table A r J * aim S i J
theorem upper_check : (∀ J, ∑ r, table R r J * table R r J + 1 / 10 ^ 4 ≤ 1) ∧
    ∀ S : Sets 5 3, ∀ i ∈ S.1, ∑ r, via W S i r ^ 2 + ∑ J, (aim S i J - ∑ r, via W S i r * table R r J) ^ 2 * 10 ^ 4 ≤ 1.771 := by decide +kernel
def mass (S : Sets 5 3) (i : Fin 5) : ℚ := (![![0, 1863, 6151, 0], ![0, 0, 2978, 5391]] (small i) (Fin.ofNat 4 #(side small S.1 (small i))) : ℕ) / 99993
def cover (J J' : Sets 5 (3 - 1)) : ℚ := ∑ S : Sets 5 3, ∑ i ∈ S.1, mass S i * (via Y S i (row J) * via Y S i (row J')) + ∑ r, table Q r J * table Q r J'
theorem lower_check : ∑ S : Sets 5 3, ∑ i ∈ S.1, mass S i = 1 ∧
    1.769 ≤ ∑ S : Sets 5 3, ∑ i ∈ S.1, mass S i * (2 * ∑ J, via Y S i (row J) * aim S i J) - ∑ J, ∑ J', |cover J J'| := by decide +kernel
theorem upper : least 3 small ≤ 1.771 := by
  let A : Matrix (Fin 10) (Sets 5 (3 - 1)) ℝ := fun r J => table R r J
  have p : (Aᵀ * A + (1 / 10 ^ 4 : ℝ) • (1 : Matrix _ _ ℝ)).PosSemidef := (posSemidef_conjTranspose_mul_self A).add (PosSemidef.one.smul (by norm_num))
  obtain ⟨s, two, hid, under⟩ := sharing_of (cut := small) (by norm_num) (by norm_num) p (F := 1.771) (fun J => by
    have := (Rat.cast_le (K := ℝ)).2 (upper_check.1 J)
    push_cast at this
    rw [Matrix.add_apply, mul_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]; exact this) fun S i hi => (reads_iff p (by norm_num) _).2 fun y => by
      have c := (Rat.cast_le (K := ℝ)).2 (upper_check.2 S i hi)
      push_cast at c
      have e : target small S i ⬝ᵥ y = ∑ x : Fin 10 ⊕ Sets 5 (3 - 1), Sum.elim (fun r => (via W S i r : ℝ)) (fun J => (aim S i J - ∑ r, via W S i r * table R r J) * 100) x *
          Sum.elim (A *ᵥ y) (fun J => y J / 100) x := by
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, dotProduct, mulVec, aim_eq, A, mul_sum]
        rw [sum_comm, ← sum_add_distrib]
        exact sum_congr rfl fun J _ => by simp only [← mul_assoc, ← sum_mul]; push_cast; ring
      have f : y ⬝ᵥ (Aᵀ * A + (1 / 10 ^ 4 : ℝ) • (1 : Matrix _ _ ℝ)) *ᵥ y = ∑ x : Fin 10 ⊕ Sets 5 (3 - 1), Sum.elim (A *ᵥ y) (fun J => y J / 100) x ^ 2 := by
        rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, smul_mulVec, one_mulVec, Fintype.sum_sum_type]
        exact congrArg₂ _ (sum_congr rfl fun _ _ => (sq _).symm) (sum_congr rfl fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inr]; ring)
      rw [e, f]
      refine (sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul_of_nonneg_right (le_of_eq_of_le ?_ c) (sum_nonneg fun _ _ => sq_nonneg _))
      rw [Fintype.sum_sum_type]
      exact congrArg₂ _ rfl (sum_congr rfl fun _ _ => by simp only [Sum.elim_inr]; push_cast; ring)
  have := bound 5 3 small _ s _ (by norm_num) (by norm_num) two under
  nlinarith [one_le_pow₀ (n := 2) hid, values_nonneg (by norm_num) (by norm_num) _ (least_mem (T := 3) (cut := small) (by norm_num) (by norm_num)).1]
theorem lower : 1.769 ≤ least 3 small := by
  obtain ⟨Γ, ⟨p, d, -⟩, r⟩ := (least_mem (T := 3) (cut := small) (by norm_num) (by norm_num)).1
  generalize least 3 small = F at r
  obtain ⟨one, c⟩ := lower_check
  have c := (Rat.cast_le (K := ℝ)).2 c; have one := congrArg (Rat.cast (K := ℝ)) one
  push_cast at c one
  have form (y : Sets 5 (3 - 1) → ℝ) : y ⬝ᵥ Γ *ᵥ y = ∑ J, ∑ J', Γ J J' * (y J * y J') := by
    simp only [dotProduct, mulVec, mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have each (S : Sets 5 3) (i) (hi : i ∈ S.1) : 2 * ∑ J, (via Y S i (row J) : ℝ) * aim S i J ≤ F + ∑ J, ∑ J', Γ J J' * (via Y S i (row J) * via Y S i (row J')) := by
    obtain ⟨x, e, le⟩ := r S i hi
    have q := p.dotProduct_mulVec_nonneg ((fun J => (via Y S i (row J) : ℝ)) - x)
    have s : x ⬝ᵥ Γ *ᵥ (fun J => (via Y S i (row J) : ℝ)) = (fun J => (via Y S i (row J) : ℝ)) ⬝ᵥ target small S i := by
      rw [dotProduct_mulVec, ← mulVec_transpose, show Γᵀ = Γ from p.1, e, dotProduct_comm]
    rw [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, s, e, form] at q
    simp only [dotProduct, aim_eq] at q le
    linarith
  have rest : 0 ≤ ∑ r, ∑ J, ∑ J', Γ J J' * (table Q r J * table Q r J') := sum_nonneg fun r _ => (p.dotProduct_mulVec_nonneg fun J => (table Q r J : ℝ)).trans_eq (form _)
  have all : ∑ S : Sets 5 3, ∑ i ∈ S.1, (mass S i : ℝ) * ∑ J, ∑ J', Γ J J' * (via Y S i (row J) * via Y S i (row J')) + ∑ r, ∑ J, ∑ J', Γ J J' * (table Q r J * table Q r J') =
      ∑ J, ∑ J', Γ J J' * cover J J' := by
    simp only [cover]; push_cast
    simp only [mul_add, sum_add_distrib, mul_sum]
    refine congrArg₂ _ ?_ (sum_comm.trans (sum_congr rfl fun _ _ => sum_comm))
    refine ((sum_congr rfl fun _ _ => sum_comm).trans sum_comm).trans (sum_congr rfl fun J _ => ((sum_congr rfl fun _ _ => sum_comm).trans sum_comm).trans ?_)
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have top : ∑ J, ∑ J', Γ J J' * cover J J' ≤ ∑ J, ∑ J', |(cover J J' : ℝ)| := sum_le_sum fun J _ => sum_le_sum fun J' _ =>
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (entry_le p d J J'))
  have sum := sum_le_sum (s := univ) fun S _ => sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (each S i hi) (Rat.cast_nonneg.2 (show 0 ≤ mass S i by rw [mass]; positivity))
  simp only [mul_add, sum_add_distrib, ← sum_mul, one] at sum
  linarith
theorem threeOfFive : ThreeOfFive := ⟨lower, upper⟩

end Glaze.BlockKeys.Proof

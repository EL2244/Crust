import LowerBounds.Epochs.Statement
import LowerBounds.Looks.Witness.Attained
/-! # The numbers, read on the Johnson graph of the sets of `r` -/
noncomputable section
namespace LowerBounds.Epochs
open Finset LowerBounds.Looks LowerBounds.Looks.Witness
open scoped BigOperators InnerProductSpace

variable {N T r : ℕ}

theorem space_eq (N r k : ℕ) : space N r k = Looks.space N (r + 1) k := by
  have e : ((r : ℝ) - k) * (N - r - k) - k = (((r + 1 : ℕ) : ℝ) - 1 - k) * (N - (r + 1 : ℕ) + 1 - k) - k := by push_cast; ring
  rw [space, e]; rfl

/-- The projection `P_k`. -/
abbrev P (N r k : ℕ) : Vec N (r + 1) →L[ℝ] Vec N (r + 1) := (Looks.space N (r + 1) k).starProjection

theorem oAt_eq (k : ℕ) (p : Sets N T × Fin N) : oAt r k p = √(dim N k / N.choose r) * ‖P N r k (even r p)‖ := by
  have : (space N r k).starProjection = P N r k := by simp only [space_eq]
  rw [oAt, this]

theorem orders_eq (h : r < N) : orders N (r + 1) = Icc 0 (min r (N - r)) := by
  ext k; simp only [orders, mem_range, mem_Icc]; omega

theorem mem_pairs {p : Sets N T × Fin N} : p ∈ pairs N T ↔ p.2 ∈ p.1.1 := by simp [pairs]

theorem pairs_nonempty (hr : r < T) (hN : T ≤ N) : (pairs N T).Nonempty := by
  obtain ⟨Z, -, hZ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := T) (by simpa using hN)
  obtain ⟨i, hi⟩ := card_pos.1 (hZ ▸ (by omega : 0 < T) : 0 < #Z)
  exact ⟨(⟨Z, hZ⟩, i), mem_pairs.2 hi⟩

theorem sets_nonempty (h : r ≤ N) : Nonempty (Sets N r) := Fintype.card_pos_iff.1 (by rw [card_sets]; exact Nat.choose_pos h)

theorem even_move {p q : Sets N T × Fin N} (hp : p ∈ pairs N T) (hq : q ∈ pairs N T) :
    ∃ σ : Equiv.Perm (Fin N), even r p = move (T := r + 1) σ (even r q) := by
  obtain ⟨σ, h1, h2⟩ := exists_smul_mem (mem_pairs.1 hp) (mem_pairs.1 hq)
  refine ⟨σ, ?_⟩
  ext U
  simp only [move, even, ← h1, ← h2]
  exact if_congr (not_congr (mem_smul σ U p.2).symm) (by rw [card_sdiff_smul (k' := r)]) rfl

theorem norm_even {p q : Sets N T × Fin N} (hp : p ∈ pairs N T) (hq : q ∈ pairs N T) (k : ℕ) :
    ‖P N r k (even r p)‖ = ‖P N r k (even r q)‖ := by
  obtain ⟨σ, e⟩ := even_move (r := r) hp hq
  rw [e, proj_move, norm_move]

theorem oAt_eq_o {p : Sets N T × Fin N} (hp : p ∈ pairs N T) (k : ℕ) : oAt r k p = o N T r k := by
  rw [o, expect_congr rfl (g := fun _ => oAt r k p) fun q hq => by rw [oAt_eq, oAt_eq, norm_even hq hp], expect_const ⟨p, hp⟩]

theorem o_nonneg (N T r k : ℕ) : 0 ≤ o N T r k := expect_nonneg fun _ _ => by unfold oAt; positivity

theorem G_nonneg (N T r : ℕ) : 0 ≤ G N T r := sq_nonneg _

theorem sqrt_G (N T r : ℕ) : √(G N T r) = ∑ k ∈ Icc 1 (min r (N - r)), o N T r k :=
  Real.sqrt_sq (sum_nonneg fun _ _ => o_nonneg ..)

/-- The vector of ones. -/
def ones (N r : ℕ) : Vec N (r + 1) := WithLp.toLp 2 fun _ => 1

theorem inner_ones (v : Vec N (r + 1)) : ⟪v, ones N r⟫_ℝ = ∑ U : Sets N r, v U := by
  rw [PiLp.inner_apply]; simp [ones]

theorem ones_mem (h : r < N) : ones N r ∈ Looks.space N (r + 1) 0 := mem_space.2 fun U => by
  have := sum_neighbours (fun _ => (1 : ℝ)) U
  simp only [swaps, sum_const, card_compl, U.2, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
  simp only [ones, sum_const, nsmul_eq_mul, mul_one, this, theta]
  rw [Nat.add_sub_cancel, Nat.cast_sub h.le]
  push_cast
  ring

theorem sum_even' (hr : r < T) (S : Sets N T) : ∑ i ∈ S.1, even r (S, i) = ones N r := by
  ext U
  have : (#(S.1 \ U.1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := le_card_sdiff U.1 S.1; have := U.2; have := S.2; omega)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, even, ones]
  rw [← sum_filter, sum_const, ← sdiff_eq_filter, nsmul_eq_mul, mul_one_div_cancel this]

theorem total_even (hr : r < T) {p : Sets N T × Fin N} (hp : p ∈ pairs N T) : ∑ U, even r p U = N.choose r / T := by
  have same : ∀ i ∈ p.1.1, ⟪(even r (p.1, i) : Vec N (r + 1)), ones N r⟫_ℝ = ∑ U, even r p U := fun i hi => by
    obtain ⟨σ, e⟩ := even_move (r := r) (p := (p.1, i)) (mem_pairs.2 hi) hp
    rw [e, show ones N r = move σ (ones N r) from rfl, inner_move, inner_ones]
  have := inner_ones (ones N r)
  conv_lhs at this => rw [← sum_even' hr p.1]; erw [sum_inner]; rw [sum_even' hr p.1]
  rw [sum_congr rfl same, sum_const, p.1.2, nsmul_eq_mul] at this
  rw [eq_div_iff (Nat.cast_ne_zero.2 (by omega)), mul_comm, this]
  simp [ones]

theorem zero_mem_orders : 0 ∈ orders N (r + 1) := by simp [orders]

theorem proj_zero (h : r < N) (v : Vec N (r + 1)) : P N r 0 v = ((∑ U : Sets N r, v U) / N.choose r) • ones N r := by
  have n0 : (N.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos h.le).ne'
  have nn : ⟪ones N r, ones N r⟫_ℝ = N.choose r := by rw [inner_ones]; simp [ones]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.smul_mem _ _ (ones_mem h)) fun w hw => ?_
  have f : Module.finrank ℝ (Looks.space N (r + 1) 0) = 1 := by
    have := (spectrum_holds N (r + 1) (by omega) h).1 0 zero_mem_orders
    simpa [dim] using this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨ones N r, ones_mem h⟩ : Looks.space N (r + 1) 0)
    (fun z => n0 (by rw [← nn, show ones N r = 0 from congrArg Subtype.val z, inner_zero_left]))).1 f ⟨w, hw⟩
  rw [show w = c • ones N r from (congrArg Subtype.val hc).symm, real_inner_smul_right, inner_sub_left, real_inner_smul_left, nn,
    inner_ones, div_mul_cancel₀ _ n0, sub_self, mul_zero]

theorem proj_zero_even (hr : r < T) {p : Sets N T × Fin N} (hp : p ∈ pairs N T) : P N r 0 (even r p) = (1 / T : ℝ) • ones N r := by
  have h : r < N := hr.trans_le (le_parties p.1)
  have n0 : (N.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos h.le).ne'
  rw [proj_zero h, total_even hr hp]
  congr 1
  field_simp

theorem o_zero (hr : r < T) (hN : T ≤ N) : o N T r 0 = 1 / T := by
  obtain ⟨p, hp⟩ := pairs_nonempty hr hN
  have n0 : (0 : ℝ) < N.choose r := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have nn : ‖ones N r‖ = √(N.choose r) := by rw [norm_eq_sqrt_real_inner, inner_ones]; simp [ones]
  rw [← oAt_eq_o hp, oAt_eq, proj_zero_even hr hp, norm_smul, nn, Real.norm_of_nonneg (by positivity), dim]
  have := (Real.sqrt_pos.2 n0).ne'
  simp
  field_simp

theorem F_eq (hr : r < T) (hN : T ≤ N) : F N T r = (1 / T + √(G N T r)) ^ 2 := by
  rw [F, sqrt_G, ← o_zero hr hN, ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), sum_insert (by simp), zero_add]

theorem F_factor {p : Sets N T × Fin N} (hp : p ∈ pairs N T) : F N T (T - 1) = factor p.1 p.2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 (one_le (mem_pairs.1 hp)))
  have h : t < N := le_parties p.1
  have pos : (0 : ℝ) ≤ N.choose t := Nat.cast_nonneg _
  change F N (t + 1) t = (∑ j ∈ orders N (t + 1), √(dim N j) * ‖P N t j (even t p)‖) ^ 2 / N.choose t
  rw [F, ← orders_eq h, ← Real.sq_sqrt pos, ← div_pow, sum_div]
  congr 1
  exact sum_congr rfl fun k _ => by rw [← oAt_eq_o hp, oAt_eq, Real.sqrt_div' _ pos]; ring

theorem sum_upper (hr : r < T) {p : Sets N T × Fin N} (hp : p ∈ pairs N T) :
    (1 / T : ℝ) • ones N r + ∑ k ∈ Icc 1 (min r (N - r)), P N r k (even r p) = even r p := by
  have h : r < N := hr.trans_le (le_parties p.1)
  have := sum_proj (T := r + 1) (by omega) h (even r p)
  rwa [orders_eq h, ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), sum_insert (by simp), proj_zero_even hr hp] at this

theorem proj_of_o (hr : r < T) {p : Sets N T × Fin N} (hp : p ∈ pairs N T) {k : ℕ} (hk : k ∈ orders N (r + 1))
    (h0 : o N T r k = 0) : P N r k (even r p) = 0 := by
  have h : r < N := hr.trans_le (le_parties p.1)
  have n0 : (N.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos h.le).ne'
  rw [← oAt_eq_o hp, oAt_eq, mul_eq_zero] at h0
  refine h0.elim (fun z => ?_) norm_eq_zero.1
  have d : dim N k = 0 := by
    have := (Real.sqrt_eq_zero (div_nonneg (dim_nonneg (by omega) h hk) (Nat.cast_nonneg _))).1 z
    exact (div_eq_zero_iff.1 this).resolve_right n0
  have : Module.finrank ℝ (Looks.space N (r + 1) k) = 0 := by
    exact_mod_cast ((spectrum_holds N (r + 1) (by omega) h).1 k hk).trans d
  exact (Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1 this) _ (Submodule.starProjection_apply_mem ..)

theorem G_eq_zero (hr : r < T) (hN : T ≤ N) : G N T r = 0 ↔ r = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [G, h]⟩
  obtain ⟨p, hp⟩ := pairs_nonempty hr hN
  have z := (sum_eq_zero_iff_of_nonneg fun _ _ => o_nonneg ..).1 (pow_eq_zero_iff two_ne_zero |>.1 h)
  have e := sum_upper hr hp
  rw [sum_eq_zero fun k hk => proj_of_o hr hp (by rw [orders_eq (by omega)]; simp at hk ⊢; omega) (z k hk)] at e
  by_contra r0
  obtain ⟨Z, h1, -, h3⟩ := exists_subsuperset_card_eq (s := {p.2}) (t := univ) (n := r) (subset_univ _) (by simp; omega) (by simp; omega)
  have := congrArg (fun v : Vec N (r + 1) => v ⟨Z, h3⟩) e
  simp [even, ones, singleton_subset_iff.1 h1] at this
  omega

end LowerBounds.Epochs

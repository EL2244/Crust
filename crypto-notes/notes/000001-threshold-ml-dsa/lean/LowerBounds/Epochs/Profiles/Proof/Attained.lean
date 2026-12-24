import LowerBounds.Epochs.Profiles.Proof.Bound
import LowerBounds.Epochs.Proof.Attained
/-! # Schemes that meet the bound for a profile -/
noncomputable section
namespace LowerBounds.Epochs.Profiles
open Finset LowerBounds.Looks LowerBounds.Looks.Witness Matrix
open scoped BigOperators InnerProductSpace

variable {N T r s k : ℕ}

/-- The mean over the sets of `s` that hold `J`. -/
def above (s : ℕ) (J : Sets N r) : Vec N (s + 1) :=
  WithLp.toLp 2 fun U => (if J.1 ⊆ U.1 then 1 else 0) / ∑ V : Sets N s, if J.1 ⊆ V.1 then (1 : ℝ) else 0

theorem above_move (σ : Equiv.Perm (Fin N)) (J : Sets N r) : move σ (above s (σ • J)) = above s J := by
  ext U
  simp only [move, above]
  rw [← Equiv.sum_comp (MulAction.toPerm σ)]
  simp [smul_val]

theorem sum_above (h : r ≤ s) (hN : s ≤ N) (J : Sets N r) : ∑ U : Sets N s, above s J U = 1 := by
  obtain ⟨Z, h1, -, h3⟩ := exists_subsuperset_card_eq (s := J.1) (t := univ) (n := s) (subset_univ _) (by rwa [J.2]) (by simpa)
  simp only [above, ← sum_div]
  exact div_self (sum_pos' (fun _ _ => by positivity) ⟨⟨Z, h3⟩, mem_univ _, by simp [h1]⟩).ne'

theorem even_smul (σ : Equiv.Perm (Fin N)) (S : Sets N T) (i : Fin N) : move (T := r + 1) σ (even r (σ • S, σ i)) = even r (S, i) := by
  ext U
  exact if_congr (not_congr (mem_smul σ U i)) (by rw [card_sdiff_smul (k' := r)]) rfl

theorem inner_above (h : r ≤ s) (hs : s < T) {S : Sets N T} {i : Fin N} (hi : i ∈ S.1) (J : Sets N r) :
    ⟪(even s (S, i) : Vec N (s + 1)), above s J⟫_ℝ = even r (S, i) J := by
  have := sets_nonempty (h.trans (hs.le.trans (le_parties S)))
  have m := mean_part (H := Vec N (s + 1)) (fun S i => even s (S, i)) (above s) (fun _ : Sets N r => 1) (fun S J i _ hJ => by
    rw [PiLp.inner_apply]
    refine sum_eq_zero fun U _ => ?_
    by_cases c : J.1 ⊆ U.1
    · simp [even, c hJ]
    · simp [above, c]) (fun S J => by
    rw [← sum_inner]
    erw [sum_even' hs S]
    rw [real_inner_comm, inner_ones, sum_above h (hs.le.trans (le_parties S))]) hi J
  rw [expect_const univ_nonempty, one_mul] at m
  rw [← m]
  refine ((expect_congr rfl fun σ _ => ?_).trans (expect_const univ_nonempty _)).symm
  refine (inner_move (T := s + 1) σ _ _).symm.trans ?_
  rw [above_move, even_smul]

/-- The map from functions of sets of `s` to their means. -/
def lower (r : ℕ) (v : Vec N (s + 1)) : Vec N (r + 1) := WithLp.toLp 2 fun J : Sets N r => ⟪v, above s J⟫_ℝ

theorem lower_mem {v : Vec N (s + 1)} (hv : v ∈ Looks.space N (s + 1) k) : lower r v ∈ Looks.space N (r + 1) k := mem_iff.2 fun J => by
  have : ∀ a b : Fin N, lower r v (Equiv.swap a b • J) = ⟪move (Equiv.swap a b) v, above s J⟫_ℝ := fun a b => by
    rw [← above_move (Equiv.swap a b) J, inner_move]; rfl
  simp only [this, ← sum_inner]
  rw [show ∑ a : Fin N, ∑ b : Fin N, move (Equiv.swap a b) v = turn N k • v by
    ext U; simpa [move] using mem_iff.1 hv U, real_inner_smul_left]
  rfl

theorem proj_lower (h : r ≤ s) (hs : s < T) {p : Sets N T × Fin N} (hp : p ∈ pairs N T) (hk : k ≤ N / 2) :
    P N r k (even r p) = lower r (P N s k (even s p)) := by
  have hN : s < N := hs.trans_le (le_parties p.1)
  have e : (even r p : Vec N (r + 1)) = ∑ j ∈ orders N (s + 1), lower r (P N s j (even s p)) := by
    ext J
    rw [← inner_above h hs (mem_pairs.1 hp), ← sum_proj (T := s + 1) (by omega) hN (even s p), sum_inner]
    simp [lower, sum_proj (T := s + 1) (by omega) hN]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (lower_mem (Submodule.starProjection_apply_mem ..)) fun w hw => ?_
  rw [e, inner_sub_left, sum_inner, sum_eq_single k (fun j hj ne => inner_apart ne
    (by rw [orders_eq hN, mem_Icc] at hj; omega) (lower_mem (Submodule.starProjection_apply_mem ..)) hw) fun c => by
      rw [proj_past hN (by rw [orders_eq hN, mem_Icc] at c; omega) hk, show lower r (0 : Vec N (s + 1)) = 0 by ext; simp [lower],
        inner_zero_left], sub_self]

theorem proj_above (h : r ≤ s) (hs : s < T) {p : Sets N T × Fin N} (hp : p ∈ pairs N T) (hk : k ∈ orders N (s + 1)) (J : Sets N r) :
    ‖P N s k (even s p)‖ ^ 2 * ‖P N s k (above s J)‖ ^ 2 = o N T r k ^ 2 := by
  have hN : s < N := hs.trans_le (le_parties p.1)
  have a := proj_lower (k := k) h hs hp (by rw [orders_eq hN, mem_Icc] at hk; omega)
  obtain ⟨c, hc⟩ := Invariant.scalar (M := of fun U U' : Sets N s => ∑ J : Sets N r, above s J U * above s J U') (fun σ U U' => by
    simp only [of_apply]
    rw [← Equiv.sum_comp (MulAction.toPerm σ)]
    exact sum_congr rfl fun J _ => by rw [← above_move σ J]; rfl) (theta N (s + 1) k)
  have b : ∀ v ∈ Looks.space N (s + 1) k, ‖lower r v‖ ^ 2 = c * ‖v‖ ^ 2 := fun v hv => by
    have e : toEuclideanLin (of fun U U' : Sets N s => ∑ J : Sets N r, above s J U * above s J U') v = c • v :=
      (WithLp.ofLp_injective 2) (hc v.ofLp (congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.1 hv)))
    have f := inner_form (k := s) (fun U U' => ∑ J : Sets N r, above s J U * above s J U') v
    erw [e] at f
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at f
    erw [f]
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [lower, PiLp.inner_apply, sq, mul_sum, sum_mul, RCLike.inner_apply, conj_trivial]
    rw [sum_comm]
    refine sum_congr rfl fun U _ => sum_comm.trans (sum_congr rfl fun U' _ => sum_congr rfl fun J _ => by ring)
  have same : ∀ J' : Sets N r, ‖P N s k (above s J')‖ = ‖P N s k (above s J)‖ := fun J' => by
    obtain ⟨σ, rfl, -⟩ := exists_smul (J := J) (J' := J) (K := J') (K' := J') (by simp)
    rw [← above_move σ J, proj_move, norm_move]
  have t : ∑ J' : Sets N r, ‖P N s k (above s J')‖ ^ 2 = ∑ U : Sets N s, ‖lower r (P N s k (EuclideanSpace.single U 1))‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    rw [sum_comm]
    refine sum_congr rfl fun U _ => sum_congr rfl fun J' _ => ?_
    simp only [lower]
    rw [Submodule.inner_starProjection_left_eq_right, EuclideanSpace.inner_single_left]
    simp
  have n0 : (N.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hN.le).ne'
  have n1 : (N.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  simp only [same, b _ (Submodule.starProjection_apply_mem ..), proj_single (T := s + 1) (by omega) hN hk, sum_const, card_univ,
    card_sets, nsmul_eq_mul, Nat.add_sub_cancel] at t
  rw [← oAt_eq_o hp, oAt_eq, mul_pow, a, b _ (Submodule.starProjection_apply_mem ..),
    Real.sq_sqrt (div_nonneg (dim_nonneg (by omega) hN hk) (Nat.cast_nonneg _)), eq_div_of_mul_eq n1 ((mul_comm ..).trans t)]
  field_simp

/-- One epoch, without the mean over all readers, against readers of each size up to `s`. -/
theorem exists_upper (hs : s < T) (hN : T ≤ N) {y : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (hz : ∀ k ∈ Icc 1 (N / 2), y k = 0 ↔ o N T s k = 0) :
    ∃ w : Sets N T → Fin N → Vec N (s + 1), (∀ S, ∑ i ∈ S.1, w S i = 0) ∧ (∀ S, ∀ i ∈ S.1, ‖w S i‖ ^ 2 = ∑ k ∈ Icc 1 (N / 2), y k) ∧
      ∀ r ≤ s, ∀ J : Sets N r, ∃ ψ, (∀ S, ∀ i ∈ S.1, ⟪w S i, ψ⟫_ℝ = even r (S, i) J - 1 / T) ∧
        ‖ψ‖ ^ 2 ≤ ∑ k ∈ Icc 1 (N / 2), o N T r k ^ 2 / y k := by
  have h : s < N := hs.trans_le hN
  obtain ⟨q, hq⟩ := pairs_nonempty hs hN
  set g : ℕ → ℝ := fun k => if k = 0 then 0 else ‖P N s k (even s q)‖ / √(y k) with hg
  have g2 : ∀ k, k ≠ 0 → g k * g k = ‖P N s k (even s q)‖ ^ 2 / y k := fun k k0 => by
    simp only [hg, k0, if_false]
    rw [← sq, div_pow, Real.sq_sqrt (hy k)]
  have part : ∀ f : ℕ → ℝ, f 0 = 0 → ∑ k ∈ orders N (s + 1), f k = ∑ k ∈ Icc 1 (min s (N - s)), f k := fun f f0 => by
    rw [orders_eq h, ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), sum_insert (by simp), f0, zero_add, zero_add]
  have up : ∀ k ∈ Icc 1 (min s (N - s)), k ∈ orders N (s + 1) ∧ k ≠ 0 ∧ k ∈ Icc 1 (N / 2) := fun k hk => by
    rw [orders_eq h]; simp at hk ⊢; omega
  have g0 : ∀ k ∈ Icc 1 (min s (N - s)), g k = 0 → ∀ p ∈ pairs N T, P N s k (even s p) = 0 := fun k hk z p hp => by
    have := g2 k (up k hk).2.1
    rw [z, zero_mul, eq_comm, div_eq_zero_iff, pow_eq_zero_iff two_ne_zero, ← norm_even hp hq, norm_eq_zero] at this
    exact this.elim id fun z => proj_of_o hs hp (up k hk).1 ((hz k (up k hk).2.2).1 z)
  refine ⟨fun S i => scale N (s + 1) (fun k => (g k)⁻¹) (even s (S, i)), fun S => ?_, fun S i hi => ?_,
    fun r hr J => ⟨scale N (s + 1) g (above s J), fun S i hi => ?_, ?_⟩⟩
  · rw [← map_sum]
    erw [sum_even' hs S]
    rw [scale_apply]
    refine sum_eq_zero fun k hk => ?_
    by_cases k0 : k = 0
    · simp [hg, k0]
    · rw [(Submodule.starProjection_apply_eq_zero_iff _).2 fun v hv =>
        inner_spaces (by omega) h hk zero_mem_orders k0 hv (ones_mem h), smul_zero]
  · have hp : (S, i) ∈ pairs N T := mem_pairs.2 hi
    rw [← real_inner_self_eq_norm_sq, inner_scale (by omega) h, part _ (by simp [hg]),
      ← sum_past (r := s) fun k h1 h2 => (hz k (mem_Icc.2 ⟨by omega, h2⟩)).2 (o_past hs hN h1 h2)]
    refine sum_congr rfl fun k hk => ?_
    rw [inner_proj_self, ← mul_inv, g2 k (up k hk).2.1, norm_even hp hq, inv_div]
    by_cases z : ‖P N s k (even s q)‖ = 0
    · simp [z, (hz k (up k hk).2.2).2 (by rw [← oAt_eq_o hq, oAt_eq, z, mul_zero])]
    · field_simp
  · have hp : (S, i) ∈ pairs N T := mem_pairs.2 hi
    rw [inner_scale (by omega) h, part _ (by simp [hg]), sum_congr rfl
      (g := fun k => ⟪P N s k (even s (S, i)), above s J⟫_ℝ) fun k hk => ?_, ← sum_inner, eq_sub_of_add_eq' (sum_upper hs hp),
      inner_sub_left, real_inner_smul_left, real_inner_comm _ (ones N s), inner_ones, sum_above hr h.le, mul_one]
    · erw [inner_above hr hs hi]
    by_cases z : g k = 0
    · simp [g0 k hk z _ hp]
    · rw [inv_mul_cancel₀ z, one_mul]
  · rw [← real_inner_self_eq_norm_sq, inner_scale (by omega) h, part _ (by simp [hg])]
    refine le_of_eq_of_le (sum_congr rfl fun k hk => ?_) (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega))
      fun k _ _ => div_nonneg (sq_nonneg _) (hy k))
    rw [inner_proj_self, g2 k (up k hk).2.1, div_mul_eq_mul_div, proj_above hr hs hq (up k hk).1]

theorem exists_scheme (E : ℕ) (hs : s < T) (hN : T ≤ N) {b₀ : ℝ} (h0 : 0 < b₀) {y : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k)
    (hz : ∀ k ∈ Icc 1 (N / 2), y k = 0 ↔ o N T s k = 0) :
    ∃ (n : ℕ) (X : Scheme (EuclideanSpace ℝ (Fin n)) (fun _ : Fin E => N) fun _ => T), (∀ e S, ∑ i ∈ S.1, X.part e S i = X.key) ∧
      ‖X.key‖ ^ 2 = 1 / b₀ ∧ (∀ e, ∀ p ∈ pairs N T, ‖X.part e p.1 p.2‖ ^ 2 = 1 / (T ^ 2 * b₀) + ∑ k ∈ Icc 1 (N / 2), y k) ∧
      ∀ r : Fin E → ℕ, (∀ e, r e ≤ s) → b₀ + ∑ k ∈ Icc 1 (N / 2), total N T r k / y k ≤ 1 → Keeps X r := by
  obtain ⟨w, w0, wb, wψ⟩ := exists_upper hs hN hy hz
  have s0 : 0 < √b₀ := Real.sqrt_pos.2 h0
  have T0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.zero_lt_of_lt hs).ne'
  let H := WithLp 2 (ℝ × PiLp 2 fun _ : Fin E => Vec N (s + 1))
  let X : Scheme H (fun _ : Fin E => N) fun _ => T :=
    ⟨WithLp.toLp 2 ((√b₀)⁻¹, 0), fun e S i => WithLp.toLp 2 ((T * √b₀)⁻¹, PiLp.single 2 e (w S i))⟩
  have sums : ∀ e S, ∑ i ∈ S.1, X.part e S i = X.key := fun e S => by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_sum]
    refine Prod.ext ?_ ?_
    · simp only [X, Prod.fst_sum, sum_const, S.2, nsmul_eq_mul]
      field_simp
    · simp only [X, Prod.snd_sum]
      ext e' : 1
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      by_cases z : e' = e
      · subst z; simpa using w0 S
      · simp [z]
  have ip : ∀ (a c : ℝ) (x y : PiLp 2 fun _ : Fin E => Vec N (s + 1)),
      ⟪(WithLp.toLp 2 (a, x) : H), WithLp.toLp 2 (c, y)⟫_ℝ = a * c + ∑ e, ⟪x e, y e⟫_ℝ := fun a c x y =>
    (WithLp.prod_inner_apply _ _).trans (by rw [PiLp.inner_apply]; simp [mul_comm])
  let L := (stdOrthonormalBasis ℝ H).repr.toLinearIsometry
  refine ⟨_, X.map L, fun e S => ?_, ?_, fun e p hp => ?_, fun r hr hb π u => ?_⟩
  · simp only [Scheme.map, ← map_sum, sums]
  · simp only [Scheme.map, LinearIsometry.norm_map, X]
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.sq_sqrt h0.le]
  · simp only [Scheme.map, LinearIsometry.norm_map, X]
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, PiLp.norm_single, wb p.1 p.2 (mem_pairs.1 hp), inv_pow,
      mul_pow, Real.sq_sqrt h0.le, one_div]
  · choose ψ ψ1 ψ2 using fun e => wψ _ (hr (π e)) (u e)
    rw [Scheme.error_map]
    refine one_le_error X u (φ := WithLp.toLp 2 (√b₀, WithLp.toLp 2 ψ)) ?_ ?_ ?_
    · rintro _ ⟨e, S, ⟨i, hi, rfl⟩ | rfl⟩
      · have := ψ1 e S i (mem_inter.1 hi).1
        refine (ip ..).trans ?_
        rw [sum_eq_single e (fun e' _ z => by simp [z]) (by simp), PiLp.single_eq_same, this]
        simp only [even, (mem_inter.1 hi).2, not_true_eq_false, if_false]
        field_simp
        simp
      · rw [sums, sub_self, inner_zero_left]
    · exact (ip ..).trans (by simp [s0.ne'])
    · rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h0.le]
      refine le_trans (add_le_add_right ((sum_le_sum fun e _ => ψ2 e).trans_eq ?_) _) hb
      rw [sum_comm]
      exact sum_congr rfl fun k _ => by rw [← sum_div, total, Equiv.sum_comp π fun e => o N T (r e) k ^ 2]

theorem o_of_le (h : r ≤ s) (hs : s < T) (hN : T ≤ N) (hk : k ≤ N / 2) (z : o N T s k = 0) : o N T r k = 0 := by
  obtain ⟨p, hp⟩ := pairs_nonempty hs hN
  have : P N s k (even s p) = 0 := by
    by_cases c : k ≤ min s (N - s)
    · exact proj_of_o hs hp (by rw [orders_eq (hs.trans_le hN)]; exact mem_Icc.2 ⟨Nat.zero_le _, c⟩) z
    · exact proj_past (hs.trans_le hN) (not_le.1 c) hk _
  rw [← oAt_eq_o hp, oAt_eq, proj_lower h hs hp hk, this, show lower r (0 : Vec N (s + 1)) = 0 by ext; simp [lower], norm_zero, mul_zero]

/-- The scheme for a profile, with all other profiles that it bears. -/
theorem exists_best {E : ℕ} (r : Fin E → ℕ) (hE : 1 ≤ E) (hr : ∀ e, r e < T) (hN : T ≤ N) :
    ∃ (n : ℕ) (X : Scheme (EuclideanSpace ℝ (Fin n)) (fun _ : Fin E => N) fun _ => T), (∀ e S, ∑ i ∈ S.1, X.part e S i = X.key) ∧
      ‖X.key‖ ^ 2 = T * √(value N T (total N T r)) ∧
      (∀ e, ∀ p ∈ pairs N T, ‖X.part e p.1 p.2‖ ^ 2 = value N T (total N T r)) ∧ ∀ r' : Fin E → ℕ, (∀ e, ∃ e', r' e ≤ r e') →
        ∑ k ∈ Icc 1 (N / 2), total N T r' k / √(total N T r k) ≤ ∑ k ∈ Icc 1 (N / 2), √(total N T r k) → Keeps X r' := by
  have : Nonempty (Fin E) := ⟨⟨0, hE⟩⟩
  obtain ⟨e₀, h₀⟩ := Finite.exists_max r
  have T0 : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.zero_lt_of_lt (hr e₀))
  set R := ∑ k ∈ Icc 1 (N / 2), √(total N T r k) with hR
  have R0 : 0 ≤ R := sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have A0 : 0 < 1 / T + R := by positivity
  obtain ⟨n, X, h1, hk, h2, h3⟩ := exists_scheme E (hr e₀) hN (b₀ := 1 / T / (1 / T + R)) (by positivity)
    (y := fun k => (1 / T + R) * √(total N T r k)) (fun _ => by positivity) fun k hk => by
      rw [mul_eq_zero, or_iff_right A0.ne', total, Real.sqrt_eq_zero (sum_nonneg fun _ _ => sq_nonneg _),
        sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
      exact ⟨fun z => pow_eq_zero_iff two_ne_zero |>.1 (z e₀ (mem_univ _)),
        fun z e _ => by rw [o_of_le (h₀ e) (hr e₀) hN (mem_Icc.1 hk).2 z, zero_pow two_ne_zero]⟩
  refine ⟨n, X, h1, hk.trans (by rw [value, ← hR, Real.sqrt_sq A0.le]; field_simp), fun e p hp => ?_, fun r' hr' le => h3 r' (fun e => (hr' e).elim fun e' h => h.trans (h₀ e')) ?_⟩
  · rw [h2 e p hp, value, ← mul_sum, ← hR]
    field_simp
  · simp only [div_mul_eq_div_div_swap, ← sum_div]
    rw [← add_div, div_le_one A0]
    linarith

theorem attained_holds : ClaimAttained := fun E N T r hE hr hN => by
  obtain ⟨n, X, h1, hk, h2, h3⟩ := exists_best r hE hr hN
  exact ⟨n, X, h1, h3 r (fun e => ⟨e, le_rfl⟩) (sum_le_sum fun k _ => Real.div_sqrt.le), hk, h2⟩

end LowerBounds.Epochs.Profiles

import LowerBounds.Epochs.Proof.Split
import Mathlib.Analysis.InnerProductSpace.ProdL2
/-! # Schemes that meet the bound -/
noncomputable section
namespace LowerBounds.Epochs
open Finset LowerBounds.Looks LowerBounds.Looks.Witness
open scoped BigOperators InnerProductSpace

/-- One epoch, without the mean over all readers. -/
theorem exists_upper {N T r : ℕ} (hr : r < T) (hN : T ≤ N) {b : ℝ} (hb : 0 ≤ b) (hG : b = 0 → G N T r = 0) :
    ∃ (w : Sets N T → Fin N → Vec N (r + 1)) (ψ : Sets N r → Vec N (r + 1)), (∀ S, ∑ i ∈ S.1, w S i = 0) ∧
      (∀ S, ∀ i ∈ S.1, ∀ U, ⟪w S i, ψ U⟫_ℝ = even r (S, i) U - 1 / T) ∧ (∀ U, ‖ψ U‖ ^ 2 ≤ b) ∧
      ∀ S, ∀ i ∈ S.1, ‖w S i‖ ^ 2 = G N T r / b := by
  have h : r < N := hr.trans_le hN
  have n0 : (0 : ℝ) < N.choose r := Nat.cast_pos.2 (Nat.choose_pos h.le)
  set R := √(G N T r) with hR
  set g : ℕ → ℝ := fun k => if k = 0 then 0 else √(b / R * (o N T r k / (dim N k / N.choose r))) with hg
  have d0 : ∀ k ∈ orders N (r + 1), 0 ≤ dim N k / N.choose r := fun k hk => div_nonneg (dim_nonneg (by omega) h hk) n0.le
  have g2 : ∀ k ∈ orders N (r + 1), k ≠ 0 → g k * g k = b / R * (o N T r k / (dim N k / N.choose r)) := fun k hk k0 => by
    simp only [hg, k0, if_false]
    exact Real.mul_self_sqrt (mul_nonneg (by positivity) (div_nonneg (o_nonneg ..) (d0 k hk)))
  have part : ∀ f : ℕ → ℝ, f 0 = 0 → ∑ k ∈ orders N (r + 1), f k = ∑ k ∈ Icc 1 (min r (N - r)), f k := fun f f0 => by
    rw [orders_eq h, ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), sum_insert (by simp), f0, zero_add, zero_add]
  have up : ∀ k ∈ Icc 1 (min r (N - r)), k ∈ orders N (r + 1) ∧ k ≠ 0 := fun k hk => by
    rw [orders_eq h]; simp at hk ⊢; omega
  have od : ∀ k ∈ orders N (r + 1), dim N k / N.choose r = 0 → o N T r k = 0 := fun k _ z => by simp [o, oAt, z]
  have g0 : ∀ k ∈ Icc 1 (min r (N - r)), g k = 0 → o N T r k = 0 := fun k hk z => by
    have := g2 k (up k hk).1 (up k hk).2
    rw [z, zero_mul, eq_comm, mul_eq_zero, div_eq_zero_iff, div_eq_zero_iff (a := o N T r k)] at this
    have R0 : R = 0 → o N T r k = 0 := fun z =>
      (sum_eq_zero_iff_of_nonneg fun _ _ => o_nonneg ..).1 ((sqrt_G N T r).symm.trans z) k hk
    exact this.elim (·.elim (fun z => R0 (by rw [hR, hG z, Real.sqrt_zero])) R0) (·.elim id (od k (up k hk).1))
  refine ⟨fun S i => scale N (r + 1) (fun k => (g k)⁻¹) (even r (S, i)), fun U => scale N (r + 1) g (EuclideanSpace.single U 1),
    fun S => ?_, fun S i hi U => ?_, fun U => ?_, fun S i hi => ?_⟩
  · rw [← map_sum]
    erw [sum_even' hr S]
    rw [scale_apply]
    refine sum_eq_zero fun k hk => ?_
    by_cases k0 : k = 0
    · simp [hg, k0]
    · rw [(Submodule.starProjection_apply_eq_zero_iff _).2 fun v hv =>
        inner_spaces (by omega) h hk zero_mem_orders k0 hv (ones_mem h), smul_zero]
  · have hp : (S, i) ∈ pairs N T := mem_pairs.2 hi
    rw [inner_scale (by omega) h, part _ (by simp [hg]), sum_congr rfl
      (g := fun k => ⟪P N r k (even r (S, i)), EuclideanSpace.single U 1⟫_ℝ) fun k hk => ?_, ← sum_inner,
      EuclideanSpace.inner_single_right, eq_sub_of_add_eq' (sum_upper hr hp)]
    · simp [ones]
    by_cases z : g k = 0
    · simp [proj_of_o hr hp (up k hk).1 (g0 k hk z)]
    · rw [inv_mul_cancel₀ z, one_mul]
  · rw [← real_inner_self_eq_norm_sq, inner_scale (by omega) h, part _ (by simp [hg]),
      sum_congr rfl (g := fun k => b / R * o N T r k) fun k hk => ?_, ← mul_sum, ← sqrt_G, ← hR]
    · by_cases z : R = 0
      · simpa [z] using hb
      · exact (div_mul_cancel₀ _ z).le
    rw [← inner_proj, real_inner_self_eq_norm_sq, proj_single (by omega) h (up k hk).1, g2 k (up k hk).1 (up k hk).2,
      Nat.succ_sub_one, mul_assoc]
    by_cases z : dim N k / N.choose r = 0
    · simp [od k (up k hk).1 z]
    · rw [div_mul_cancel₀ _ z]
  · have hp : (S, i) ∈ pairs N T := mem_pairs.2 hi
    rw [← real_inner_self_eq_norm_sq, inner_scale (by omega) h, part _ (by simp [hg]),
      sum_congr rfl (g := fun k => R / b * o N T r k) fun k hk => ?_, ← mul_sum, ← sqrt_G, ← hR, div_mul_eq_mul_div,
      Real.mul_self_sqrt (G_nonneg ..)]
    rw [inner_proj_self, ← mul_inv, g2 k (up k hk).1 (up k hk).2]
    by_cases z : o N T r k = 0
    · simp [proj_of_o hr hp (up k hk).1 z, z]
    · have e : o N T r k ^ 2 = dim N k / N.choose r * ‖P N r k (even r (S, i))‖ ^ 2 := by
        rw [← oAt_eq_o hp, oAt_eq, mul_pow, Real.sq_sqrt (d0 k (up k hk).1)]
      rw [mul_inv, inv_div, inv_div, mul_assoc, div_mul_eq_mul_div _ (o N T r k), ← e]
      field_simp

variable {E : ℕ} {N T r : Fin E → ℕ}

theorem one_le_error {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (X : Scheme H N T) (u : Reader N r) {φ : H}
    (h1 : ∀ x ∈ X.seen u, ⟪x, φ⟫_ℝ = 0) (h2 : ⟪X.key, φ⟫_ℝ = 1) (h3 : ‖φ‖ ^ 2 ≤ 1) : 1 ≤ X.error u := by
  refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).2 fun w hw => ?_
  have z : ⟪w, φ⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.1
    (Submodule.span_le.2 (fun x hx => Submodule.mem_orthogonal_singleton_iff_inner_left.2 (h1 x hx)) hw)
  have := real_inner_le_norm (X.key - w) φ
  rw [inner_sub_left, h2, z, sub_zero] at this
  rw [dist_eq_norm]
  exact this.trans (mul_le_of_le_one_right (norm_nonneg _) ((pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3))

theorem attained_shares (b₀ : ℝ) (b : Fin E → ℝ) (hs : Sized N T r) (hb : Shares N T r b₀ b) :
    ∃ (n : ℕ) (X : Scheme (EuclideanSpace ℝ (Fin n)) N T), (∀ e S, ∑ i ∈ S.1, X.part e S i = X.key) ∧
      (∀ u : Reader N r, 1 ≤ X.error u) ∧ ‖X.key‖ ^ 2 = 1 / b₀ ∧
      ∀ e, ∀ p ∈ pairs (N e) (T e), ‖X.part e p.1 p.2‖ ^ 2 = 1 / (T e ^ 2 * b₀) + G (N e) (T e) (r e) / b e := by
  choose w ψ w0 wψ ψb wb using fun e => exists_upper (hs e).1 (hs e).2 (hb.2.1 e).1 (hb.2.1 e).2
  have s0 : 0 < √b₀ := Real.sqrt_pos.2 hb.1
  have T0 : ∀ e, (T e : ℝ) ≠ 0 := fun e => Nat.cast_ne_zero.2 (Nat.zero_lt_of_lt (hs e).1).ne'
  let H := WithLp 2 (ℝ × PiLp 2 fun e => Vec (N e) (r e + 1))
  let X : Scheme H N T := ⟨WithLp.toLp 2 ((√b₀)⁻¹, 0), fun e S i => WithLp.toLp 2 ((T e * √b₀)⁻¹, PiLp.single 2 e (w e S i))⟩
  have sums : ∀ e S, ∑ i ∈ S.1, X.part e S i = X.key := fun e S => by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_sum]
    refine Prod.ext ?_ ?_
    · simp only [X, Prod.fst_sum, sum_const, S.2, nsmul_eq_mul]
      field_simp [T0 e]
    · simp only [X, Prod.snd_sum]
      ext e' : 1
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      by_cases z : e' = e
      · subst z; simpa using w0 e' S
      · simp [z]
  have ip : ∀ (a c : ℝ) (x y : PiLp 2 fun e => Vec (N e) (r e + 1)),
      ⟪(WithLp.toLp 2 (a, x) : H), WithLp.toLp 2 (c, y)⟫_ℝ = a * c + ∑ e, ⟪x e, y e⟫_ℝ := fun a c x y =>
    (WithLp.prod_inner_apply _ _).trans (by rw [PiLp.inner_apply]; simp [mul_comm])
  let L := (stdOrthonormalBasis ℝ H).repr.toLinearIsometry
  refine ⟨_, X.map L, fun e S => ?_, fun u => ?_, ?_, fun e p hp => ?_⟩
  · simp only [Scheme.map, ← map_sum, sums]
  · rw [Scheme.error_map]
    refine one_le_error X u (φ := WithLp.toLp 2 (√b₀, WithLp.toLp 2 fun e => ψ e (u e))) ?_ ?_ ?_
    · rintro _ ⟨e, S, ⟨i, hi, rfl⟩ | rfl⟩
      · have := wψ e S i (mem_inter.1 hi).1 (u e)
        refine (ip ..).trans ?_
        rw [sum_eq_single e (fun e' _ z => by simp [z]) (by simp), PiLp.single_eq_same, this]
        simp only [even, (mem_inter.1 hi).2, not_true_eq_false, if_false]
        field_simp [T0 e]
        simp
      · rw [sums, sub_self, inner_zero_left]
    · exact (ip ..).trans (by simp [s0.ne'])
    · rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hb.1.le]
      exact le_trans (add_le_add_right (sum_le_sum fun e _ => ψb e (u e)) _) hb.2.2
  · simp only [Scheme.map, LinearIsometry.norm_map, X]
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.sq_sqrt hb.1.le]
  · simp only [Scheme.map, LinearIsometry.norm_map, X]
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, PiLp.norm_single, wb e p.1 p.2 (mem_pairs.1 hp), inv_pow,
      mul_pow, Real.sq_sqrt hb.1.le, one_div]

theorem attained_holds : ClaimAttained := by
  refine ⟨fun E N T r b₀ b => attained_shares b₀ b, fun E N T r hE hr hN => ?_⟩
  have : Nonempty (Fin E) := ⟨⟨0, hE⟩⟩
  have E0 : (0 : ℝ) < E := Nat.cast_pos.2 hE
  have T0 : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.zero_lt_of_lt hr)
  set g := √(E * G N T r) with hg
  have g0 : 0 ≤ g := Real.sqrt_nonneg _
  have g2 : G N T r = g ^ 2 / E := by rw [hg, Real.sq_sqrt (mul_nonneg E0.le (G_nonneg ..))]; field_simp
  have A0 : 0 < 1 / T + g := by positivity
  obtain ⟨n, X, h1, h2, hk, h3⟩ := attained_shares (N := fun _ : Fin E => N) (T := fun _ => T) (r := fun _ => r) (1 / T / (1 / T + g))
    (fun _ => g / E / (1 / T + g)) (fun _ => ⟨hr, hN⟩) ⟨by positivity, fun _ => ⟨by positivity, fun z => by
      rw [div_eq_zero_iff, div_eq_zero_iff] at z
      rw [g2, (z.resolve_right A0.ne').resolve_right E0.ne']; simp⟩, le_of_eq (by simp; field_simp)⟩
  have size : ∀ e, ∀ p ∈ pairs N T, ‖X.part e p.1 p.2‖ ^ 2 = many N T r E := fun e p hp => by
    rw [h3 e p hp, many, ← hg, g2]
    rcases g0.eq_or_lt with z | z
    · simp [← z]; field_simp
    · field_simp
  refine ⟨n, X, h1, fun u => le_antisymm ?_ (h2 u), hk.trans (by field_simp), size⟩
  have m := equal_holds _ E N T r X hE hr hN
  have sz : ∀ e, X.size e = many N T r E := fun e => (expect_congr rfl (size e)).trans (expect_const (pairs_nonempty hr hN) _)
  simp only [sz, expect_const univ_nonempty] at m
  have one : X.meanError (fun _ => r) ≤ 1 :=
    (pow_le_one_iff_of_nonneg (expect_nonneg fun _ _ => Metric.infDist_nonneg) two_ne_zero).1
      ((mul_le_iff_le_one_left (pow_pos A0 2)).1 m)
  by_contra lt
  have := expect_lt_expect (s := univ) (f := fun _ => (1 : ℝ)) (fun u _ => h2 u) ⟨u, mem_univ u, not_le.1 lt⟩
  rw [expect_const ⟨u, mem_univ u⟩] at this
  exact this.not_ge one

end LowerBounds.Epochs

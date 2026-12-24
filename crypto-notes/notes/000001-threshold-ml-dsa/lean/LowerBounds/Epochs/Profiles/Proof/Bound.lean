import LowerBounds.Epochs.Profiles.Statement
import LowerBounds.Epochs.Profiles.Proof.Apart
import LowerBounds.Epochs.Proof.Split
/-! # The bound for profiles -/
noncomputable section
namespace LowerBounds.Epochs.Profiles
open Finset Function LowerBounds.Looks LowerBounds.Looks.Witness
open scoped BigOperators InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N T r : ℕ}

theorem exists_family (hr : r < T) {p : Sets N T × Fin N} (hp : p ∈ pairs N T) :
    ∃ y : ℕ → Vec N (r + 1), (∀ k, y k ∈ Looks.space N (r + 1) k) ∧ (∀ k, ∑ U : Sets N r, y k U * even r p U = o N T r k) ∧
      Short (T := r + 1) fun U => ∑ k ∈ Icc 1 (N / 2), y k U := by
  have h : r < N := hr.trans_le (le_parties p.1)
  set u : ℕ → Vec N (r + 1) := fun k => ‖P N r k (even r p)‖⁻¹ • P N r k (even r p) with hu
  have cert : Certificate N (r + 1) fun k => if k = 0 then 0 else u k := fun k _ => by
    simp only [hu]
    split_ifs
    · simp
    · refine ⟨Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _), ?_⟩
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)
  refine ⟨fun k => √(dim N k / N.choose r) • u k, fun k => Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.starProjection_apply_mem _ _)), fun k => ?_, ?_⟩
  · have e : ∀ v : Vec N (r + 1), ∑ U : Sets N r, v U * even r p U = ⟪v, (even r p : Vec N (r + 1))⟫_ℝ := fun v => by
      rw [PiLp.inner_apply]; exact sum_congr rfl fun _ _ => by simp [mul_comm]
    rw [e, real_inner_smul_left, hu, real_inner_smul_left, inner_proj_self, ← oAt_eq_o hp, oAt_eq]
    by_cases z : ‖P N r k (even r p)‖ = 0
    · simp [z]
    · field_simp
  · have e : dual (fun k => if k = 0 then 0 else u k) = ∑ k ∈ Icc 1 (N / 2), √(dim N k / N.choose r) • u k := by
      rw [dual, orders_eq h, ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), sum_insert (by simp), if_pos rfl, smul_zero, zero_add,
        zero_add, ← sum_past (r := r) fun k h1 h2 => by simp [hu, proj_past h h1 h2]]
      exact sum_congr rfl fun k hk => by rw [if_neg (by simp at hk; omega)]; rfl
    intro M psd inv
    simpa only [e, WithLp.ofLp_sum, Finset.sum_apply] using form_le (T := r + 1) (by omega) h M psd inv cert

theorem pythagoras {G : Type} [Fintype G] (s : Finset ℕ) (q : ℕ → G → H)
    (h : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → 𝔼 σ, ⟪q k σ, q k' σ⟫_ℝ = 0) : 𝔼 σ, ‖∑ k ∈ s, q k σ‖ ^ 2 = ∑ k ∈ s, 𝔼 σ, ‖q k σ‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, sum_inner, expect_sum_comm]
  simp only [inner_sum, expect_sum_comm]
  exact sum_congr rfl fun k hk => sum_eq_single_of_mem k hk fun k' hk' ne => h k hk k' hk' ne.symm

theorem weighted {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (t : Ω → ℝ) (z : Ω → H) :
    ‖∑ ω, (μ ω * t ω) • z ω‖ ^ 2 ≤ (∑ ω, μ ω * t ω ^ 2) * ∑ ω, μ ω * ‖z ω‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun ω _ => mul_nonneg (hμ ω) (sq_nonneg _)) (fun ω _ => mul_nonneg (hμ ω) (sq_nonneg _)) fun ω _ => le_of_eq ?_)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- One epoch against families of readers of several sizes. -/
theorem families {Ω : Type} [Fintype Ω] {r : Ω → ℕ} (hr : ∀ ω, r ω < T) (hT : 0 < T) (hN : T ≤ N) {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (x : Sets N T → Fin N → H) (ψ : ∀ ω, Sets N (r ω) → H) (h0 : ∀ ω S U, ∀ i ∈ S.1, i ∈ U.1 → ⟪x S i, ψ ω U⟫_ℝ = 0)
    (h1 : ∀ ω S U, ∑ i ∈ S.1, ⟪x S i, ψ ω U⟫_ℝ = 1) (m : H) (hm : ∀ S, ∑ i ∈ S.1, ⟪x S i, m⟫_ℝ = 1) :
    value N T (fun k => ∑ ω, μ ω * o N T (r ω) k ^ 2) ≤
      (𝔼 p ∈ pairs N T, ‖x p.1 p.2‖ ^ 2) * (‖m‖ ^ 2 + ∑ ω, μ ω * 𝔼 U, ‖ψ ω U - avg (ψ ω)‖ ^ 2) := by
  obtain ⟨⟨S, i⟩, hp⟩ := pairs_nonempty hT hN
  have hi : i ∈ S.1 := mem_pairs.1 hp
  choose y y1 y2 y3 using fun ω => exists_family (hr ω) hp
  have ne : ∀ ω, Nonempty (Sets N (r ω)) := fun ω => sets_nonempty ((hr ω).le.trans hN)
  have y0 : ∀ ω, ∀ k ∈ Icc 1 (N / 2), ∑ U : Sets N (r ω), y ω k U = 0 := fun ω k hk => by
    rw [← inner_ones]
    exact inner_apart (by simp at hk; omega) (by simp at hk; omega) (y1 ω k) (ones_mem ((hr ω).trans_le hN))
  set O : ℕ → ℝ := fun k => ∑ ω, μ ω * o N T (r ω) k ^ 2 with hO
  have O0 : ∀ k, 0 ≤ O k := fun k => sum_nonneg fun ω _ => mul_nonneg (hμ ω) (sq_nonneg _)
  set z := fun ω k => mix (r := r ω) (y ω k) fun U => ψ ω U - avg (ψ ω) with hz
  set q := fun k σ => ∑ ω, (μ ω * (o N T (r ω) k / √(O k))) • z ω k σ with hq
  have a1 : 𝔼 σ : Equiv.Perm (Fin N), ⟪x (σ • S) (σ i), m⟫_ℝ = 1 / T := by
    simpa [even, S.2] using mean_part (r := 0) x (fun _ => m) (fun _ => 1) (fun S U i _ h => by simp [card_eq_zero.1 U.2] at h)
      (fun S _ => hm S) hi ⟨∅, rfl⟩
  have a2 : ∀ ω, ∀ k ∈ Icc 1 (N / 2), 𝔼 σ : Equiv.Perm (Fin N), ⟪x (σ • S) (σ i), z ω k σ⟫_ℝ = o N T (r ω) k := fun ω k hk => by
    simp only [hz, mix, inner_sum, real_inner_smul_right, inner_sub_right, expect_sum_comm, ← mul_expect,
      mean_part x (ψ ω) (fun _ => 1) (h0 ω) (h1 ω) hi, mul_sub, sum_sub_distrib, ← sum_mul, y0 ω k hk, expect_const univ_nonempty,
      one_mul, y2, zero_mul, sub_zero]
  have a3 : ∀ ω, ∀ k ∈ Icc 1 (N / 2), 𝔼 σ : Equiv.Perm (Fin N), ⟪m, z ω k σ⟫_ℝ = 0 := fun ω k hk => by
    simp only [hz, mix, inner_sum, real_inner_smul_right, expect_sum_comm, ← mul_expect]
    simp only [expect_sets _ fun U => ⟪m, ψ ω U - avg (ψ ω)⟫_ℝ, ← sum_mul, y0 ω k hk, zero_mul]
  have a4 : ∀ ω ω', ∀ k ∈ Icc 1 (N / 2), ∀ k' ∈ Icc 1 (N / 2), k ≠ k' → 𝔼 σ, ⟪z ω k σ, z ω' k' σ⟫_ℝ = 0 :=
    fun ω ω' k hk k' hk' ne => apart ne (by simp at hk hk'; omega) (y1 ω k) (y1 ω' k') _ _
  have a5 : ∀ ω, ∑ k ∈ Icc 1 (N / 2), 𝔼 σ, ‖z ω k σ‖ ^ 2 ≤ 𝔼 U, ‖ψ ω U - avg (ψ ω)‖ ^ 2 := fun ω => by
    rw [← pythagoras _ _ (a4 ω ω)]
    refine le_of_eq_of_le (expect_congr rfl fun σ _ => ?_) (mean_gram (T := r ω + 1) (fun U => ψ ω U - avg (ψ ω)) (y3 ω))
    simp only [hz, mix, sum_smul]
    rw [sum_comm]
    rfl
  have a6 : ∀ k σ, ‖q k σ‖ ^ 2 ≤ ∑ ω, μ ω * ‖z ω k σ‖ ^ 2 := fun k σ => by
    refine (weighted hμ _ _).trans (mul_le_of_le_one_left (sum_nonneg fun ω _ => mul_nonneg (hμ ω) (sq_nonneg _)) ?_)
    simp only [div_pow, Real.sq_sqrt (O0 k), ← mul_div_assoc, ← sum_div]
    exact div_self_le_one _
  have e : 1 / T + ∑ k ∈ Icc 1 (N / 2), √(O k) = 𝔼 σ : Equiv.Perm (Fin N), ⟪x (σ • S) (σ i), m + ∑ k ∈ Icc 1 (N / 2), q k σ⟫_ℝ := by
    simp only [hq, inner_add_right, inner_sum, real_inner_smul_right, expect_add_distrib, expect_sum_comm, ← mul_expect, a1]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    simp only [a2 _ k hk, mul_assoc, div_mul_eq_mul_div, ← sq, ← mul_div_assoc, ← sum_div]
    exact Real.div_sqrt.symm
  have g : 𝔼 σ, ‖m + ∑ k ∈ Icc 1 (N / 2), q k σ‖ ^ 2 ≤ ‖m‖ ^ 2 + ∑ ω, μ ω * 𝔼 U, ‖ψ ω U - avg (ψ ω)‖ ^ 2 := by
    have b1 : 𝔼 σ, ⟪m, ∑ k ∈ Icc 1 (N / 2), q k σ⟫_ℝ = 0 := by
      simp only [hq, inner_sum, real_inner_smul_right, expect_sum_comm, ← mul_expect]
      exact sum_eq_zero fun k hk => sum_eq_zero fun ω _ => by rw [a3 ω k hk, mul_zero]
    simp only [norm_add_sq_real, expect_add_distrib, ← mul_expect, b1, expect_const univ_nonempty, mul_zero, add_zero]
    rw [pythagoras _ _ fun k hk k' hk' ne => by
      simp only [hq, sum_inner, real_inner_smul_left, expect_sum_comm, ← mul_expect]
      simp only [inner_sum, real_inner_smul_right, expect_sum_comm, ← mul_expect, a4 _ _ k hk k' hk' ne, mul_zero, sum_const_zero]]
    refine add_le_add_right ((sum_le_sum fun k _ => expect_le_expect fun σ _ => a6 k σ).trans ?_) _
    simp only [expect_sum_comm, ← mul_expect]
    rw [sum_comm]
    exact sum_le_sum fun ω _ => by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (a5 ω) (hμ ω)
  rw [value, e, pairs, ← mean_square x hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (expect_nonneg fun _ _ => sq_nonneg _))
  refine le_trans ?_ (expect_mul_sq_le_sq_mul_sq _ _ _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_expect_le _ _).trans (expect_le_expect fun _ _ => abs_real_inner_le_norm _ _)) 2

theorem exists_dual {E : ℕ} {N T r : Fin E → ℕ} (X : Scheme H N T) (u : Reader N r) (h : 1 ≤ X.error u) :
    ∃ φ : H, (∀ x ∈ X.seen u, ⟪x, φ⟫_ℝ = 0) ∧ ⟪X.key, φ⟫_ℝ = 1 ∧ ‖φ‖ ^ 2 ≤ 1 := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_unit X u
  have := h.trans h2
  refine ⟨(⟪X.key, φ⟫_ℝ)⁻¹ • φ, fun x hx => by rw [real_inner_smul_right, h1 x hx, mul_zero],
    by rw [real_inner_smul_right, inv_mul_cancel₀ (by linarith)], ?_⟩
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_one₀ (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ this)) (sq_nonneg _) h3

theorem sum_orders {E : ℕ} (e : Fin E) (f : Fin E → ℝ) : E * 𝔼 π : Equiv.Perm (Fin E), f (π e) = ∑ e, f e := by
  rw [show 𝔼 π : Equiv.Perm (Fin E), f (π e) = 𝔼 e, f e from expect_orbit univ (mem_univ e) (fun _ _ _ => mem_univ _)
    (fun e' _ => ⟨Equiv.swap e e', by simp⟩) f, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 e.pos.ne')]

theorem mixed_normed {E n : ℕ} (r : Fin n → Fin E → ℕ) (w : Fin n → ℝ) (X : Scheme H (fun _ : Fin E => N) fun _ => T) (hE : 1 ≤ E)
    (hr : ∀ j e, r j e < T) (hN : T ≤ N) (w0 : ∀ j, 0 ≤ w j) (w1 : ∑ j, w j = 1) (h : ∀ j, Keeps X (r j)) :
    value N T (fun k => ∑ j, w j * total N T (r j) k) ≤ 𝔼 e, X.size e := by
  have : Nonempty (Fin E) := ⟨⟨0, hE⟩⟩
  have E0 : (0 : ℝ) < E := Nat.cast_pos.2 hE
  obtain ⟨j₀⟩ : Nonempty (Fin n) := by by_contra z; simp [not_nonempty_iff.1 z] at w1
  have ne : ∀ j e, Nonempty (Sets N (r j e)) := fun j e => sets_nonempty ((hr j e).le.trans hN)
  choose φ h1 h2 h3 using fun (ω : Fin n × Equiv.Perm (Fin E)) u => exists_dual X u (h ω.1 ω.2 u)
  set c : Fin n × Equiv.Perm (Fin E) → ℝ := fun ω => w ω.1 / Fintype.card (Equiv.Perm (Fin E)) with hc
  have c0 : ∀ ω, 0 ≤ c ω := fun ω => div_nonneg (w0 _) (Nat.cast_nonneg _)
  have cs : ∀ f : Fin n × Equiv.Perm (Fin E) → ℝ, ∑ ω, c ω * f ω = ∑ j, w j * 𝔼 π, f (j, π) := fun f => by
    simp only [Fintype.sum_prod_type, hc, Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, ← sum_div, ← mul_sum, mul_div_assoc]
  have c1 : ∑ ω, c ω * 1 = 1 := (cs fun _ => 1).trans (by simp only [expect_const univ_nonempty, mul_one, w1])
  have whole : ∀ ω u e S, ∑ i ∈ S.1, ⟪X.part e S i, φ ω u⟫_ℝ = 1 := fun ω u e S => by
    rw [← sum_inner, ← h2 ω u, eq_comm, ← sub_eq_zero, ← inner_sub_left]
    exact h1 _ _ _ ⟨e, S, .inr rfl⟩
  set m := ∑ ω, (c ω * 1) • avg (φ ω) with hm
  set b := fun ω e => 𝔼 U, ‖given (φ ω) e U - avg (φ ω)‖ ^ 2 with hb
  have key : ∀ e, value N T (fun k => ∑ j, w j * total N T (r j) k) ≤ X.size e * (‖m‖ ^ 2 + ∑ ω, E * c ω * b ω e) := fun e => by
    have := families (r := fun ω : Fin n × Equiv.Perm (Fin E) => r ω.1 (ω.2 e)) (fun ω => hr _ _) (Nat.zero_lt_of_lt (hr j₀ e)) hN
      (μ := fun ω => E * c ω) (fun ω => mul_nonneg E0.le (c0 ω)) (X.part e) (fun ω => given (φ ω) e)
      (fun ω S U i hi hU => by
        rw [given, inner_avg]
        exact expect_eq_zero fun u _ => h1 _ _ _ ⟨e, S, .inl ⟨i, mem_inter.2 ⟨hi, by rwa [update_self]⟩, rfl⟩⟩)
      (fun ω S U => by simp only [given, inner_avg, ← expect_sum_comm, whole, expect_const univ_nonempty]) m
      (fun S => by
        simp only [hm, inner_sum, real_inner_smul_right, inner_avg]
        rw [sum_comm]
        simp only [← mul_sum, ← expect_sum_comm, whole, expect_const univ_nonempty, mul_one]
        simpa using c1)
    simp only [avg_given] at this
    refine le_of_eq_of_le (congrArg _ (funext fun k => ?_)) this
    simp only [mul_assoc, ← mul_sum, cs fun ω => o N T (r ω.1 (ω.2 e)) k ^ 2, total]
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [mul_left_comm, sum_orders e fun e => o N T (r j e) k ^ 2]
  have one : 𝔼 e, (‖m‖ ^ 2 + ∑ ω, E * c ω * b ω e) ≤ 1 := by
    have m1 := weighted c0 (fun _ => 1) fun ω => avg (φ ω)
    rw [one_pow, c1, one_mul] at m1
    rw [expect_add_distrib, expect_const univ_nonempty, Fintype.expect_eq_sum_div_card, Fintype.card_fin, sum_comm]
    simp only [mul_assoc, ← mul_sum]
    rw [mul_div_cancel_left₀ _ E0.ne', ← c1]
    refine (add_le_add_left m1 _).trans ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun ω _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left ((split (φ ω)).trans (expect_le univ_nonempty fun u _ => h3 ω u)) (c0 ω)
  set A := value N T fun k => ∑ j, w j * total N T (r j) k
  have A0 : 0 ≤ A := sq_nonneg _
  have each : ∀ e, 2 * A - A * (‖m‖ ^ 2 + ∑ ω, E * c ω * b ω e) ≤ X.size e := fun e => by
    have B0 : 0 ≤ ‖m‖ ^ 2 + ∑ ω, E * c ω * b ω e := add_nonneg (sq_nonneg _)
      (sum_nonneg fun ω _ => mul_nonneg (mul_nonneg E0.le (c0 ω)) (expect_nonneg fun _ _ => sq_nonneg _))
    have := key e
    have s0 := X.size_nonneg e
    generalize ‖m‖ ^ 2 + ∑ ω, E * c ω * b ω e = B at *
    rcases B0.eq_or_lt with rfl | B0
    · linarith
    · exact le_of_mul_le_mul_right (by nlinarith [mul_nonneg A0 (sq_nonneg (B - 1))]) B0
  have := expect_le_expect (s := univ) fun e _ => each e
  rw [expect_sub_distrib, expect_const univ_nonempty, ← mul_expect] at this
  linarith [mul_le_of_le_one_right A0 one]

theorem mixed_holds : ClaimMixed := fun H _ _ E N T n r w X hE hr hN w0 w1 h => by
  let L : H →ₗᵢ[ℝ] SeparationQuotient H := ⟨(SeparationQuotient.mkCLM ℝ H).toLinearMap, fun _ => rfl⟩
  simpa only [Scheme.size_map] using mixed_normed r w (X.map L) hE hr hN w0 w1 fun j π u => (X.error_map L u).symm ▸ h j π u

theorem one_holds : ClaimOne := fun H _ _ E N T r X hE hr hN h => by
  simpa using mixed_holds H E N T 1 (fun _ => r) (fun _ => 1) X hE (fun _ => hr) hN (by simp) (by simp) fun _ => h

theorem range_holds : ClaimRange := fun N T r hr hN => ⟨fun _ => o_past hr hN, fun E => by
  rw [value, many, Real.sqrt_mul (Nat.cast_nonneg _), sqrt_G, sum_past fun _ => o_past hr hN, mul_sum]
  simp [total, Real.sqrt_sq (o_nonneg ..)]⟩

end LowerBounds.Epochs.Profiles

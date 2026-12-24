import LowerBounds.Epochs.Past.Proof
/-! # The split under moves that read earlier sets -/
noncomputable section
namespace LowerBounds.Epochs.Past
open Finset Function LowerBounds.Looks LowerBounds.Looks.Witness
open scoped BigOperators InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem one_exact {N T r : ℕ} (hr : r < T) (hN : T ≤ N) (x : Sets N T → Fin N → H) (k c : H) (hx : ∀ S : Sets N T, ∑ i ∈ S.1, x S i = k)
    (ψ : Sets N r → H) (s : Sets N r → ℝ)
    (h0 : ∀ S U, ∀ i ∈ S.1, i ∈ U.1 → ⟪x S i, ψ U⟫_ℝ = 0) (h1 : ∀ S U, ∑ i ∈ S.1, ⟪x S i, ψ U⟫_ℝ = s U) (α β : ℝ) :
    (α * (⟪k, c⟫_ℝ / T) + β * ((𝔼 U, s U) * √(G N T r))) ^ 2 ≤
      (𝔼 p ∈ pairs N T, ‖x p.1 p.2‖ ^ 2) * (α ^ 2 * ‖c‖ ^ 2 + β ^ 2 * 𝔼 U, ‖ψ U - avg ψ‖ ^ 2) := by
  obtain ⟨⟨S, i⟩, hp⟩ := pairs_nonempty hr hN
  have hi : i ∈ S.1 := mem_pairs.1 hp
  obtain ⟨y, y1, y2, y3⟩ := exists_weights hr hp
  set z : Equiv.Perm (Fin N) → H := fun σ => ∑ U, y U • (ψ (σ • U) - avg ψ) with hz
  have a1 : 𝔼 σ : Equiv.Perm (Fin N), ⟪x (σ • S) (σ i), c⟫_ℝ = ⟪k, c⟫_ℝ / T := by
    have ne : Nonempty (Sets N 0) := ⟨⟨∅, rfl⟩⟩
    have := mean_part (r := 0) x (fun _ => c) (fun _ => ⟪k, c⟫_ℝ)
      (fun S U i _ h => by have := U.2; rw [card_eq_zero] at this; simp [this] at h) (fun S U => by rw [← sum_inner, hx]) hi ⟨∅, rfl⟩
    rw [this, expect_const univ_nonempty]
    simp [even, S.2, div_eq_mul_inv]
  have a2 : 𝔼 σ : Equiv.Perm (Fin N), ⟪x (σ • S) (σ i), z σ⟫_ℝ = (𝔼 U, s U) * √(G N T r) := by
    simp only [hz, inner_sum, real_inner_smul_right, inner_sub_right, expect_sum_comm, ← mul_expect, expect_sub_distrib,
      mean_part x ψ s h0 h1 hi, mul_sub, sum_sub_distrib, ← sum_mul, y2, ← y3, mul_sum]
    simp [mul_left_comm]
  have a3 : 𝔼 σ : Equiv.Perm (Fin N), ⟪c, z σ⟫_ℝ = 0 := by
    simp only [hz, inner_sum, real_inner_smul_right, expect_sum_comm, ← mul_expect]
    simp only [expect_sets _ fun U => ⟪c, ψ U - avg ψ⟫_ℝ, ← sum_mul, y2, zero_mul]
  have a4 : 𝔼 σ : Equiv.Perm (Fin N), ‖z σ‖ ^ 2 ≤ 𝔼 U, ‖ψ U - avg ψ‖ ^ 2 := mean_gram (T := r + 1) (fun U => ψ U - avg ψ) y1
  have e : α * (⟪k, c⟫_ℝ / T) + β * ((𝔼 U, s U) * √(G N T r)) = 𝔼 σ : Equiv.Perm (Fin N), ⟪x (σ • S) (σ i), α • c + β • z σ⟫_ℝ := by
    simp only [inner_add_right, real_inner_smul_right, expect_add_distrib, ← mul_expect, a1, a2]
  have g : 𝔼 σ : Equiv.Perm (Fin N), ‖α • c + β • z σ‖ ^ 2 ≤ α ^ 2 * ‖c‖ ^ 2 + β ^ 2 * 𝔼 U, ‖ψ U - avg ψ‖ ^ 2 := by
    simp only [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      expect_add_distrib, ← mul_expect, a3, expect_const univ_nonempty]
    nlinarith [mul_le_mul_of_nonneg_left a4 (sq_nonneg β)]
  rw [e, pairs, ← mean_square x hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (expect_nonneg fun _ _ => sq_nonneg _))
  refine le_trans ?_ (expect_mul_sq_le_sq_mul_sq _ _ _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_expect_le _ _).trans (expect_le_expect fun _ _ => abs_real_inner_le_norm _ _)) 2

theorem steps0 {E : ℕ} {A : Fin E → Type} [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)] (φ : (∀ e, A e) → H) :
    ‖avg φ‖ ^ 2 + ∑ e : Fin E, 𝔼 u, ‖upTo φ (e + 1) u - upTo φ e u‖ ^ 2 = 𝔼 u, ‖φ u‖ ^ 2 := by
  have early : ∀ j j', j ≤ j' → ∀ u u', upTo φ j (glue j' u u') = upTo φ j u := fun j j' h u u' =>
    upTo_congr φ fun e he => if_pos (he.trans_le h)
  have one : ∀ j, 𝔼 u, ‖upTo φ (j + 1) u - upTo φ j u‖ ^ 2 = 𝔼 u, ‖upTo φ (j + 1) u‖ ^ 2 - 𝔼 u, ‖upTo φ j u‖ ^ 2 := fun j => by
    have a := (inner_upTo φ _ (j + 1) (early j _ j.le_succ)).trans (inner_upTo φ _ j (early j j le_rfl)).symm
    simp only [real_inner_self_eq_norm_sq] at a
    simp only [norm_sub_sq_real, real_inner_comm (upTo φ j _), expect_add_distrib, expect_sub_distrib, ← mul_expect, a]
    ring
  have last : ∀ u, upTo φ E u = φ u := fun u => ext_inner_left ℝ fun x => by
    simp only [upTo, inner_avg, show ∀ u', glue E u u' = u from fun u' => funext fun e => if_pos e.2, expect_const univ_nonempty]
  have first : ∀ u, upTo φ 0 u = avg φ := fun u => by
    simp only [upTo, show ∀ u', glue 0 u u' = u' from fun u' => funext fun e => if_neg (Nat.not_lt_zero _)]
  simp only [one]
  rw [Fin.sum_univ_eq_sum_range fun j => 𝔼 u, ‖upTo φ (j + 1) u‖ ^ 2 - 𝔼 u, ‖upTo φ j u‖ ^ 2,
    sum_range_sub fun j => 𝔼 u, ‖upTo φ j u‖ ^ 2]
  simp only [last, first, expect_const univ_nonempty]
  ring

/-- With exact sums, the whole split of Theorem 1 (a) stands under moves that read earlier sets. -/
theorem exact_split {E : ℕ} {N T r : Fin E → ℕ} (X : Moving H N T r) (hs : Sized N T r) (hm : 0 < X.meanSquare)
    (hx : ∀ u e S, ∑ i ∈ S.1, X.part u e S i = X.key) :
    ∃ b₀ b, Shares N T r b₀ b ∧ ∀ e, 1 / (T e ^ 2 * b₀) + G (N e) (T e) (r e) / b e ≤ X.size e / X.meanSquare := by
  have : ∀ e, Nonempty (Sets (N e) (r e)) := fun e => sets_nonempty ((hs e).1.le.trans (hs e).2)
  choose φ h1 h2 h3 using fun u : Reader N r => exists_rest (X.met u) u
  set m := 𝔼 u, ‖φ u‖ ^ 2 with hm'
  have le : X.meanSquare ≤ m := expect_le_expect fun u _ => h3 u
  have m0 := hm.trans_le le
  set τ := fun (e : Fin E) u => 𝔼 U, ⟪X.key, upTo φ (e + 1) (update u e U)⟫_ℝ with hτ
  have mean : ∀ e, 𝔼 u, τ e u = m := fun e => by
    rw [← expect_update e fun u => ⟪X.key, upTo φ (e + 1) u⟫_ℝ, inner_upTo φ (fun _ => X.key) _ fun _ _ => rfl]
    exact expect_congr rfl fun u _ => h2 u
  have kφ : ⟪X.key, avg φ⟫_ℝ = m := by rw [inner_avg]; exact expect_congr rfl fun u _ => h2 u
  have a0 : 0 < ‖avg φ‖ ^ 2 := by
    refine pow_pos (norm_pos_iff.2 fun z => ?_) 2
    rw [z, inner_zero_right] at kφ
    linarith
  have same : ∀ (e : Fin E) u U u', X.part u e = X.part (glue (e + 1) (update u e U) u') e := fun e u U u' =>
    X.past _ _ e fun j hj => by rw [glue, if_pos (Nat.lt_succ_of_lt hj), update_of_ne hj.ne]
  have key := fun (e : Fin E) u => one_exact (hs e).1 (hs e).2 (X.part u e) X.key (avg φ) (hx u e) (fun U => upTo φ (e + 1) (update u e U))
    (fun U => ⟪X.key, upTo φ (e + 1) (update u e U)⟫_ℝ)
    (fun S U i hi hU => by
      rw [upTo, inner_avg]
      exact expect_eq_zero fun u' _ => h1 _ _ ⟨e, S, .inl ⟨i, mem_inter.2 ⟨hi, by
        rwa [glue, if_pos (Nat.lt_succ_self _), update_self]⟩, by rw [same e u U u']; rfl⟩⟩)
    (fun S U => by
      rw [← sum_inner, eq_comm, ← sub_eq_zero, ← inner_sub_left, upTo, inner_avg]
      exact expect_eq_zero fun u' _ => h1 _ _ ⟨e, S, .inr (by rw [same e u U u']; rfl)⟩)
  set b := fun (e : Fin E) u => 𝔼 U, ‖upTo φ (e + 1) (update u e U) - upTo φ e (update u e U)‖ ^ 2 with hb
  have b0 : ∀ e u, 0 ≤ b e u := fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  have each : ∀ e α β, (m * (α / T e + β * √(G (N e) (T e) (r e)))) ^ 2 ≤ X.size e * (α ^ 2 * ‖avg φ‖ ^ 2 + β ^ 2 * 𝔼 u, b e u) := fun e α β => by
    have q : ∀ u, 0 ≤ α ^ 2 * ‖avg φ‖ ^ 2 + β ^ 2 * b e u := fun u => by have := b0 e u; positivity
    have a : ∀ u, |α * (m / T e) + β * (τ e u * √(G (N e) (T e) (r e)))| ≤ √((X.met u).size e) * √(α ^ 2 * ‖avg φ‖ ^ 2 + β ^ 2 * b e u) := fun u => by
      rw [← Real.sqrt_mul ((X.met u).size_nonneg e)]
      refine Real.abs_le_sqrt (le_trans (by have := key e u α β; rw [kφ] at this; exact this) (mul_le_mul_of_nonneg_left ?_ ((X.met u).size_nonneg e)))
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg β))
      refine (spread_le _ (upTo φ e u)).trans_eq (expect_congr rfl fun U _ => ?_)
      rw [upTo_congr φ (u := update u e U) (w := u) fun j hj => update_of_ne (Fin.ne_of_val_ne hj.ne) _ _]
    have c := (abs_expect_le _ _).trans (expect_le_expect (s := univ) fun u _ => a u)
    rw [expect_add_distrib, expect_const univ_nonempty, ← mul_expect, ← expect_mul, mean] at c
    have d := (pow_le_pow_left₀ (abs_nonneg _) c 2).trans (expect_mul_sq_le_sq_mul_sq _ _ _)
    simp only [Real.sq_sqrt (Scheme.size_nonneg ..), Real.sq_sqrt (q _), sq_abs, expect_add_distrib, expect_const univ_nonempty, ← mul_expect] at d
    refine le_trans (le_of_eq (by ring)) d
  have tot : ‖avg φ‖ ^ 2 + ∑ e, 𝔼 u, b e u = m := by
    rw [sum_congr rfl fun e _ => (expect_update e fun u => ‖upTo φ (e + 1) u - upTo φ e u‖ ^ 2).symm]
    exact steps0 φ
  have s0 := Real.sqrt_pos.2 m0
  have fin := fun e => of_forms (τ := √m) (σ := √m) (v := X.size e) (t := T e) (g := √(G (N e) (T e) (r e))) (b₀ := ‖avg φ‖ ^ 2 / m) (b := (𝔼 u, b e u) / m)
    s0 le_rfl (Nat.cast_pos.2 (Nat.zero_lt_of_lt (hs e).1)) (by positivity) (div_nonneg (expect_nonneg fun u _ => b0 e u) m0.le) fun α β => by
      have := each e α β
      rw [mul_pow, Real.sq_sqrt m0.le]
      rw [mul_pow] at this
      refine le_of_mul_le_mul_left (le_trans (le_of_eq (by ring)) (this.trans (le_of_eq ?_))) m0
      field_simp
  simp only [Real.sq_sqrt (G_nonneg ..), Real.sq_sqrt m0.le] at fin
  refine ⟨‖avg φ‖ ^ 2 / m, fun e => (𝔼 u, b e u) / m, ⟨by positivity, fun e => ⟨div_nonneg (expect_nonneg fun u _ => b0 e u) m0.le, (fin e).1⟩, ?_⟩,
    fun e => (fin e).2.trans (div_le_div_of_nonneg_left (expect_nonneg fun u _ => (X.met u).size_nonneg e) hm le)⟩
  rw [← sum_div, ← add_div, tot, div_self m0.ne']

/-- With exact sums `F^(E)` stands. -/
theorem exact_equal {E N T r : ℕ} (X : Moving H (fun _ : Fin E => N) (fun _ => T) fun _ => r) (hE : 1 ≤ E) (hr : r < T) (hN : T ≤ N)
    (hm : 0 < X.meanSquare) (hx : ∀ u e S, ∑ i ∈ S.1, X.part u e S i = X.key) : X.meanSquare * many N T r E ≤ 𝔼 e, X.size e := by
  obtain ⟨b₀, b, hb, h⟩ := exact_split X (fun _ => ⟨hr, hN⟩) hm hx
  exact equal_of hE hr hm hb h

section
variable {E : ℕ} {A : Fin E → Type} [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)]

theorem tower (φ : (∀ e, A e) → H) (e : Fin E) (u : ∀ e, A e) : avg (fun U => upTo φ (e + 1) (update u e U)) = upTo φ e u :=
  ext_inner_left ℝ fun x => by
    have g : ∀ U u', glue (e + 1) (update u e U) u' = glue e u (update u' e U) := fun U u' => funext fun j => by
      by_cases h : j = e
      · subst h; simp [glue]
      · have : j.1 ≠ e.1 := fun z => h (Fin.ext z)
        simp only [glue, update_of_ne h]
        by_cases c : j.1 < e.1
        · rw [if_pos c, if_pos (by omega)]
        · rw [if_neg c, if_neg (by omega)]
    simp only [upTo, inner_avg, g]
    rw [expect_comm, ← expect_update e fun u' => ⟪x, φ (glue e u u')⟫_ℝ]

theorem upTo_sq (φ : (∀ e, A e) → H) (n : ℕ) :
    𝔼 u, ‖upTo φ n u‖ ^ 2 = ‖avg φ‖ ^ 2 + ∑ j ∈ range n, 𝔼 u, ‖upTo φ (j + 1) u - upTo φ j u‖ ^ 2 := by
  have early : ∀ j j', j ≤ j' → ∀ u u', upTo φ j (glue j' u u') = upTo φ j u := fun j j' h u u' =>
    upTo_congr φ fun e he => if_pos (he.trans_le h)
  have one : ∀ j, 𝔼 u, ‖upTo φ (j + 1) u - upTo φ j u‖ ^ 2 = 𝔼 u, ‖upTo φ (j + 1) u‖ ^ 2 - 𝔼 u, ‖upTo φ j u‖ ^ 2 := fun j => by
    have a := (inner_upTo φ _ (j + 1) (early j _ j.le_succ)).trans (inner_upTo φ _ j (early j j le_rfl)).symm
    simp only [real_inner_self_eq_norm_sq] at a
    simp only [norm_sub_sq_real, real_inner_comm (upTo φ j _), expect_add_distrib, expect_sub_distrib, ← mul_expect, a]
    ring
  have first : ∀ u, upTo φ 0 u = avg φ := fun u => by
    simp only [upTo, show ∀ u', glue 0 u u' = u' from fun u' => funext fun e => if_neg (Nat.not_lt_zero _)]
  simp only [one]
  rw [sum_range_sub fun j => 𝔼 u, ‖upTo φ j u‖ ^ 2]
  simp only [first, expect_const univ_nonempty]
  ring
end

/-- The split under moves that read earlier sets: the term of `b₀` stays, with the earlier `b` added. -/
theorem sharp_split {E : ℕ} {N T r : Fin E → ℕ} (X : Moving H N T r) (hs : Sized N T r) (hm : 0 < X.meanSquare) :
    ∃ (b₀ : ℝ) (b : ℕ → ℝ), 0 < b₀ ∧ (∀ j, 0 ≤ b j) ∧ b₀ + ∑ j ∈ range E, b j = 1 ∧ X.meanSquare ≤ b₀ * ‖X.key‖ ^ 2 ∧
      ∀ e : Fin E, (b e = 0 → G (N e) (T e) (r e) = 0) ∧
        1 / (T e ^ 2 * (b₀ + ∑ j ∈ range e, b j)) + G (N e) (T e) (r e) / b e ≤ X.size e / X.meanSquare := by
  have : ∀ e, Nonempty (Sets (N e) (r e)) := fun e => sets_nonempty ((hs e).1.le.trans (hs e).2)
  choose φ h1 h2 h3 using fun u : Reader N r => exists_rest (X.met u) u
  set m := 𝔼 u, ‖φ u‖ ^ 2 with hm'
  have le : X.meanSquare ≤ m := expect_le_expect fun u _ => h3 u
  have m0 := hm.trans_le le
  set τ := fun (e : Fin E) u => 𝔼 U, ⟪X.key, upTo φ (e + 1) (update u e U)⟫_ℝ with hτ
  have mean : ∀ e, 𝔼 u, τ e u = m := fun e => by
    rw [← expect_update e fun u => ⟪X.key, upTo φ (e + 1) u⟫_ℝ, inner_upTo φ (fun _ => X.key) _ fun _ _ => rfl]
    exact expect_congr rfl fun u _ => h2 u
  have kφ : ⟪X.key, avg φ⟫_ℝ = m := by rw [inner_avg]; exact expect_congr rfl fun u _ => h2 u
  have a0 : 0 < ‖avg φ‖ ^ 2 := by
    refine pow_pos (norm_pos_iff.2 fun z => ?_) 2
    rw [z, inner_zero_right] at kφ
    linarith
  have same : ∀ (e : Fin E) u U u', X.part u e = X.part (glue (e + 1) (update u e U) u') e := fun e u U u' =>
    X.past _ _ e fun j hj => by rw [glue, if_pos (Nat.lt_succ_of_lt hj), update_of_ne hj.ne]
  have key := fun (e : Fin E) u => one_epoch (hs e).1 (hs e).2 (X.part u e) (fun U => upTo φ (e + 1) (update u e U))
    (fun U => ⟪X.key, upTo φ (e + 1) (update u e U)⟫_ℝ)
    (fun S U i hi hU => by
      rw [upTo, inner_avg]
      exact expect_eq_zero fun u' _ => h1 _ _ ⟨e, S, .inl ⟨i, mem_inter.2 ⟨hi, by
        rwa [glue, if_pos (Nat.lt_succ_self _), update_self]⟩, by rw [same e u U u']; rfl⟩⟩)
    (fun S U => by
      rw [← sum_inner, eq_comm, ← sub_eq_zero, ← inner_sub_left, upTo, inner_avg]
      exact expect_eq_zero fun u' _ => h1 _ _ ⟨e, S, .inr (by rw [same e u U u']; rfl)⟩)
  set B : ℕ → ℝ := fun j => 𝔼 u, ‖upTo φ (j + 1) u - upTo φ j u‖ ^ 2 with hB
  have B0 : ∀ j, 0 ≤ B j := fun _ => expect_nonneg fun _ _ => sq_nonneg _
  set b := fun (e : Fin E) u => 𝔼 U, ‖upTo φ (e + 1) (update u e U) - upTo φ e u‖ ^ 2 with hb
  have b0 : ∀ e u, 0 ≤ b e u := fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  have bB : ∀ e : Fin E, 𝔼 u, b e u = B e := fun e => by
    rw [hB]; simp only
    rw [expect_update e fun u => ‖upTo φ (e + 1) u - upTo φ e u‖ ^ 2]
    refine expect_congr rfl fun u _ => expect_congr rfl fun U _ => ?_
    rw [upTo_congr φ (j := e) (u := update u e U) (w := u) fun j hj => update_of_ne (Fin.ne_of_val_ne hj.ne) _ _]
  have each : ∀ (e : Fin E) α β, (m * (α / T e + β * √(G (N e) (T e) (r e)))) ^ 2 ≤
      X.size e * (α ^ 2 * (‖avg φ‖ ^ 2 + ∑ j ∈ range e, B j) + β ^ 2 * B e) := fun e α β => by
    have q : ∀ u, 0 ≤ α ^ 2 * ‖upTo φ e u‖ ^ 2 + β ^ 2 * b e u := fun u => by have := b0 e u; positivity
    have a : ∀ u, |τ e u * (α / T e + β * √(G (N e) (T e) (r e)))| ≤ √((X.met u).size e) * √(α ^ 2 * ‖upTo φ e u‖ ^ 2 + β ^ 2 * b e u) := fun u => by
      rw [← Real.sqrt_mul ((X.met u).size_nonneg e)]
      have k := key e u α β
      have tw := tower φ e u
      erw [tw] at k
      exact Real.abs_le_sqrt k
    have c := (abs_expect_le _ _).trans (expect_le_expect (s := univ) fun u _ => a u)
    rw [← expect_mul, mean] at c
    have d := (pow_le_pow_left₀ (abs_nonneg _) c 2).trans (expect_mul_sq_le_sq_mul_sq _ _ _)
    simp only [Real.sq_sqrt (Scheme.size_nonneg ..), Real.sq_sqrt (q _), sq_abs, expect_add_distrib, ← mul_expect, bB, upTo_sq] at d
    exact d
  have last : ∀ u, upTo φ E u = φ u := fun u => ext_inner_left ℝ fun x => by
    simp only [upTo, inner_avg, show ∀ u', glue E u u' = u from fun u' => funext fun e => if_pos e.2, expect_const univ_nonempty]
  have tot : ‖avg φ‖ ^ 2 + ∑ j ∈ range E, B j = m := by
    have := upTo_sq φ E
    simp only [last] at this
    exact this.symm
  have s0 := Real.sqrt_pos.2 m0
  have fin := fun e : Fin E => of_forms (τ := √m) (σ := √m) (v := X.size e) (t := T e) (g := √(G (N e) (T e) (r e)))
    (b₀ := ‖avg φ‖ ^ 2 / m + ∑ j ∈ range e, B j / m) (b := B e / m)
    s0 le_rfl (Nat.cast_pos.2 (Nat.zero_lt_of_lt (hs e).1))
    (add_pos_of_pos_of_nonneg (by positivity) (sum_nonneg fun j _ => div_nonneg (B0 j) m0.le)) (div_nonneg (B0 e) m0.le) fun α β => by
      have := each e α β
      rw [mul_pow, Real.sq_sqrt m0.le, ← sum_div]
      rw [mul_pow] at this
      refine le_of_mul_le_mul_left (le_trans (le_of_eq (by ring)) (this.trans (le_of_eq ?_))) m0
      field_simp
  simp only [Real.sq_sqrt (G_nonneg ..), Real.sq_sqrt m0.le] at fin
  refine ⟨‖avg φ‖ ^ 2 / m, fun j => B j / m, by positivity, fun j => div_nonneg (B0 j) m0.le, ?_, ?_,
    fun e => ⟨(fin e).1, (fin e).2.trans (div_le_div_of_nonneg_left (expect_nonneg fun u _ => (X.met u).size_nonneg e) hm le)⟩⟩
  · rw [← sum_div, ← add_div, tot, div_self m0.ne']
  · refine le.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ m0]
    have := real_inner_mul_inner_self_le X.key (avg φ)
    rw [kφ, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    linarith

theorem sharp_holds : ClaimSharp := by
  refine ⟨fun H _ _ E N T r X hs hm => ?_, fun H _ _ E N T r X hE hr hN hx => ?_⟩
  all_goals
    let L : H →ₗᵢ[ℝ] SeparationQuotient H := ⟨(SeparationQuotient.mkCLM ℝ H).toLinearMap, fun _ => rfl⟩
    let Y : Moving (SeparationQuotient H) _ _ _ := ⟨L X.key, fun u e S i => L (X.part u e S i), fun u u' e h => by rw [X.past u u' e h]⟩
    have a : Y.meanSquare = X.meanSquare := expect_congr rfl fun u _ => congrArg (· ^ 2) ((X.met u).error_map L u)
    have b : ∀ e, Y.size e = X.size e := fun e => expect_congr rfl fun u _ => (X.met u).size_map L e
  · simpa only [a, b, show ‖Y.key‖ = ‖X.key‖ from L.norm_map _] using sharp_split Y hs (a ▸ hm)
  · have m0 : 0 ≤ X.meanSquare := expect_nonneg fun _ _ => sq_nonneg _
    rcases m0.eq_or_lt with z | hm
    · rw [← z, zero_mul]
      exact expect_nonneg fun e _ => expect_nonneg fun u _ => (X.met u).size_nonneg e
    · simpa only [a, b] using exact_equal Y hE hr hN (a ▸ hm) fun u e S => by simp only [Y, ← map_sum, hx]

end LowerBounds.Epochs.Past

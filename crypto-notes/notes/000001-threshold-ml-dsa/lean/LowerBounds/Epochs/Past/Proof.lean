import LowerBounds.Epochs.Past.Statement
import LowerBounds.Epochs.Proof.Figures
/-! # The martingale of means given the earlier sets -/
noncomputable section
namespace LowerBounds.Epochs.Past
open Finset Function LowerBounds.Looks
open scoped BigOperators InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {E : ℕ}

section
variable {A : Fin E → Type} [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)]

/-- The choices of `u` before `j`, and those of `u'` from there on. -/
def glue (j : ℕ) (u u' : ∀ e, A e) : ∀ e, A e := fun e => if e.1 < j then u e else u' e

/-- The mean of `φ` given the choices before `j`. -/
def upTo (φ : (∀ e, A e) → H) (j : ℕ) (u : ∀ e, A e) : H := avg fun u' => φ (glue j u u')

omit [∀ e, Nonempty (A e)] in
theorem upTo_congr (φ : (∀ e, A e) → H) {j : ℕ} {u w : ∀ e, A e} (h : ∀ e : Fin E, e.1 < j → u e = w e) : upTo φ j u = upTo φ j w := by
  have : glue j u = glue j w := by ext u' e; simp only [glue]; split_ifs with c; exacts [h e c, rfl]
  rw [upTo, upTo, this]

theorem inner_upTo (φ g : (∀ e, A e) → H) (j : ℕ) (hg : ∀ u u', g (glue j u u') = g u) :
    𝔼 u, ⟪g u, upTo φ j u⟫_ℝ = 𝔼 u, ⟪g u, φ u⟫_ℝ := by
  have inv : Involutive fun p : (∀ e, A e) × ∀ e, A e => (glue j p.1 p.2, glue j p.2 p.1) := fun p => by
    ext e <;> simp only [glue] <;> split_ifs <;> rfl
  have a := expect_equiv (s := univ) (t := univ) inv.toPerm (f := fun p => ⟪g p.1, φ (glue j p.1 p.2)⟫_ℝ)
    (g := fun p => ⟪g p.1, φ p.1⟫_ℝ) (by simp) fun p _ => by simp [hg]
  rw [← univ_product_univ, expect_product, expect_product] at a
  simp only [upTo, inner_avg, a, expect_const univ_nonempty]

theorem steps (φ : (∀ e, A e) → H) : ∑ e : Fin E, 𝔼 u, ‖upTo φ (e + 1) u - upTo φ e u‖ ^ 2 ≤ 𝔼 u, ‖φ u‖ ^ 2 := by
  have early : ∀ j j', j ≤ j' → ∀ u u', upTo φ j (glue j' u u') = upTo φ j u := fun j j' h u u' =>
    upTo_congr φ fun e he => if_pos (he.trans_le h)
  have one : ∀ j, 𝔼 u, ‖upTo φ (j + 1) u - upTo φ j u‖ ^ 2 = 𝔼 u, ‖upTo φ (j + 1) u‖ ^ 2 - 𝔼 u, ‖upTo φ j u‖ ^ 2 := fun j => by
    have a := (inner_upTo φ _ (j + 1) (early j _ j.le_succ)).trans (inner_upTo φ _ j (early j j le_rfl)).symm
    simp only [real_inner_self_eq_norm_sq] at a
    simp only [norm_sub_sq_real, real_inner_comm (upTo φ j _), expect_add_distrib, expect_sub_distrib, ← mul_expect, a]
    ring
  have last : ∀ u, upTo φ E u = φ u := fun u => ext_inner_left ℝ fun x => by
    simp only [upTo, inner_avg, show ∀ u', glue E u u' = u from fun u' => funext fun e => if_pos e.2, expect_const univ_nonempty]
  simp only [one]
  rw [Fin.sum_univ_eq_sum_range fun j => 𝔼 u, ‖upTo φ (j + 1) u‖ ^ 2 - 𝔼 u, ‖upTo φ j u‖ ^ 2,
    sum_range_sub fun j => 𝔼 u, ‖upTo φ j u‖ ^ 2]
  simp only [last]
  exact sub_le_self _ (expect_nonneg fun _ _ => sq_nonneg _)

end

theorem spread_le {B : Type} [Fintype B] [Nonempty B] (ψ : B → H) (c : H) : 𝔼 U, ‖ψ U - avg ψ‖ ^ 2 ≤ 𝔼 U, ‖ψ U - c‖ ^ 2 := by
  have a : ∀ x, 𝔼 U, ⟪ψ U, x⟫_ℝ = ⟪avg ψ, x⟫_ℝ := fun x => by simp only [real_inner_comm x, inner_avg]
  simp only [norm_sub_sq_real, expect_add_distrib, expect_sub_distrib, ← mul_expect, a, expect_const univ_nonempty,
    real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖avg ψ - c‖, norm_sub_sq_real (avg ψ) c]

variable {N T r : Fin E → ℕ}

theorem exists_rest (X : Scheme H N T) (u : Reader N r) :
    ∃ w : H, (∀ x ∈ X.seen u, ⟪x, w⟫_ℝ = 0) ∧ ⟪X.key, w⟫_ℝ = ‖w‖ ^ 2 ∧ X.error u ^ 2 ≤ ‖w‖ ^ 2 := by
  have := (X.finite_seen u).to_subtype
  obtain ⟨w, h1, h2, h3⟩ := exists_part (fun x : X.seen u => x.1) X.key
  rw [Subtype.range_coe] at h1
  have := Metric.infDist_le_dist_of_mem (x := X.key) h1
  rw [dist_eq_norm, sub_sub_cancel] at this
  exact ⟨w, fun x hx => h2 ⟨x, hx⟩, h3, pow_le_pow_left₀ Metric.infDist_nonneg this 2⟩

theorem past_normed (X : Moving H N T r) (hs : Sized N T r) (hm : 0 < X.meanSquare) :
    (∀ e, 0 < X.size e) ∧ ∑ e, G (N e) (T e) (r e) / X.size e ≤ 1 / X.meanSquare := by
  have : ∀ e, Nonempty (Sets (N e) (r e)) := fun e => sets_nonempty ((hs e).1.le.trans (hs e).2)
  choose φ h1 h2 h3 using fun u : Reader N r => exists_rest (X.met u) u
  set m := 𝔼 u, ‖φ u‖ ^ 2 with hm'
  have le : X.meanSquare ≤ m := expect_le_expect fun u _ => h3 u
  have m0 := hm.trans_le le
  set τ := fun (e : Fin E) u => 𝔼 U, ⟪X.key, upTo φ (e + 1) (update u e U)⟫_ℝ with hτ
  have mean : ∀ e, 𝔼 u, τ e u = m := fun e => by
    rw [← expect_update e fun u => ⟪X.key, upTo φ (e + 1) u⟫_ℝ, inner_upTo φ (fun _ => X.key) _ fun _ _ => rfl]
    exact expect_congr rfl fun u _ => h2 u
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
  have pos : ∀ e, 0 < X.size e := fun e => by
    refine (expect_nonneg fun u _ => (X.met u).size_nonneg e).lt_of_ne' fun z => m0.ne' ?_
    rw [← mean e]
    refine expect_eq_zero fun u _ => ?_
    have z := (expect_eq_zero_iff_of_nonneg fun u _ => (X.met u).size_nonneg e).1 z u (mem_univ u)
    have := (key e u 1 0).trans_eq (mul_eq_zero_of_left z _)
    simpa [(Nat.zero_lt_of_lt (hs e).1).ne'] using this
  set b := fun (e : Fin E) u => 𝔼 U, ‖upTo φ (e + 1) (update u e U) - upTo φ e (update u e U)‖ ^ 2 with hb
  have b0 : ∀ e u, 0 ≤ b e u := fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  have each : ∀ e, m ^ 2 * G (N e) (T e) (r e) ≤ X.size e * 𝔼 u, b e u := fun e => by
    have a : ∀ u, τ e u * √(G (N e) (T e) (r e)) ≤ √((X.met u).size e) * √(b e u) := fun u => by
      rw [← Real.sqrt_mul ((X.met u).size_nonneg e)]
      refine Real.le_sqrt_of_sq_le (le_trans (by simpa [hτ, Moving.met, Scheme.size] using key e u 0 1) (mul_le_mul_of_nonneg_left ?_ ((X.met u).size_nonneg e)))
      refine (spread_le _ (upTo φ e u)).trans_eq (expect_congr rfl fun U _ => ?_)
      rw [upTo_congr φ (u := update u e U) (w := u) fun j hj => update_of_ne (Fin.ne_of_val_ne hj.ne) _ _]
    have c := expect_le_expect (s := univ) fun u _ => a u
    rw [← expect_mul, mean] at c
    have d := (pow_le_pow_left₀ (by positivity) c 2).trans (expect_mul_sq_le_sq_mul_sq _ _ _)
    simpa only [Moving.size, mul_pow, Real.sq_sqrt (G_nonneg ..), Real.sq_sqrt (Scheme.size_nonneg ..), Real.sq_sqrt (b0 ..)] using d
  refine ⟨pos, le_trans (sum_le_sum (g := fun e => (𝔼 u, b e u) / m ^ 2) fun e _ => ?_) ?_⟩
  · rw [div_le_div_iff₀ (pos e) (by positivity)]
    linarith [each e]
  · rw [← sum_div]
    rw [sum_congr rfl fun e _ => (expect_update e fun u => ‖upTo φ (e + 1) u - upTo φ e u‖ ^ 2).symm]
    refine (div_le_div_of_nonneg_right (steps φ) (by positivity)).trans ?_
    rw [← hm', sq, div_mul_cancel_left₀ m0.ne', ← one_div]
    exact one_div_le_one_div_of_le hm le

theorem past_budget (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ℕ) (N T r : Fin E → ℕ) (X : Moving H N T r)
    (hs : Sized N T r) (hm : 0 < X.meanSquare) : (∀ e, 0 < X.size e) ∧ ∑ e, G (N e) (T e) (r e) / X.size e ≤ 1 / X.meanSquare := by
  let L : H →ₗᵢ[ℝ] SeparationQuotient H := ⟨(SeparationQuotient.mkCLM ℝ H).toLinearMap, fun _ => rfl⟩
  let Y : Moving (SeparationQuotient H) N T r := ⟨L X.key, fun u e S i => L (X.part u e S i), fun u u' e h => by rw [X.past u u' e h]⟩
  have a : Y.meanSquare = X.meanSquare := expect_congr rfl fun u _ => congrArg (· ^ 2) ((X.met u).error_map L u)
  have b : ∀ e, Y.size e = X.size e := fun e => expect_congr rfl fun u _ => (X.met u).size_map L e
  simpa only [a, b] using past_normed Y hs (a ▸ hm)

theorem past_holds : ClaimPast := ⟨past_budget, fun H _ _ E N T r X hr hN => by
  have s0 : 0 ≤ 𝔼 e, X.size e := expect_nonneg fun e _ => expect_nonneg fun u _ => (X.met u).size_nonneg e
  have m0 : 0 ≤ X.meanSquare := expect_nonneg fun _ _ => sq_nonneg _
  rcases m0.eq_or_lt with z | hm
  · rwa [← z, zero_mul]
  rcases Nat.eq_zero_or_pos E with rfl | hE
  · simpa using s0
  obtain ⟨pos, h⟩ := past_budget H E _ _ _ X (fun _ => ⟨hr, hN⟩) hm
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun _ => √(G N T r)) (f := fun e => G N T r / X.size e) (g := X.size)
    (fun e _ => div_nonneg (G_nonneg ..) (pos e).le) (fun e _ => (pos e).le) fun e _ => by
      rw [Real.sq_sqrt (G_nonneg ..), div_mul_cancel₀ _ (pos e).ne']
  have := cs.trans (mul_le_mul_of_nonneg_right h (sum_nonneg fun e _ => (pos e).le))
  rw [sum_const, card_fin, nsmul_eq_mul, mul_pow, Real.sq_sqrt (G_nonneg ..), one_div, le_inv_mul_iff₀ hm] at this
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, le_div_iff₀ (Nat.cast_pos.2 hE)]
  linarith⟩

theorem fixed_holds : ClaimFixed := fun H _ _ E T f X hE hf hT => by
  have h := past_holds.2 H E T T f X hT le_rfl
  rw [G_all hT, ← mul_div_assoc, ← mul_assoc (E : ℝ)] at h
  refine ⟨?_, h⟩
  have one : ∀ u e, ∑ i, ‖X.part u e ⟨univ, card_fin T⟩ i‖ ^ 2 = T * (X.met u).size e := fun u e => by
    have all : ∀ S : Sets T T, S = ⟨univ, card_fin T⟩ := fun S => Subtype.ext (eq_univ_of_card _ (S.2.trans (Fintype.card_fin T).symm))
    rw [Scheme.size, ← expect_bij (s := univ) (fun i _ => (⟨univ, card_fin T⟩, i)) (fun _ _ => mem_pairs.2 (mem_univ _))
      (f := fun i => ‖X.part u e ⟨univ, card_fin T⟩ i‖ ^ 2) (fun _ _ => rfl) (fun _ _ _ _ e => (Prod.mk.inj e).2)
      fun p _ => ⟨p.2, mem_univ _, Prod.ext (all _).symm rfl⟩, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
  simp only [one, ← mul_expect, ← mul_sum]
  have E0 : (0 : ℝ) < E := Nat.cast_pos.2 hE
  have f1 : (1 : ℝ) ≤ f := Nat.one_le_cast.2 hf
  have fT : (f : ℝ) + 1 ≤ T := by exact_mod_cast hT
  have a : (0 : ℝ) < T - f := by linarith
  have b : (0 : ℝ) < T - 1 := by linarith
  have c : (0 : ℝ) < T := by linarith
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← le_div_iff₀ (by positivity)] at h
  refine h.trans_eq ?_
  unfold Moving.size
  field_simp

theorem square_split (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ℕ) (N T r : Fin E → ℕ) (X : Scheme H N T)
    (hs : Sized N T r) (hm : 0 < 𝔼 u : Reader N r, X.error u ^ 2) : ∃ b₀ b, Shares N T r b₀ b ∧
      ∀ e, 1 / (T e ^ 2 * b₀) + G (N e) (T e) (r e) / b e ≤ X.size e / 𝔼 u : Reader N r, X.error u ^ 2 := by
  let L : H →ₗᵢ[ℝ] SeparationQuotient H := ⟨(SeparationQuotient.mkCLM ℝ H).toLinearMap, fun _ => rfl⟩
  choose φ h1 h2 h3 using fun u : Reader N r => exists_rest (X.map L) u
  simp only [Scheme.error_map] at h3
  have le : 𝔼 u : Reader N r, X.error u ^ 2 ≤ 𝔼 u, ‖φ u‖ ^ 2 := expect_le_expect fun u _ => h3 u
  have m0 := hm.trans_le le
  have s0 := Real.sqrt_pos.2 m0
  obtain ⟨b₀, b, hb, -, h⟩ := split_of (X.map L) hs s0 (fun u => (√(𝔼 u, ‖φ u‖ ^ 2))⁻¹ • φ u)
    (fun u x hx => by rw [real_inner_smul_right, h1 u x hx, mul_zero])
    (by simp only [real_inner_smul_right, h2, ← mul_expect]; rw [inv_mul_eq_div, Real.div_sqrt])
    (by simp only [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt m0.le, ← mul_expect]
        exact (inv_mul_cancel₀ m0.ne').le)
  refine ⟨b₀, b, hb, fun e => (h e).trans ?_⟩
  rw [Real.sq_sqrt m0.le, Scheme.size_map]
  exact div_le_div_of_nonneg_left (X.size_nonneg e) hm le

theorem square_holds : ClaimSquare := ⟨square_split, fun H _ _ E N T r X hE hr hN => by
  have m0 : 0 ≤ 𝔼 u : Reader (fun _ : Fin E => N) fun _ => r, X.error u ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  rcases m0.eq_or_lt with z | hm
  · rw [← z, zero_mul]
    exact expect_nonneg fun e _ => X.size_nonneg e
  obtain ⟨b₀, b, hb, h⟩ := square_split H E _ _ (fun _ => r) X (fun _ => ⟨hr, hN⟩) hm
  exact equal_of hE hr hm hb h⟩

end LowerBounds.Epochs.Past

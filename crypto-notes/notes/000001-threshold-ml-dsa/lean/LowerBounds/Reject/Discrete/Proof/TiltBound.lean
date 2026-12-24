import LowerBounds.Reject.Discrete.Proof.TiltMean
import LowerBounds.Reject.Discrete.Proof.Bound
/-! # The bound for key parts that tilt well -/
noncomputable section
namespace LowerBounds.Reject.Discrete
open MeasureTheory ProbabilityTheory Real Set Common Gauss
open scoped ENNReal NNReal

theorem prod_le_pow_of_sum_le {T : ℕ} {f : Fin T → ℝ} {a : ℝ} (ha : 0 < a) (hf : ∀ j, 0 ≤ f j) (h : ∑ j, f j ≤ T * a) :
    ∏ j, f j ≤ a ^ T := by
  have h1 : ∀ j, f j ≤ a * exp (f j / a - 1) := fun j => by
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (f j / a - 1)) ha.le
    rwa [sub_add_cancel, mul_div_cancel₀ _ ha.ne'] at this
  refine (Finset.prod_le_prod₀ (fun j _ => hf j) fun j _ => h1 j).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_sum]
  refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 ?_)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, sub_nonpos, div_le_iff₀ ha]
  simpa using h

variable {T R n : ℕ} {D : Type} (M : Model T R n D) (j : Fin T) {τ c l κ b₀ : ℝ} {ρ w : Fin R → ℝ}

namespace Model

theorem discount_pos (hτ : 0 < τ) (hw : Weights n τ w) : 0 < discount n τ w :=
  Finset.prod_pos fun r _ => rpow_pos_of_pos (by
    have h1 := hw.2.2 r
    have h2 : 0 ≤ 2 * τ * w r := by have := hw.1 r; positivity
    rw [sub_pos, div_lt_one (h2.trans_lt h1)]; exact h1) _

theorem discount_le_one (hτ : 0 < τ) (hw : Weights n τ w) : discount n τ w ≤ 1 :=
  Finset.prod_le_one₀ (fun r _ => rpow_nonneg (by
    have h1 := hw.2.2 r
    have h2 : 0 ≤ 2 * τ * w r := by have := hw.1 r; positivity
    rw [sub_nonneg, div_le_one (h2.trans_lt h1)]; exact h1.le) _) fun r _ => rpow_le_one (by
    have h1 := hw.2.2 r
    have h2 : 0 ≤ 2 * τ * w r := by have := hw.1 r; positivity
    rw [sub_nonneg, div_le_one (h2.trans_lt h1)]; exact h1.le) (sub_le_self _ (by have := hw.1 r; positivity)) (hw.1 r)

/-- The two terms that are added to the main one. -/
def added (τ c l : ℝ) (ρ w : Fin R → ℝ) : ℝ :=
  4.67 * c * l ^ 3 / n * ∑ r, w r ^ 2 * √(27 / 8 * T * M.shiftSq τ ρ r / w r) +
    (exp (0.87 * T * ∑ r, M.shiftSq τ ρ r) - 1)

theorem added_nonneg (hτ : 0 < τ) (hc : 0 ≤ c) (hl : 0 < l) : 0 ≤ M.added τ c l ρ w :=
  add_nonneg (by positivity) (sub_nonneg.2 (one_le_exp (by unfold shiftSq; positivity)))

/-- The main term for party `j`. -/
def mainTerm (τ l κ : ℝ) (ρ w : Fin R → ℝ) : ℝ :=
  exp (-κ) * (κ * (discount n τ w * ∏ r, M.scale j τ ρ w r ^ w r)⁻¹ / l) ^ κ *
    (1 + 9 / 16 * (1 / discount n τ w - 1)) ^ (κ / 2)

theorem one_party_tilt (h : M.PiecesOk) (hτ : 0 < τ) (hc : M.ChallengesOk τ)
    (hcol : ∀ d b, ∑ a, (M.chal d a b : ℝ) ^ 2 ≤ τ) (hw : Weights n τ w) (hw0 : ∀ r, 0 < w r) (hρ : ∀ r, 0 < ρ r)
    (hc0 : 0 ≤ c) (hT : ∀ r, Tilt (M.key j r) (ρ r) c) (hW : ∀ r, 57 * T * ρ r ^ 2 * τ ^ 2 ≤ M.width r ^ 2) (hl : 0 < l)
    (hκ : 0 < κ) (hκ2 : κ ≤ 2 / 3) {η : ℝ} (hη : 0 < η) :
    M.OneParty j ((1 + η) * (M.mainTerm j τ l κ ρ w + M.added τ c l ρ w) * exp (R * n / 2 ^ 112))
      ((1 + 1 / η) * (1 + exp (l ^ 2 / 2)) ^ 2) := by
  intro d F e G m h1 h2 hm
  have hs := M.scale_pos j hτ hw hw0 hρ
  have hd := discount_pos hτ hw
  have hd1 : 1 ≤ 1 / discount n τ w := by rw [le_div_iff₀ hd, one_mul]; exact discount_le_one hτ hw
  obtain ⟨I, hI⟩ : ∃ I, I = (discount n τ w * ∏ r, M.scale j τ ρ w r ^ w r)⁻¹ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = 1 + 9 / 16 * (1 / discount n τ w - 1) := ⟨_, rfl⟩
  have hI0 : 0 < I := hI ▸ inv_pos.2 (mul_pos hd (Finset.prod_pos fun r _ => rpow_pos_of_pos (hs r) _))
  have hJ0 : 0 < J := by linarith
  have ha := M.added_nonneg (ρ := ρ) (w := w) hτ hc0 hl
  have i1 := M.inverse_squares j d hτ hw hw0 hρ hc (M.scale j τ ρ w) hs
  have e1 : (fun r => ρ r ^ 2 / M.scale j τ ρ w r ^ 2 * M.scale j τ ρ w r) = fun r => ρ r ^ 2 / M.scale j τ ρ w r := by
    funext r; have := hs r; field_simp
  rw [e1, ← hI] at i1
  have i2 := M.mean_norm2 j d hτ hw hw0 hρ hc hd
  rw [← hJ] at i2
  have i3 := M.mean_fourth j d hτ hw hw0 hρ h hcol
  have i4 := M.mean_square j d hτ h hc hW
  have m1 := M.measurable_squares j d (ρ := ρ)
  have m2 := M.measurable_fourth j d (τ := τ) (ρ := ρ) (w := w)
  have hmain : M.mainTerm j τ l κ ρ w = exp (-κ) * (κ * I / l) ^ κ * J ^ (κ / 2) := by rw [mainTerm, hI, hJ]
  refine M.dithered (fun _ => ρ) j d h 0 _ (by positivity) (by rw [hmain]; positivity) ENNReal.ofReal_ne_top
    (M.measurable_keptAt j d c l κ I J) ?_
    (fun z F e G m h1 h2 hm => M.tilt_point j d hs hc0 hT hl hκ hκ2 hI0 hJ0 hη z F e G m h1 h2 hm) G m h1 h2 hm
  unfold keptAt
  rw [lintegral_add_right _ (by fun_prop), lintegral_add_right _ (by fun_prop),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_right _ measurable_const, lintegral_add_right _ (by unfold norm2; fun_prop),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const,
    measure_univ, mul_one]
  refine (add_le_add (add_le_add (mul_le_mul_right (add_le_add_left (add_le_add (mul_le_mul_right i1 _)
    (mul_le_mul_right i2 _)) _) _) (mul_le_mul_right i3 _)) i4).trans ?_
  have h6 : 0 ≤ 1 - 3 / 2 * κ := by linarith
  have h7 : 0 ≤ exp (0.87 * T * ∑ r, M.shiftSq τ ρ r) - 1 := sub_nonneg.2 (one_le_exp (by unfold shiftSq; positivity))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) h6,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) h7]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 : κ / I * I + κ / 2 / J * J + (1 - 3 / 2 * κ) = 1 := by field_simp; ring
  rw [e2, mul_one, hmain, added, add_assoc]
  refine add_le_add_right (add_le_add_left ?_ _) _
  calc _ = 1.54 * 3.03 * c * l ^ 3 / n * ∑ r, w r ^ 2 * √(27 / 8 * T * M.shiftSq τ ρ r / w r) := by ring
    _ ≤ _ := by gcongr; norm_num

theorem lifted_rpow_le (h : M.PiecesOk) {p : ℝ} (hp : 0 ≤ p) (hp3 : p ≤ 1 / 3) (r : Fin R) :
    (T * M.lifted j r / M.width r ^ 2) ^ p ≤ 1 - p + p * (T * (M.piece j r ^ 2 + 9) / M.width r ^ 2) := by
  have hT : (0 : ℝ) < T := by exact_mod_cast j.pos
  have h0 := h.1 r
  unfold lifted
  rcases max_cases (M.piece j r ^ 2 + 9) (M.width r ^ 2 / (27 / 8 * T)) with e | e <;> rw [e.1]
  · exact rpow_le_tangent (by positivity) hp (by linarith)
  · have h1 := rpow_le_tangent (x := 2 / 3) (p := 3 * p) (by norm_num) (by positivity) (by linarith)
    have h2 : 0 ≤ p * (T * (M.piece j r ^ 2 + 9) / M.width r ^ 2) := by positivity
    rw [show T * (M.width r ^ 2 / (27 / 8 * T)) / M.width r ^ 2 = (2 / 3) ^ (3 : ℝ) by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast]; field_simp; norm_num, ← rpow_mul (by norm_num)]
    linarith

theorem mainTerm_le (h : M.PiecesOk) (hτ : 0 < τ) (hw : Weights n τ w) (hw0 : ∀ r, 0 < w r) (hρ : ∀ r, 0 < ρ r)
    (hb : b₀ ^ 2 ≤ ∏ r, (M.shiftSq τ ρ r / w r) ^ w r) (hl : 0 < l) (hκ : 0 < κ) (hκ2 : κ ≤ 2 / 3)
    (hκb : κ ≤ l * discount n τ w * √T * b₀) :
    M.mainTerm j τ l κ ρ w ≤ exp (-κ + 9 / 32 * κ * (1 / discount n τ w - 1)) *
      ∑ r, w r * (1 - κ / 2 + κ / 2 * (T * (M.piece j r ^ 2 + 9) / M.width r ^ 2)) := by
  have hs := M.scale_pos j hτ hw hw0 hρ
  have hd := discount_pos hτ hw
  have hd1 : 0 ≤ 1 / discount n τ w - 1 := by rw [sub_nonneg, le_div_iff₀ hd, one_mul]; exact discount_le_one hτ hw
  have hT : (0 : ℝ) < T := by exact_mod_cast j.pos
  have hP : 0 < ∏ r, M.scale j τ ρ w r ^ w r := Finset.prod_pos fun r _ => rpow_pos_of_pos (hs r) _
  have ht : ∀ r, 0 ≤ T * M.lifted j r / M.width r ^ 2 := fun r => by have := M.lifted_pos j r; positivity
  have h1 : (κ * (discount n τ w * ∏ r, M.scale j τ ρ w r ^ w r)⁻¹ / l) ^ 2 ≤
      ∏ r, (T * M.lifted j r / M.width r ^ 2) ^ w r := by
    have a1 : κ * (discount n τ w * ∏ r, M.scale j τ ρ w r ^ w r)⁻¹ / l ≤ √T * b₀ / ∏ r, M.scale j τ ρ w r ^ w r := by
      rw [div_le_div_iff₀ hl hP, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hP.ne', mul_one, mul_inv_le_iff₀ hd]
      linarith
    refine (pow_le_pow_left₀ (by positivity) a1 2).trans ?_
    have eT : (T : ℝ) = ∏ r, (T : ℝ) ^ w r := by rw [← rpow_sum_of_pos hT, hw.2.1, rpow_one]
    rw [div_pow, mul_pow, sq_sqrt hT.le, div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hb hT.le).trans (le_of_eq ?_)
    conv_lhs => rw [eT]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    have := M.lifted_pos j r
    have := h.1 r
    have := hw0 r
    rw [← rpow_natCast (M.scale j τ ρ w r ^ w r), ← rpow_mul (hs r).le, mul_comm (w r), rpow_mul (hs r).le, rpow_natCast, M.scale_sq j hτ hw0,
      ← mul_rpow hT.le (by unfold shiftSq; positivity), ← mul_rpow (ht r) (by positivity), shiftSq]
    congr 1; field_simp
  have h2 : (κ * (discount n τ w * ∏ r, M.scale j τ ρ w r ^ w r)⁻¹ / l) ^ κ ≤
      ∑ r, w r * (1 - κ / 2 + κ / 2 * (T * (M.piece j r ^ 2 + 9) / M.width r ^ 2)) := by
    have := rpow_le_rpow (by positivity) h1 (show 0 ≤ κ / 2 by positivity)
    rw [← rpow_natCast, ← rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (κ / 2) = κ by push_cast; ring,
      ← Real.finsetProd_rpow _ _ fun r _ => rpow_nonneg (ht r) _] at this
    simp_rw [fun r => show ((T * M.lifted j r / M.width r ^ 2) ^ w r) ^ (κ / 2) =
      ((T * M.lifted j r / M.width r ^ 2) ^ (κ / 2)) ^ w r by
        rw [← rpow_mul (ht r), mul_comm (w r), rpow_mul (ht r)]] at this
    refine this.trans ((Real.geom_mean_le_arith_mean_weighted _ _ _ (fun r _ => hw.1 r) hw.2.1
      fun r _ => rpow_nonneg (ht r) _).trans (Finset.sum_le_sum fun r _ => ?_))
    exact mul_le_mul_of_nonneg_left (M.lifted_rpow_le j h (by positivity) (by linarith) r) (hw.1 r)
  have h3 : (1 + 9 / 16 * (1 / discount n τ w - 1)) ^ (κ / 2) ≤ exp (9 / 32 * κ * (1 / discount n τ w - 1)) := by
    refine (rpow_le_rpow (by positivity) (show _ ≤ exp (9 / 16 * (1 / discount n τ w - 1)) by
      linarith [add_one_le_exp (9 / 16 * (1 / discount n τ w - 1))]) (by positivity)).trans (le_of_eq ?_)
    rw [← exp_mul]; congr 1; ring
  rw [mainTerm, exp_add, mul_right_comm]
  gcongr

theorem sum_shares_le (h : M.PiecesOk) (hw : Weights n τ w) (hκ : 0 < κ) (hκ2 : κ ≤ 2 / 3) :
    ∑ j, ∑ r, w r * (1 - κ / 2 + κ / 2 * (T * (M.piece j r ^ 2 + 9) / M.width r ^ 2)) ≤
      T * exp (3 * T * ∑ r, 1 / M.width r ^ 2) := by
  have hT := Nat.cast_nonneg (α := ℝ) T
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hT)
  rw [Finset.sum_comm, ← hw.2.1, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, hw.2.1]
  refine Finset.sum_le_sum fun r _ => ?_
  have h0 := h.1 r
  have hw1 : w r ≤ 1 := hw.2.1 ▸ Finset.single_le_sum (fun r _ => hw.1 r) (Finset.mem_univ r)
  have h2 : (∑ j, M.piece j r ^ 2) / M.width r ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (h.2.2 r)
  have e : ∑ j : Fin T, (1 - κ / 2 + κ / 2 * (T * (M.piece j r ^ 2 + 9) / M.width r ^ 2)) =
      T * (1 - κ / 2 * (1 - (∑ j, M.piece j r ^ 2) / M.width r ^ 2)) + κ / 2 * 9 * T ^ 2 * (1 / M.width r ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [← Finset.mul_sum, e]
  have h4 : 0 ≤ w r * (T * (κ / 2 * (1 - (∑ j, M.piece j r ^ 2) / M.width r ^ 2))) :=
    mul_nonneg (hw.1 r) (mul_nonneg hT (mul_nonneg (by positivity) (sub_nonneg.2 h2)))
  have h5 : w r * (κ / 2 * 9 * T ^ 2 * (1 / M.width r ^ 2)) ≤ 1 * (2 / 3 / 2 * 9 * T ^ 2 * (1 / M.width r ^ 2)) := by
    gcongr
  nlinarith

end Model

theorem tiltBound_holds : TiltBound := by
  intro T R n D M τ c ε b₀ l κ ρ w ht h hτ hc hcol hw hw0 hρ hc0 hT hb hW hε hk hl hx hκ hκ2 hκb
  obtain ⟨x, hxd⟩ : ∃ x, x = √ε * (1 + exp (l ^ 2 / 2)) := ⟨_, rfl⟩
  rw [← hxd] at hx ⊢
  have hx0 : 0 < x := hxd ▸ mul_pos (sqrt_pos.2 hε) (by positivity)
  have hx1 : 0 < 1 - x := sub_pos.2 hx
  have hη : 0 < x / (1 - x) := by positivity
  have ha := M.added_nonneg (ρ := ρ) (w := w) hτ hc0 hl
  have hm : ∀ j, 0 ≤ M.mainTerm j τ l κ ρ w := fun j => by
    have hd := Model.discount_pos hτ hw
    have hd1 : 0 ≤ 1 / discount n τ w - 1 := by
      rw [sub_nonneg, le_div_iff₀ hd, one_mul]; exact Model.discount_le_one hτ hw
    have : 0 < ∏ r, M.scale j τ ρ w r ^ w r :=
      Finset.prod_pos fun r _ => rpow_pos_of_pos (M.scale_pos j hτ hw hw0 hρ r) _
    unfold Model.mainTerm; positivity
  have hl' : (1 + 1 / (x / (1 - x))) * (1 + exp (l ^ 2 / 2)) ^ 2 * ε = x := by
    have : (1 + exp (l ^ 2 / 2)) ^ 2 * ε = x ^ 2 := by rw [hxd, mul_pow, sq_sqrt hε.le]; ring
    rw [mul_assoc, this]; field_simp; ring
  have main := Model.pass_le_prod ht
    (ρ := fun j => (1 + x / (1 - x)) * (M.mainTerm j τ l κ ρ w + M.added τ c l ρ w) * exp (R * n / 2 ^ 112))
    (fun j => by have := hm j; positivity) (by positivity) hε.le (hl'.trans_lt hx) hk
    fun j B G hB hj => Model.step j h (M.one_party_tilt j h hτ hc hcol hw hw0 hρ hc0 (hT j) hW hl hκ hκ2 hη) hB hj G
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  have e : ∀ j, (1 + x / (1 - x)) * (M.mainTerm j τ l κ ρ w + M.added τ c l ρ w) * exp (R * n / 2 ^ 112) / (1 - x) =
      (M.mainTerm j τ l κ ρ w + M.added τ c l ρ w) * (exp (R * n / 2 ^ 112) / (1 - x) ^ 2) := fun j => by
    field_simp; ring
  simp_rw [hl', e]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Model.keeps, mul_div_assoc _ (exp _),
    mul_pow, add_assoc]
  refine mul_le_mul_of_nonneg_right (prod_le_pow_of_sum_le (add_pos_of_pos_of_nonneg (exp_pos _) ha)
    (fun j => add_nonneg (hm j) ha) ?_) (by positivity)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  refine add_le_add_left ((Finset.sum_le_sum fun j _ => M.mainTerm_le j h hτ hw hw0 hρ hb hl hκ hκ2 hκb).trans ?_) _
  rw [← Finset.mul_sum, exp_add (_ + _), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (M.sum_shares_le h hw hκ hκ2) (exp_pos _).le

end LowerBounds.Reject.Discrete

import Ogive.Proof.Attempt.Nears
import Common.Tools.Ratio
/-! # From exact scores to the streams of known groups -/
noncomputable section
namespace Ogive
open Classical Function Common Real
open Finset hiding image
open scoped ENNReal
open Rime (Challenge)
open Rime.Constants (Good ec eps)
open AllLive (Filter)
variable {α β : Type}

theorem ec_tight : ec ≤ 1.0001 := by
  have : eps ≤ 1 / 10 ^ 5 := by
    unfold eps; rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by norm_num)
  unfold ec; rw [div_le_iff₀ (by linarith)]; linarith
theorem exp_le_inv {x : ℝ} (h : x < 1) : exp x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add, add_neg_cancel, exp_zero] at this; linarith
theorem holder_numbers {l : ℝ} (l1 : l ≤ 1 / 2 ^ 69) : (2 : ℝ) ^ 200 *
    (exp ((2 ^ 14 - 1) * l) ^ (2 ^ 14 : ℝ)⁻¹ * (ec ^ 2 / 2 ^ 200) ^ (1 - (2 ^ 14 : ℝ)⁻¹)) ≤ 1.01 := by
  have e1 := one_le_ec; have e2 := ec_tight
  have a : exp ((2 ^ 14 - 1) * l) ^ (2 ^ 14 : ℝ)⁻¹ ≤ 1.0001 := by
    rw [← exp_mul]
    refine (exp_le_exp.2 (show _ ≤ 1 / 10 ^ 5 by norm_num at l1 ⊢; linarith)).trans ((exp_le_inv (by norm_num)).trans (by norm_num))
  have b : (ec ^ 2) ^ (1 - (2 ^ 14 : ℝ)⁻¹) ≤ 1.0003 :=
    (rpow_le_self_of_one_le (one_le_pow₀ e1) (by norm_num)).trans (by nlinarith)
  have c : (2 : ℝ) ^ 200 / ((2 : ℝ) ^ 200) ^ (1 - (2 ^ 14 : ℝ)⁻¹) ≤ 1.009 := by
    have p : (0 : ℝ) < 2 ^ 200 := by positivity
    rw [rpow_sub p, rpow_one, div_div_cancel₀ p.ne', rpow_def_of_pos p, log_pow]
    have := log_two_lt_d9
    exact (exp_le_exp.2 (show _ ≤ 0.0085 by norm_num at this ⊢; linarith)).trans ((exp_le_inv (by norm_num)).trans (by norm_num))
  rw [div_rpow (by positivity) (by positivity), ← mul_div_assoc, mul_div_left_comm]
  refine (mul_le_mul (mul_le_mul a b (by positivity) (by norm_num)) c (by positivity) (by norm_num)).trans (by norm_num)
/-- Hölder's inequality at the order 2^14, for a function of at most 2^200 times its mean. -/
theorem mean_le_of_close {P Q : PMF β} {l m : ℝ} (hR : renyi (2 ^ 14) P Q ≤ .ofReal (exp ((2 ^ 14 - 1) * l))) (l1 : l ≤ 1 / 2 ^ 69)
    {f : β → ℝ≥0∞} (hf : ∀ n, f n ≤ .ofReal (2 ^ 200 * m)) (hQ : mean Q f ≤ .ofReal (ec ^ 2 * m)) : mean P f ≤ .ofReal (1.01 * m) := by
  rcases le_or_gt m 0 with m0 | m0
  · refine (mean_le _ fun n _ => (hf n).trans_eq (ENNReal.ofReal_of_nonpos ?_)).trans zero_le
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) m0
  have e1 := one_le_ec
  have T0 : (0 : ℝ) < 2 ^ 200 * m := by positivity
  set T := ENNReal.ofReal (2 ^ 200 * m) with hT
  have t0 : T ≠ 0 := (ENNReal.ofReal_pos.2 T0).ne'
  have t1 : T ≠ ⊤ := ENNReal.ofReal_ne_top
  have h := mean_le_renyi (a := 2 ^ 14) (by norm_num) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR) (φ := fun n => T⁻¹ * f n) fun n =>
    (mul_le_mul_right (hf n) _).trans_eq (ENNReal.inv_mul_cancel t0 t1)
  rw [mean_mul, mean_mul, ENNReal.inv_mul_le_iff t0 t1] at h
  have q : T⁻¹ * mean Q f ≤ .ofReal (ec ^ 2 / 2 ^ 200) := by
    rw [ENNReal.inv_mul_le_iff t0 t1, hT, ← ENNReal.ofReal_mul T0.le]
    exact hQ.trans_eq (congrArg _ (by field_simp))
  refine h.trans ((mul_le_mul_right (mul_le_mul' (ENNReal.rpow_le_rpow hR (by norm_num)) (ENNReal.rpow_le_rpow q (by norm_num))) _).trans ?_)
  rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), hT,
    ← ENNReal.ofReal_mul T0.le, mul_right_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (holder_numbers l1) m0.le)

theorem mean_each_two (p : PMF α) {a b : Fin 3} (h : a ≠ b) (F : α → α → ℝ≥0∞) :
    mean (each 3 fun _ => p) (fun x => F (x a) (x b)) = mean p fun u => mean p (F u) := by
  rw [mean_each_update _ a]
  refine mean_congr _ fun u _ => ?_
  simp only [update_self, update_of_ne h.symm]
  rw [mean_each_update _ b]
  simp only [update_self, mean_const]

namespace Draws
variable (D : Draws) (ρ : Row) (A : Mat) (c : Challenge) (X : Pair)
/-- The coins of one known group, whether its draws pass, and its count. -/
def both : PMF (D.Coins × Option D.Noise) := do pure (← D.coins, ← D.noise)
def Fine (x : D.Coins × Option D.Noise) : Prop := (D.nonce A x.1).isSome ∧ x.2.isSome
def countOf (x : D.Coins × Option D.Noise) : ℤ := x.2.elim 0 fun ξ => D.count ξ ((D.nonce A x.1).getD 0) c X
/-- The law of this count with the samplers, and with exact draws. -/
def counted : PMF ℤ := (D.nonceLaw A).bind fun y => D.countLaw y c X
def _root_.Ogive.Row.counted : PMF ℤ := (ρ.exactNonce A).bind fun y => ρ.exactCount y c X
theorem mean_both (φ : ℤ → ℝ≥0∞) :
    mean D.both (fun x => if D.Fine A x then φ (D.countOf A c X x) else 0) ≤ mean (D.counted A c X) φ := by
  have one (y : Pair) : mean D.noise (fun ξ => if ξ.isSome then φ (ξ.elim 0 fun ξ => D.count ξ y c X) else 0) ≤ mean (D.countLaw y c X) φ := by
    rw [countLaw, mean_map']
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left' ((mean_ind D.noise (·.isSome)).ge.trans (mean_ind_le_one _ _)))
    rw [mul_mean_given]; congr!
  rw [counted, mean_bind]
  refine le_trans ?_ (mul_le_of_le_one_left' (PMF.coe_le_one (Option.isSome <$> (D.nonce A <$> D.coins)) true))
  rw [nonceLaw, RimeCapped.mul_mean_sure]
  refine le_trans ?_ ((RimeCapped.mean_option (D.nonce A <$> D.coins) fun o => o.elim 0 fun y => mean (D.countLaw y c X) φ).trans
    (by simp)).le
  simp only [both, mean_bind', mean_pure', mean_map']
  refine mean_mono _ fun z _ => ?_
  rcases e : D.nonce A z with _ | y
  · simp [Fine, e]
  · simpa [Fine, countOf, e] using one y
variable {D ρ A X} {δp δn δc εE : ℝ}
theorem counted_close (N : D.Near ρ δp δn) (S : D.Scores ρ δc εE) (hA : Good A) {o} (ho : Filter (sampleInBall o)) (hX : ρ.Passes X) :
    renyi (2 ^ 14) (D.counted A (sampleInBall o) X) (ρ.counted A (sampleInBall o) X) ≤ .ofReal (exp ((2 ^ 14 - 1) * (δn + δc))) := by
  rw [mul_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  refine (renyi_bind_le_mul (by norm_num) _ _ fun y hy => ?_).trans (mul_le_mul_left (N.nonce A hA).2 _)
  obtain ⟨z, hz⟩ := N.drawn hy
  exact (S.count.2 A z y o X hz ho hX).2
end Draws
theorem counted_le (j : Joints) (sh : Shorts) {ρ : Row} {κ} (F : Three.Fit ρ κ) {A} (hA : Good A) {o} (ho : Filter (sampleInBall o))
    {X} (hX : ρ.Passes X) : RatioLe (.ofReal ec) (ρ.counted A (sampleInBall o) X) ρ.single := fun n => by
  have c0 : (Fintype.card ρ.Value : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  calc _ = ∑ v, mean (ρ.exactNonce A) fun y => ind (ρ.value (image A y) = v) * ρ.exactCount y (sampleInBall o) X n := by
        rw [← mean_sum]
        exact (RimeCapped.bind_apply' ..).trans (mean_congr _ fun y _ => by simp [ind])
    _ ≤ ∑ _v : ρ.Value, .ofReal ec * (Fintype.card ρ.Value : ℝ≥0∞)⁻¹ * ρ.single n := sum_le_sum fun v _ =>
        j ρ A _ X v n F.wide F.grid hA F.B_pos (sh ρ X o (lt_trans (by norm_num) F.wide) hX ho)
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_comm (ENNReal.ofReal ec), mul_assoc, ← mul_assoc,
          ENNReal.mul_inv_cancel c0 (ENNReal.natCast_ne_top _), one_mul]

theorem Three.streams_of (j : Joints) (sh : Shorts) (sp : Three.Shapes) (su : Sums) : Three.Streams := by
  intro Γ κ δ F N A r s k o f m hA ck one ho hf hm
  obtain ⟨-, e, tr⟩ := sp Γ k
  have e : Three.hiddenSet k.1 = {Three.last k.1} := e.resolve_right fun u => by simp [u] at one
  generalize Three.last k.1 = l at e
  have hid (g) : Three.Hidden k.1 g ↔ g = l := by rw [← mem_singleton, ← e]; simp [Three.hiddenSet]
  obtain ⟨a, b, ab, cover⟩ : ∃ a b : Fin 3, a ≠ b ∧ ∀ g, g ≠ l ↔ g = a ∨ g = b :=
    (by decide : ∀ l : Fin 3, ∃ a b : Fin 3, a ≠ b ∧ ∀ g, g ≠ l ↔ g = a ∨ g = b) l
  set c := sampleInBall o
  set X := Three.triple (update r Γ.u 0) k.1
  have pass (g) (h : g = a ∨ g = b) : Γ.ρ.Passes (X g) := by
    rw [show X g = _ from (tr r s).1 g (mt (hid g).1 ((cover g).2 h))]; exact ck k.1 k.2 g
  have split (x : Three.Known Γ) : (if Three.Sound A k.1 x then f (Three.knownCount A r k.1 x c) else 0) =
      if Γ.D.Fine A (x a) then (if Γ.D.Fine A (x b) then f (Γ.D.countOf A c (X a) (x a) + Γ.D.countOf A c (X b) (x b)) else 0) else 0 := by
    have s1 : Three.Sound A k.1 x ↔ Γ.D.Fine A (x a) ∧ Γ.D.Fine A (x b) := by
      simp only [Three.Sound, hid, ← ne_eq, cover, forall_eq_or_imp, forall_eq, Draws.Fine]
    have s2 : univ.filter (¬ Three.Hidden k.1 ·) = {a, b} := by ext g; simpa [hid] using cover g
    rw [← ite_and, s1, Three.knownCount, s2, sum_pair ab]; congr!
  refine (mean_congr _ fun x _ => split x).trans_le ((mean_each_two Γ.D.both ab fun u v => if Γ.D.Fine A u then (if Γ.D.Fine A v then
    f (Γ.D.countOf A c (X a) u + Γ.D.countOf A c (X b) v) else 0) else 0).trans_le ?_)
  let two (p : Pair → PMF ℤ) : PMF ℤ := (p (X a)).bind fun n => (p (X b)).map (n + ·)
  refine le_trans ?_ (mean_le_of_close (P := two (Γ.D.counted A c)) (Q := two (Γ.ρ.counted A c)) (l := 2 * (δ.nonce + δ.count)) ?_
    (by have := N.2.2; norm_num at this ⊢; linarith) hf ?_)
  · simp only [two, mean_bind, mean_map]
    refine le_trans (mean_mono _ fun u _ => ?_) (Γ.D.mean_both A c (X a) _)
    split_ifs
    · exact Γ.D.mean_both A c (X b) fun n => f (_ + n)
    · exact (mean_const ..).le
  · rw [two_mul, mul_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
    exact (renyi_bind_le_mul (by norm_num) _ _ fun n _ => (renyi_map (by norm_num) _ _ _).trans
      (Draws.counted_close N.1 N.2.1 hA ho (pass b (.inr rfl)))).trans
      (mul_le_mul_left (Draws.counted_close N.1 N.2.1 hA ho (pass a (.inl rfl))) _)
  · have e0 : 0 ≤ ec := zero_le_one.trans one_le_ec
    refine (((counted_le j sh F hA ho (pass a (.inl rfl))).bind fun n _ =>
      (counted_le j sh F hA ho (pass b (.inr rfl))).map (n + ·)).mean_le f).trans ?_
    rw [mean_bind, sq, ENNReal.ofReal_mul (mul_nonneg e0 e0), ENNReal.ofReal_mul e0]
    simp only [mean_map]
    exact mul_le_mul_right ((su Γ.ρ f).2.1.ge.trans hm) _
end Ogive

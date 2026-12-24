import MoulinTables.Proof.Two.Honest.Reach
import MoulinTables.Proof.Honest.Pass

/-! # The verdict passes often, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Honest
open Common Common.KeyOnly Finset Function Classical Real
open MoulinCores (Chal bits)
open MoulinTables.Honest (kept kept_nonneg mean_kept)
open scoped ENNReal
variable {r : Row} {m p' : ℕ} {s : Pair} {c : Chal}

/-- For one value `v`, the chance over the coin and the hidden `υ`. -/
theorem pass_at (hv : Verdict) (fits : Fits r m p') (hc : Fit c) (hν : ShortShift (shift c s)) (t : Attempt r m) (small : t.Small c) (ht : t.True s)
    (v : Fm m) : .ofReal (0.999 * exp (-r.level - widest r m p') * kept r (widest r m p') (logRatio r (shift c s) t.x)) ≤
      mean (unif (Piece r m)) fun d => mean r.coin fun E => ind ((t.at c v d E).Passes (arc r p' v)) := by
  obtain ⟨-, ⟨r0, -⟩, h⟩ := hv r m p' s c t v fits hc hν small ht
  set rate := t.rate p' c v
  set θ := logRatio r (shift c s) t.x
  set low := exp (-r.level - widest r m p')
  have l0 : 0 < low := exp_pos _
  obtain ⟨ε0, ε1⟩ := test_small r
  have f (x : ℝ) (hx : 0 ≤ x) : 0.999 * low * x ≤ rate * x * (1 - bits r.testBits) := by
    have : 0.999 * low ≤ rate * (1 - bits r.testBits) := by nlinarith
    nlinarith
  have e : (mean (unif (Piece r m)) fun d => mean r.coin fun E => ind ((t.at c v d E).Passes (arc r p' v))) =
      (do pure (← unif (Piece r m), ← r.coin) : PMF (Piece r m × ℕ × ℕ)).toOuterMeasure {y | (t.at c v y.1 y.2).Passes (arc r p' v)} := by
    rw [← mean_ind]; simp only [mean_bind', mean_pure', Set.mem_ofPred_eq]
  rw [e]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  unfold kept
  split_ifs with k
  · obtain ⟨-, b, c'⟩ := h k.1
    rcases le_total θ (r.level - bits 15) with t | t
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans ((f _ (exp_pos _).le).trans (b t))
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ((f _ (exp_pos _).le).trans (c' t k.2))
  · rw [mul_zero]; exact ENNReal.toReal_nonneg

/-- The same chance over all hidden draws of an attempt. -/
theorem pass_hidden (hv : Verdict) (fits : Fits r m p') (hc : Fit c) (hν : ShortShift (shift c s)) (x : Pair) (known υ : Fin m → Piece r m)
    (small : ∀ e, Cover.Small ⟨known, υ, e⟩ c) :
    .ofReal (0.999 * exp (-r.level - widest r m p') * kept r (widest r m p') (logRatio r (shift c s) x)) ≤
      mean (unif (Piece r m)) fun h => mean (unif (Piece r m)) fun d => mean r.coin fun E => mean (unif Dial) fun o => mean (unif (Vec 5 Fq)) fun μ =>
        let t : Attempt r m := { made s x known υ h (o - E.1 - (∑ U, (known U).turn (υ U) + h.turn d)) μ with dither := d, coin := E }
        ind (t.Passes (arc r p' (t.value c))) := by
  let T (h : Piece r m) (e : Dial) (d : Piece r m) (E : ℕ × ℕ) : Attempt r m := { made s x known υ h e 0 with dither := d, coin := E }
  have one (h d : Piece r m) (E : ℕ × ℕ) : (mean (unif Dial) fun o => mean (unif (Vec 5 Fq)) fun μ =>
      let t : Attempt r m := { made s x known υ h (o - E.1 - (∑ U, (known U).turn (υ U) + h.turn d)) μ with dither := d, coin := E }
      ind (t.Passes (arc r p' (t.value c)))) = mean (unif Dial) fun e => ind ((T h e d E).Passes (arc r p' ((T h e d E).value c))) := by
    rw [← mean_unif_equiv (Equiv.subRight ((E.1 : Dial) + (∑ U, (known U).turn (υ U) + h.turn d)))
      fun e => ind ((T h e d E).Passes (arc r p' ((T h e d E).value c)))]
    refine congrArg _ (funext fun o => ?_)
    simp only [T, Attempt.Passes, Attempt.cell, Attempt.value, made, Equiv.subRight_apply, sub_sub, mean_const]
  simp only [one]
  rw [mean_unif_prod]
  refine le_mean _ fun h₁ _ => ?_
  rw [mean_unif_prod]
  refine le_mean _ fun h₂ _ => ?_
  simp only [mean_comm r.coin (unif Dial), mean_comm (unif (Piece r m)) (unif Dial)]
  rw [mean_comm (unif (Fm m)) (unif Dial)]
  refine le_mean _ fun e _ => ?_
  let t := made s x known υ (h₁, h₂, 0) e 0
  have two (d : Piece r m) : (mean (unif (Fm m)) fun a => mean r.coin fun E => ind ((T (h₁, h₂, a) e d E).Passes (arc r p' ((T (h₁, h₂, a) e d E).value c)))) =
      mean (unif (Fm m)) fun v => mean r.coin fun E => ind ((t.at c v d E).Passes (arc r p' v)) := by
    rw [← mean_unif_equiv (Equiv.subRight (t.part c + t.hidden.share d c))]
    refine congrArg _ (funext fun v => congrArg _ (funext fun E => ?_))
    have : T (h₁, h₂, Equiv.subRight (t.part c + t.hidden.share d c) v) e d E = t.at c v d E := by
      rw [Equiv.subRight_apply, ← sub_sub]; rfl
    rw [this, at_value]
  rw [mean_comm (unif (Fm m)) (unif (Piece r m))]
  simp only [two]
  rw [mean_comm (unif (Piece r m)) (unif (Fm m))]
  exact le_mean _ fun v _ => pass_at hv fits hc hν t (small _) (made_true ..) v

theorem third (h : widest r m p' ≤ r.mostWide) : 1 / 3 ≤ 0.99 * exp (-r.level - widest r m p') := by
  obtain ⟨-, l1, l2⟩ := level_mem r
  have a : r.level + r.mostWide ≤ 1.0322 := by
    cases r <;> simp only [Row.mostWide] <;> first | linarith | linarith [l2 nofun]
  have : (1 - 0.0323 : ℝ) ^ 32 ≤ exp (-0.0323) ^ 32 := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-0.0323 : ℝ)]) _
  rw [← exp_nat_mul] at this
  have b : (0.34 : ℝ) ≤ exp (-r.level - widest r m p') := le_trans (by norm_num) (this.trans (exp_le_exp.2 (by push_cast; linarith)))
  linarith

end MoulinTables.Two.Honest

namespace MoulinTables.Two
open Common Common.KeyOnly Function Real
open MoulinCores (bits)
open MoulinTables.Honest (kept kept_nonneg mean_kept)
open scoped ENNReal
open Honest in
theorem passRate (hv : Verdict) (hk : KnownErrors) (hs : Shifts) (ht : TableBounds) : PassRate := by
  intro p key c known ok h1 h2 hkey hc least
  have hν := hs key.2 c h1 h2 hkey hc
  have fits := ok.sizes.2.1
  obtain ⟨υ₀, h₀⟩ := exists_small hk hc known
  have wide := (hv _ _ _ key.2 c (made key.2 0 known υ₀ 0 0 0) 0 fits hc hν (h₀ _) (made_true ..)).1
  refine ⟨third wide, ?_⟩
  set low := exp (-p.row.level - widest p.row p.seeds p.digit)
  have l0 : 0 < low := exp_pos _
  have small : ENNReal.ofReal 0.999 ≤ mean (unif (Fin p.seeds → Piece p.row p.seeds)) fun υ => ind (Cover.Small ⟨known, υ, 0⟩ c) := by
    have a := mean_ind_add_not (unif (Fin p.seeds → Piece p.row p.seeds)) fun υ => Cover.Small ⟨known, υ, 0⟩ c
    have b := (hk _ _ c hc).1 known 0
    rw [← mean_ind] at b
    obtain ⟨b0, b1⟩ := bits_small (x := 340) (by norm_num)
    have := a.ge.trans (add_le_add_right b _)
    rw [← tsub_le_iff_right, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ b0.le] at this
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans this
  rw [← mean_ind]
  simp only [Vault.answer, map_bind, map_pure, mean_bind', mean_pure', Vault.Passes, update_self]
  calc _ ≤ ENNReal.ofReal (0.999 * (0.999 * low)) * .ofReal 0.999 := by
        rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (by simp only [least]; nlinarith)
    _ ≤ mean p.row.table fun x => .ofReal (0.999 * (0.999 * low)) *
          .ofReal (kept p.row (widest p.row p.seeds p.digit) (logRatio p.row (shift c key.2) x)) := by
        rw [mean_mul]; exact mul_le_mul_right (mean_kept ht p.row hν wide) _
    _ ≤ _ := mean_mono _ fun x _ => ?_
  set K := kept p.row (widest p.row p.seeds p.digit) (logRatio p.row (shift c key.2) x)
  have K0 : 0 ≤ K := kept_nonneg ..
  calc _ = ENNReal.ofReal (0.999 * low * K) * .ofReal 0.999 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ mean (unif (Fin p.seeds → Piece p.row p.seeds)) fun υ => .ofReal (0.999 * low * K) * ind (Cover.Small ⟨known, υ, 0⟩ c) := by
        rw [mean_mul]; exact mul_le_mul_right small _
    _ ≤ _ := mean_mono _ fun υ _ => ?_
  by_cases h : Cover.Small ⟨known, υ, 0⟩ c
  · rw [ind_pos h, mul_one]; exact pass_hidden hv fits hc hν x known υ fun _ => h
  · rw [ind_neg h, mul_zero]; exact zero_le

end MoulinTables.Two

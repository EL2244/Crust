import Moulin.Proof.Rates
import Block.Controls.Proof.Needed
import Common.Tools.GaussTail
/-! # Lower bounds on the chances of single events -/
noncomputable section
namespace Block.Controls
open Common Moulin MoulinUnaided Moulin.Rates Finset Classical Function
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open scoped ENNReal

theorem half_of {α : Type} {p : PMF α} {E : α → Prop} (h : mean p (fun a => ind ¬ E a) ≤ 1 / 2) : 1 ≤ 2 * mean p fun a => ind (E a) := by
  have := (mean_ind_add_not p E).ge.trans (add_le_add_right h _)
  replace this := (ENNReal.add_halves 1).trans_le this
  have := mul_le_mul_right ((ENNReal.add_le_add_iff_right (show (1 : ℝ≥0∞) / 2 ≠ ⊤ by simp)).1 this) 2
  rwa [ENNReal.mul_div_cancel (by simp) (by simp)] at this

/-! ## Key generation -/
theorem wide_tail {n : ℕ} (hn : n ≤ 1280) : mean (IdealSigner.wide n) (fun a => ind ¬ ∀ k, |a k| < 2 ^ 42) ≤ 1 / 4 := by
  have w : wideWidth ^ 2 = 13.2 ^ 2 * 89921971422221299353 := by
    rw [wideWidth, Sampler.spread, mul_pow, Real.sq_sqrt (List.sum_nonneg (by simp))]
    simp [Sampler.weights, List.range', Sampler.w]; norm_num
  have w0 : wideWidth ≠ 0 := fun e => by rw [e] at w; norm_num at w
  have one : mean (gauss wideWidth) (fun x => ind ((2 : ℝ) ^ 42 ≤ |(x : ℝ)|)) ≤ .ofReal (1 / 5120) := by
    refine (Gauss.tail_abs w0 (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have : Real.exp (-((2 : ℝ) ^ 42) ^ 2 / (2 * wideWidth ^ 2)) ≤ Real.exp (-(4 * 32)) := Real.exp_le_exp.2 (by rw [w]; norm_num)
    have e : (33 : ℝ) ^ 4 ≤ Real.exp (4 * 32) := by
      rw [show (4 : ℝ) * 32 = (4 : ℕ) * 32 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 32]) 4
    rw [Real.exp_neg] at this
    have := this.trans (inv_anti₀ (by norm_num) e)
    linarith
  refine (mean_ind_mono _ (E' := fun a => ∃ k ∈ univ, (2 : ℝ) ^ 42 ≤ |(a k : ℝ)|) fun a _ h => ?_).trans ((mean_ind_exists_le ..).trans ?_)
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, mem_univ _, by exact_mod_cast not_lt.1 hk⟩
  refine (sum_le_card_nsmul _ _ _ fun k _ => (Gauss.mean_each_coord _ k fun x : ℤ => ind ((2 : ℝ) ^ 42 ≤ |(x : ℝ)|)).trans_le one).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    show (1 : ℝ≥0∞) / 4 = .ofReal (1 / 4) by simp]
  have : (n : ℝ) ≤ 1280 := by exact_mod_cast hn
  exact ENNReal.ofReal_le_ofReal (by linarith)
theorem keying_chance (M : PMF Auth) : 1 ≤ (2 : ℕ) * mean (Keying.law M) (fun x => ind (Short x)) ∧
    1 ≤ (2048 * 2 : ℕ) * mean (Keying.law M) fun x => ind (Inner x.κ ∧ Short x) := by
  have a : 1 ≤ 2 * mean (IdealSigner.wide _) fun a : Vec 5 ℤ => mean (IdealSigner.wide 21) fun b => ind ((∀ k, |a k| < 2 ^ 42) ∧ ∀ l, |b l| < 2 ^ 42) := by
    have := half_of (p := (IdealSigner.wide (5 * 256)).bind fun a => (IdealSigner.wide 21).map (a, ·))
      (E := fun w => (∀ k, |w.1 k| < 2 ^ 42) ∧ ∀ l, |w.2 l| < 2 ^ 42) (by
        refine (mean_ind_mono _ fun w _ => not_and_or.1).trans ((mean_ind_or_le ..).trans ?_)
        simp only [mean_bind, mean_map, mean_const]
        exact (add_le_add (wide_tail le_rfl) (wide_tail (by decide))).trans_eq (by
          rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_div_assoc, mul_one, ← mul_one 2, mul_assoc, one_mul,
            ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]))
    simpa only [mean_bind, mean_map] using this
  simp only [Keying.law, mean_bind', mean_pure', mean_const, Short, ind_and (Inner _), mean_mul, mean_mul_const, mean_unif_prod]
  exact ⟨a, by rw [Nat.cast_mul, mul_mul_mul_comm]; exact one_le_mul inner_chance a⟩

/-! ## The test rejects -/
theorem accepts_window {ρ v r} (h : Accepts ρ v r) : ρ.lo ≤ (v - r).val ∧ (v - r).val < ρ.hi := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hr := ZMod.val_lt r
  have hP : Moulin.P = 16476570255361 := rfl
  set first := 2 ^ 37 * (r.val / 2 ^ 37) with hf; set last := min (first + 2 ^ 37) Moulin.P - 1 with hl
  have fl : first ≤ r.val ∧ r.val ≤ last ∧ last < Moulin.P := by omega
  have e (n : ℕ) (h : n ≤ last) : (v - (n : Fp)).val = ((v - (last : Fp)).val + (last - n)) % 16476570255361 := by
    rw [show v - (n : Fp) = v - (last : Fp) + ((last - n : ℕ) : Fp) by rw [Nat.cast_sub h]; ring, ZMod.val_add, ZMod.val_cast_of_lt (by omega)]
  have a := e first (by omega); have b := e r.val fl.2.1; have := ZMod.val_lt (v - (last : Fp))
  rw [ZMod.natCast_zmod_val] at b
  omega
omit kit [NeZero kit.m] in
/-- The thresholds on lines. -/
def cut : Fin 13 → ℕ := lines18.threshold
theorem noise_range (K : Lined) (u : Coin) {t a b : ℕ} (h₁ : ((if (u.1 11).val < cut 11 then 1 else 0) + if (u.1 11).val < cut 12 then 1 else 0) = t)
    (h₂ : (if (u.1 10).val < cut 10 then 1 else 0) = a) (h₃ : (if (u.1 9).val < cut 9 then 1 else 0) = b) :
    2 ^ 42 * t + 2 ^ 41 * a + 2 ^ 40 * b ≤ noise u ∧ noise u ≤ 2 ^ 42 * t + 2 ^ 41 * a + 2 ^ 40 * b + (2 ^ 40 + 2 ^ 33) := by
  let d (i : Fin 11) : ℕ := if (u.1 i.castSucc).val < cut (i.castLE (by decide)) then 1 else 0
  have e : noise u = ∑ i : Fin 9, 2 ^ (31 + i.val) * d i.castSucc.castSucc + 2 ^ 40 * b + 2 ^ 41 * a + 2 ^ 42 * t + ∑ j, 2 ^ (j.val % 31) * (u.2 j).toNat := by
    rw [← h₁, ← h₂, ← h₃, noise, K.th, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl
  have x : ∑ i : Fin 9, 2 ^ (31 + i.val) * d i.castSucc.castSucc ≤ 2 ^ 40 := (sum_le_sum fun i _ =>
    Nat.mul_le_mul_left _ (show d _ ≤ 1 by unfold d; split_ifs <;> decide)).trans (by decide +kernel)
  have y : ∑ j : Fin 124, 2 ^ (j.val % 31) * (u.2 j).toNat ≤ 2 ^ 33 := (sum_le_sum fun j _ =>
    Nat.mul_le_mul_left _ (Bool.toNat_le _)).trans (by decide +kernel)
  omega
theorem reject_chance (K : Lined) (L r : Fp) : 1 ≤ (160 : ℕ) * mean (unif Coin) fun u => ind ¬ Accepts row (L + noise u + r) r := by
  have go (a b : Fin 12 → ℕ) (hb : ∀ k, b k ≤ 2 ^ 46) (h : (2 ^ 46) ^ 12 ≤ 160 * ∏ k, (b k - a k)) (B : ℕ)
      (hE : ∀ u : Coin, (∀ k, a k ≤ (u.1 k).val ∧ (u.1 k).val < b k) → B ≤ noise u ∧ noise u ≤ B + (2 ^ 40 + 2 ^ 33))
      (out : ∀ E, B ≤ E → E ≤ B + (2 ^ 40 + 2 ^ 33) → ¬ (1348691429588 ≤ (L.val + E) % Moulin.P ∧ (L.val + E) % Moulin.P < 10692616742653)) :
      1 ≤ (160 : ℕ) * mean (unif Coin) fun u => ind ¬ Accepts row (L + noise u + r) r := by
    refine (box_lower (i := inferInstance) a b hb h).trans (mul_le_mul_right ?_ _)
    rw [mean_unif_prod]
    refine mean_mono _ fun u _ => le_mean _ fun w _ => ind_mono fun i acc => out _ (hE (u, w) i).1 (hE (u, w) i).2 ?_
    have := accepts_window acc
    rw [add_sub_cancel_right, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod] at this
    exact ⟨K.lo.1.trans this.1, this.2.trans_le K.hi.2⟩
  have := ZMod.val_lt L
  have o : cut 12 < cut 11 := by decide
  have rg (u : Coin) {a b : Fin 12 → ℕ} (h : ∀ k, a k ≤ (u.1 k).val ∧ (u.1 k).val < b k) := And.intro (h 9) (And.intro (h 10) (h 11))
  by_cases c₁ : L.val ≤ 5715241389945
  · refine go ![0, 0, 0, 0, 0, 0, 0, 0, 0, cut 9, 0, 0] (fun k => if k = 10 then cut 10 else if k = 11 then cut 12 else 2 ^ 46)
      (by decide +kernel) (by decide +kernel) (2 ^ 42 * 2 + 2 ^ 41 * 1 + 2 ^ 40 * 0) (fun u h => ?_) fun E _ _ => by unfold Moulin.P at *; omega
    have := rg u h; simp at this
    exact noise_range K u (by rw [if_pos (by omega), if_pos (by omega)]) (if_pos (by omega)) (if_neg (by omega))
  by_cases c₂ : L.val ≤ 11212799528825
  · refine go ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, cut 10, cut 12] (fun k => if k = 9 then cut 9 else if k = 11 then cut 11 else 2 ^ 46)
      (by decide +kernel) (by decide +kernel) (2 ^ 42 * 1 + 2 ^ 41 * 0 + 2 ^ 40 * 1) (fun u h => ?_) fun E _ _ => by unfold Moulin.P at *; omega
    have := rg u h; simp at this
    exact noise_range K u (by rw [if_pos (by omega), if_neg (by omega)]) (if_neg (by omega)) (if_pos (by omega))
  · refine go ![0, 0, 0, 0, 0, 0, 0, 0, 0, cut 9, cut 10, cut 11] (fun _ => 2 ^ 46)
      (by decide +kernel) (by decide +kernel) (2 ^ 42 * 0 + 2 ^ 41 * 0 + 2 ^ 40 * 0) (fun u h => ?_) fun E _ _ => by unfold Moulin.P at *; omega
    have := rg u h; simp at this
    exact noise_range K u (by rw [if_neg (by omega), if_neg (by omega)]) (if_neg (by omega)) (if_neg (by omega))
end Block.Controls

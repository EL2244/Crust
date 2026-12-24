import Ml87.Glaze.Game.Proof.Signing.SplitTails
import Ml87.Glaze.Common.Tools.ChallengeLaw
import Common.Tools.ChallengeMomentBase
import Ml87.Glaze.Common.Tools.RoundingCount
-- A copy of `Glaze.Game.Proof.Signing.RangeTail` at the constants of ML-DSA-87.
/-! # The tail of fractions, challenge and noise at one place -/
noncomputable section
namespace Glaze.Game.Signing.Range
open Common hiding Vec
open Common.KeyOnly Common.Subgaussian JointTest Classical Real
open Finset hiding image pi
open scoped ENNReal

theorem uniform_eq_map {α β : Type} [Fintype α] [Nonempty α] {f : α → β} (inj : Function.Injective f) (G : Finset β) (hG : ∀ b, b ∈ G ↔ ∃ a, f a = b)
    (some : G.Nonempty) : PMF.uniformOfFinset G some = (Common.unif α).map f := by
  ext b
  rw [PMF.uniformOfFinset_apply]
  split_ifs with h
  · obtain ⟨a, rfl⟩ := (hG b).1 h
    rw [map_apply_of_unique _ f rfl fun x e => inj e, unif_apply, show G = univ.map ⟨f, inj⟩ from Finset.ext fun b => by simp [hG], card_map, card_univ]
  · rw [PMF.map_apply, ENNReal.tsum_eq_zero.2 fun a => if_neg fun e => h ((hG b).2 ⟨a, e.symm⟩)]
/-- A value below `q - 1` from its cell and two digits of its fraction. -/
def ofDigits (p : Fin 2048 × Fin 1023 × Fin 4) : Fq := (4092 * p.1 + 4 * p.2.1 + p.2.2 : ℕ)
theorem val_ofDigits (p) : (ofDigits p).val = 4092 * p.1 + 4 * p.2.1 + p.2.2 := ZMod.val_cast_of_lt (by unfold q; omega)
theorem inside_digits : inside = (Common.unif (Fin (8 * 256) → Fin 2048 × Fin 1023 × Fin 4)).map fun v i => ofDigits (v i) := by
  have m : (-1 : Fq).val = 8380416 := ZMod.val_neg_one 8380416
  have inj : Function.Injective ofDigits := fun a b e => by
    have := congrArg ZMod.val e
    rw [val_ofDigits, val_ofDigits] at this
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have onto (a : Fq) : a ≠ -1 ↔ ∃ p, ofDigits p = a := by
    refine ⟨fun h => ?_, fun ⟨p, e⟩ c => ?_⟩
    · have l : a.val < 8380417 := ZMod.val_lt a
      have n : a.val ≠ 8380416 := fun e => h (ZMod.val_injective _ (e.trans m.symm))
      refine ⟨(⟨a.val / 4092, by omega⟩, ⟨a.val % 4092 / 4, by omega⟩, ⟨a.val % 4092 % 4, by omega⟩), ZMod.val_injective _ ?_⟩
      rw [val_ofDigits]
      dsimp only
      omega
    · have := val_ofDigits p
      rw [e, c, m] at this
      omega
  rw [Proof.inside_eq 0 (Proof.good_nonempty 0)]
  refine uniform_eq_map (fun _ _ e => funext fun i => inj (congrFun e i)) _ (fun w => ?_) _
  rw [Proof.mem_good]
  simp only [onto, funext_iff]
  exact skolem
theorem proxy_fin {n m : ℕ} [NeZero n] (hn : n = 2 * m + 1) : Proxy1 (Common.unif (Fin n)) (fun a => (a : ℝ) - m) (n ^ 2 / 12) := fun l => by
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  rw [mean_unif, Fintype.card_fin, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (exp_pos _).le, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos n0, ← sum_range fun a => exp (l * ((a : ℝ) - m))]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀' n0).2 ((sum_centred_le hn _).trans_eq (by congr 2; ring)))
/-- The fraction of a value in its cell, centred, up to the last two bits. -/
def frac (a : Fq) : ℤ := 4 * ((a.val % 4092 / 4 : ℕ) - 511)
theorem proxy_frac (i) : Proxy1 inside (fun w => frac (w i)) (4092 ^ 2 / 12) := fun l => by
  have e (p) : (frac (ofDigits p) : ℝ) = 4 * (p.2.1 - (511 : ℕ)) := by
    rw [frac, val_ofDigits, show (4092 * p.1 + 4 * p.2.1 + p.2.2 : ℕ) % 4092 / 4 = p.2.1 by omega]
    push_cast; rfl
  rw [inside_digits, mean_map, Proof.mean_unif_place i fun p => .ofReal (exp (l * frac (ofDigits p)))]
  simp only [e, mean_unif_prod, mean_const, ← mul_assoc]
  exact (proxy_fin (n := 1023) (m := 511) rfl _).trans_eq (by congr 2; push_cast; ring)
theorem proxy_fracs {ι : Type} [Fintype ι] (i) :
    Proxy1 (pi fun _ : ι => inside) (fun w => ∑ l, frac (w l i)) (Fintype.card ι * (4092 ^ 2 / 12)) := fun l => by
  have := (proxy_frac i).pi (ι := ι) fun _ => l
  rw [sum_const, card_univ, nsmul_eq_mul] at this
  simp only [mul_sum]
  exact this.trans_eq (by congr 2; ring)

/-- The uniform distribution on the challenge set. -/
abbrev onBall : PMF Chal := PMF.uniformOfFinset Ball Ball_nonempty
theorem proxy_ball (t : Common.Vec 8 ℤ) (h : ∀ i, |t i| ≤ 4096) (i) : Proxy1 onBall (fun c => (scale c t i : ℤ)) (60 * 4096 ^ 2) := fun l => by
  obtain ⟨τ, hτ, e⟩ : ∃ τ : Fin 256 → ℝ, (∀ m, τ m ^ 2 ≤ l ^ 2 * 4096 ^ 2) ∧ ∀ c : Chal, l * (scale c t i : ℤ) = ∑ m, c m * τ m := by
    refine ⟨fun m => l * (if i.modNat - m ≤ i.modNat then 1 else -1) * t (finProdFinEquiv (i.divNat, i.modNat - m)), fun m => ?_, fun c => ?_⟩
    · have a : |(t (finProdFinEquiv (i.divNat, i.modNat - m)) : ℝ)| ≤ 4096 := by exact_mod_cast h _
      have b := pow_le_pow_left₀ (abs_nonneg _) a 2
      rw [sq_abs] at b
      rw [mul_pow, mul_pow, show ((if i.modNat - m ≤ i.modNat then 1 else -1 : ℝ)) ^ 2 = 1 by split_ifs <;> norm_num, mul_one]
      gcongr
    · rw [scale, ringMul, Int.cast_sum, mul_sum, ← (Equiv.subLeft i.modNat).sum_comp]
      refine sum_congr rfl fun m _ => ?_
      simp only [Equiv.subLeft_apply, sub_sub_cancel, Int.cast_id]
      split_ifs <;> push_cast <;> ring
  have s : ∑ c ∈ Ball, exp (∑ m, c m * τ m) ≤ #Ball * exp (60 * 4096 ^ 2 * l ^ 2 / 2) := by
    rw [card_Ball, Challenge.ball_eq, Challenge.sum_ball_exp, Nat.cast_mul, mul_comm (Nat.choose 256 60 : ℝ), mul_assoc, Nat.cast_pow, Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ _ fun S hS => ?_).trans_eq
      (by rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul])) (by positivity)
    refine (prod_le_prod₀ (fun _ _ => (cosh_pos _).le) (g := fun _ => exp (l ^ 2 * 4096 ^ 2 / 2)) fun m _ =>
      (cosh_le_exp_half_sq _).trans (exp_le_exp.2 (by linarith [hτ m]))).trans_eq ?_
    rw [prod_const, (mem_powersetCard.1 hS).2, ← exp_nat_mul]
    congr 1
    push_cast; ring
  have b : (0 : ℝ) < #Ball := Nat.cast_pos.2 Ball_nonempty.card_pos
  simp only [e, onBall]
  generalize Ball_nonempty = some
  generalize Ball = G at *
  rw [mean, tsum_eq_sum (s := G) fun c hc => by rw [PMF.uniformOfFinset_apply_of_notMem _ hc, zero_mul],
    sum_congr rfl fun c hc => by rw [PMF.uniformOfFinset_apply_of_mem _ hc], ← mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (exp_pos _).le,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos b, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ b).2 s)

theorem mean_around (σ : ℝ × ℝ) (u : RealPair) (i) (g : ℤ → ℝ≥0∞) : mean (around σ u) (fun y => g (y.2 i)) = mean (gauss σ.2 (u.2 i)) g := by
  rw [JointTest.around, Gauss.mean_indep₂]
  simp only [mean_const]
  exact Gauss.mean_each_coord _ i g
/-- Three terms, where the centre of the last may read the second. -/
theorem tail_three {α β : Type} {p : PMF α} {p' : PMF β} {f : α → ℝ} {g : β → ℝ} {a b s r : ℝ} (hf : Proxy1 p f a) (hg : Proxy1 p' g b) (hs : 3 ≤ s)
    (u : β → ℝ) (hr : 121601 + (a + b + s ^ 2) / 12800 ≤ r) :
    mean p' (fun c => mean p fun w => mean (gauss s (u c)) fun y => ind (r ≤ |f w + g c - (y - u c)|)) ≤ .ofReal (2 * exp (-19)) := by
  let P : PMF ℝ := p'.bind fun c => p.bind fun w => (gauss s (u c)).map fun y : ℤ => f w + g c - ((y : ℝ) - u c)
  have mgf (l : ℝ) : mean P (fun z => .ofReal (exp (l * z))) ≤ .ofReal (exp (2⁻¹ ^ 30 + (a + b + s ^ 2) * l ^ 2 / 2)) := by
    have e (c w) (y : ℤ) : ENNReal.ofReal (exp (l * (f w + g c - (y - u c)))) =
        .ofReal (exp (l * g c)) * (.ofReal (exp (l * f w)) * .ofReal (exp (-l * (y - u c)))) := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
      congr 2; ring
    have n (c) := (Gauss.mgf_le_centre (by norm_num) hs (u c) (-l)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Apart.factor_le.1.trans ((add_comm ..).trans_le (add_one_le_exp _))) (exp_pos _).le))
    simp only [P, mean_bind, mean_map, e, mean_mul]
    refine (mean_mono _ fun c _ => mul_le_mul_right ((mean_mono _ fun w _ => mul_le_mul_right (n c) _).trans_eq (mean_mul_const ..)) _).trans ?_
    rw [mean_mul_const]
    refine (mul_le_mul' (hg l) (mul_le_mul_left (hf l) _)).trans_eq ?_
    rw [← exp_add, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
    congr 2; ring
  have one (σ : ℝ) (hσ : σ ^ 2 = 1) : mean P (fun z => ind (r ≤ σ * z)) ≤ .ofReal (exp (-19)) := by
    have h := mgf (6400⁻¹ * σ)
    simp only [mul_assoc (6400⁻¹ : ℝ), mul_pow, hσ] at h
    exact (Gauss.chernoff _ (fun z => σ * z) (by norm_num) h).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by linarith)))
  have all : mean P (fun z => ind (r ≤ |z|)) ≤ .ofReal (2 * exp (-19)) := by
    rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
    refine le_trans (mean_ind_mono _ fun x _ hx => ?_) ((mean_ind_or_le ..).trans (add_le_add (one 1 (by norm_num)) (one (-1) (by norm_num))))
    simpa only [one_mul, neg_mul] using le_abs.1 hx
  simpa only [P, mean_bind, mean_map] using all

end Glaze.Game.Signing.Range

import Ml87.Glaze.Common.Tools.GaussTail
import Ml87.Glaze.Groups.Proof.Key.Embeds
/-! # Witnesses and controls for the hidden part and the embedding -/
noncomputable section
namespace Glaze.Game.Joined.Groups.Witness
open Common hiding Vec
open Common.Gauss Common.Subgaussian Common.KeyOnly JointTest Real Classical Function NormalForm
open Finset hiding image pi
open scoped ENNReal
variable {ρ : Row} {U : PieceSet ρ}

theorem passes_pure (p : Prop) : passes (pure p) = ind p := by rw [← mean_pure p ind, mean_ind_true]; rfl
/-- The test whether the vector is the image of a short pair. It has no bound on its work. -/
def short : Deal ρ → Rho × Mat → Common.Vec 8 Fq → P Prop := fun _ a t => pure (∃ s : Pair, (∀ k, |cf s k| ≤ 2047) ∧ t = image a.2 s)
theorem few {α β : Type} [Finite α] [Fintype β] [Nonempty β] (g : α → β) {k : ℕ} (h : Nat.card α * 2 ^ k ≤ Nat.card β) :
    mean (Common.unif β) (fun t => ind (∃ x, t = g x)) ≤ .ofReal (2⁻¹ ^ k) := by
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  refine (mean_ind_mono _ fun t _ ⟨x, e⟩ => (⟨x, mem_univ x, e⟩ : ∃ x ∈ univ, t = g x)).trans ((mean_ind_exists_le ..).trans ?_)
  simp only [mean_ind_eq, unif_apply, sum_const, nsmul_eq_mul, card_univ]
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ← ENNReal.inv_pow, ← div_eq_mul_inv,
    ENNReal.div_le_iff (by simp) (by simp), ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast h
theorem rarely (A : Mat) : mean (Common.unif _) (fun t => ind (∃ s : Pair, (∀ k, |cf s k| ≤ 2047) ∧ t = image A s)) ≤ .ofReal (2⁻¹ ^ 1000) := by
  have c : Nat.card (Place → Fin 4095) * 2 ^ 1000 ≤ Nat.card (Common.Vec 8 Fq) := by
    rw [Nat.card_fun, Nat.card_fun, Nat.card_sum, Nat.card_zmod, Nat.card_fin, Nat.card_fin, Nat.card_fin]; decide +kernel
  refine le_trans (mean_ind_mono _ ?_) (few (fun v => image A (ofPlaces fun k => (v k).val - 2047)) c)
  rintro t - ⟨s, h, e⟩
  have lt (k) : (cf s k + 2047).toNat < 4095 := by have := abs_le.1 (h k); omega
  refine ⟨fun k => ⟨_, lt k⟩, e.trans (congrArg (image A) (pair_ext fun k => ?_))⟩
  have := abs_le.1 (h k); rw [cf_of]; dsimp only; omega
theorem far_le {ι : Type} [Fintype ι] {V : ι → ℝ} (x : ι) (h : 0 < V x ∧ V x ≤ 10 ^ 6) :
    mean (pi fun x => gauss √(V x)) (fun n => ind (30000 ≤ |(n x : ℝ)|)) ≤ .ofReal (2⁻¹ ^ 40) := by
  have := mean_pi_apart (fun x => gauss √(V x)) x (fun v => ind (30000 ≤ |(v : ℝ)|)) (fun _ => 1) fun _ _ => rfl
  simp only [mul_one, mean_const] at this
  refine this.trans_le ((tail_abs (sqrt_pos.2 h.1).ne' (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_))
  have e : exp (-30000 ^ 2 / (2 * √(V x) ^ 2)) ≤ exp (-1) ^ 41 := by
    rw [← exp_nat_mul, sq_sqrt h.1.le]
    exact exp_le_exp.2 (by rw [div_le_iff₀ (by linarith)]; push_cast; linarith)
  have := pow_le_pow_left₀ (exp_pos _).le (exp_neg_one_lt_d9.le.trans (show _ ≤ (2⁻¹ : ℝ) by norm_num)) 41
  linarith
theorem long_le (row : ρ ∈ keys) (k : Place) : mean (oneTrue ρ.m (ownOf U) (var U k)) (fun z => ind (¬ |z.2| ≤ 2047)) ≤ 18 * .ofReal (2⁻¹ ^ 40) := by
  have c := keys_class row
  have m := c.sizes.2.2.2.2.2
  have m0 := m_pos ρ
  have own (i) : 0 < var U k (ownOf U i) ∧ var U k (ownOf U i) ≤ 10 ^ 6 := ⟨by linarith [var_gt c k (ownOf U i)], by
    have := (by decide +kernel : ∀ ρ ∈ keys, ∀ w ∈ [ρ.width.1, ρ.width.2], ρ.steps 1 w ≤ 10 ^ 6) ρ row _ (wd_mem k)
    exact (Nat.cast_le.2 this).trans_eq (by norm_num)⟩
  have noise : (0 : ℝ) < 8192 * ρ.m ^ 2 ∧ (8192 * ρ.m ^ 2 : ℝ) ≤ 10 ^ 6 := ⟨by positivity, by exact_mod_cast (by nlinarith : 8192 * ρ.m ^ 2 ≤ 10 ^ 6)⟩
  simp only [oneTrue, residues, mean_bind, mean_map, closing]
  calc _ ≤ mean (pi fun x => gauss √(var U k x)) fun n => mean (pi fun _ : Outside U => gauss √(8192 * ρ.m ^ 2)) fun ψ =>
        ∑ i, (ind (30000 ≤ |(n (ownOf U i) : ℝ)|) + ind (30000 ≤ |(ψ i : ℝ)|)) := by
        refine mean_mono _ fun n _ => mean_mono _ fun ψ _ => le_trans (ind_mono fun h => ?_) 
          ((ind_exists_mem_le univ fun i => 30000 ≤ |(n (ownOf U i) : ℝ)| ∨ 30000 ≤ |(ψ i : ℝ)|).trans (sum_le_sum fun i _ => ind_or_le ..))
        by_contra no
        refine h ((abs_sum_le_sum_abs ..).trans (le_of_mul_le_mul_left (a := (32 * ρ.m : ℤ)) ?_ (by positivity)))
        rw [mul_sum]
        refine (sum_le_card_nsmul (univ : Finset (Outside U)) _ (60000 + 48 * ρ.m : ℤ) fun i _ => ?_).trans ?_
        swap; · rw [card_univ, card_out c, nsmul_eq_mul]; nlinarith
        obtain ⟨a, b⟩ := not_or.1 fun o => no ⟨i, mem_univ i, o⟩
        have a : |n (ownOf U i)| < 30000 := by exact_mod_cast not_le.1 a
        have b : |ψ i| < 30000 := by exact_mod_cast not_le.1 b
        have M : (0 : ℤ) < 32 * ρ.m := by positivity
        have x := Int.emod_nonneg (n (ownOf U i) + ψ i + 16 * ρ.m) M.ne'; have y := Int.emod_lt_of_pos (n (ownOf U i) + ψ i + 16 * ρ.m) M
        rw [Int.emod_def] at x y
        rw [← abs_of_pos M, ← abs_mul, abs_of_pos M]
        rw [abs_lt] at a b
        exact abs_le.2 ⟨by linarith, by linarith⟩
    _ ≤ ∑ _ : Outside U, (.ofReal (2⁻¹ ^ 40) + .ofReal (2⁻¹ ^ 40)) := by
        simp only [mean_sum, mean_add, mean_const]
        exact sum_le_sum fun i _ => add_le_add (far_le _ (own i)) (far_le (V := fun _ => 8192 * ρ.m ^ 2) i noise)
    _ ≤ _ := by
        rw [sum_const, card_univ, card_out c, ← two_mul, nsmul_eq_mul, ← mul_assoc]
        exact mul_le_mul_left (by exact_mod_cast (by omega : ρ.m * 2 ≤ 18)) _
/-- **The terms have content.** This test accepts the true `t*` almost always and a uniform vector almost never, so its reduction wins the problem. -/
theorem won : ∀ ρ ∈ keys, ∀ U : PieceSet ρ,
    0.9999 ≤ Pr (do let a ← sample (Common.unif (Rho × Mat)); let d ← sample (deal ρ); short (seen U d) a (image a.2 (d.hidden U))) ∧
    Pr (do let a ← sample (Common.unif (Rho × Mat)); let d ← sample (deal ρ); short (seen U d) a (← sample (Common.unif _))) ≤ 2⁻¹ ^ 1000 ∧ 0.999 ≤ Groups.advantage U short := fun ρ row U => by
  have c := keys_class row
  have i : Pr (do let a ← sample (Common.unif (Rho × Mat)); let d ← sample (deal ρ); short (seen U d) a (← sample (Common.unif _))) ≤ 2⁻¹ ^ 1000 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    simp only [passes_sample, short, passes_pure, ← passes.eq_1]
    exact mean_le _ fun a _ => mean_le _ fun _ _ => rarely a.2
  have r : 0.9999 ≤ Pr (do let a ← sample (Common.unif (Rho × Mat)); let d ← sample (deal ρ); short (seen U d) a (image a.2 (d.hidden U))) := by
    have bad : mean (trueCells U) (fun z => ind (¬ ∀ k, |(z k).2| ≤ 2047)) ≤ .ofReal 0.0001 := by
      refine (mean_ind_mono _ fun z _ h => (not_forall.1 h).imp fun k h => (⟨mem_univ k, h⟩ : k ∈ univ ∧ _)).trans ((mean_ind_exists_le ..).trans
        ((sum_le_card_nsmul _ _ _ fun k _ => ?_).trans (?_ : _ • (18 * ENNReal.ofReal (2⁻¹ ^ 40)) ≤ _)))
      · have := mean_pi_apart (fun k => oneTrue ρ.m (ownOf U) (var U k)) k (fun v => ind (¬ |v.2| ≤ 2047)) (fun _ => 1) fun _ _ => rfl
        simp only [mul_one, mean_const] at this
        exact this.trans_le (long_le row k)
      · rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 18,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
    have good : mean (trueCells U) (fun z => ind (∀ k, |(z k).2| ≤ 2047)) ≤ onImage short (trueCells U) :=
      le_mean _ fun A _ => mean_mono _ fun z _ => le_mean _ fun d _ => le_mean _ fun r _ =>
        (ind_mono fun h => ⟨_, fun k => (cf_of (fun k => (z k).2) k).symm ▸ h k, add_zero _⟩).trans_eq (passes_pure _).symm
    have one := congrArg ENNReal.toReal (mean_ind_add_not (trueCells U) fun z => ∀ k, |(z k).2| ≤ 2047)
    rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ENNReal.toReal_one] at one
    rw [real_eq short c]
    have top : onImage short (trueCells U) ≠ ⊤ := mean_ne_top _ fun A => mean_le_one _ (played_le short A 0)
    linarith [ENNReal.toReal_le_of_le_ofReal (by norm_num) bad, ENNReal.toReal_mono top good]
  refine ⟨r, i, ?_⟩
  have b := r.trans (embeds ρ c U short).1
  have small : (2⁻¹ ^ 1000 : ℝ) ≤ 2⁻¹ ^ 20 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  have a0 : 0 ≤ Groups.advantage U short := abs_nonneg _
  have k := mul_le_mul (mul_le_mul_of_nonneg_left (loss_small c) (show (0 : ℝ) ≤ 1 + 2⁻¹ ^ 14 by positivity)) (add_le_add_right (i.trans small) (Groups.advantage U short))
    (add_nonneg a0 ENNReal.toReal_nonneg) (by positivity)
  linarith
/-- A game that reads the known values and the matrix alone gives the advantage zero. -/
theorem blind (c : ρ.Class) (G : Deal ρ → Rho × Mat → P Prop) : Groups.advantage U (fun o a _ => G o a) = 0 := by
  rw [advantage_eq (fun o a _ => G o a) c]
  have e : onUniform (fun o a _ => G o a) (madeCells U) = onImage (fun o a _ => G o a) (madeCells U) :=
    mean_congr _ fun A _ => mean_congr _ fun z _ => mean_const _ (played (fun o a _ => G o a) A 0 z)
  rw [e, sub_self, abs_zero, mul_zero]
/-- **The centre is the only one.** No distribution lies near two discrete Gaussians of one deviation with different centres, at any factor. -/
theorem otherCentre {σ c c' x : ℝ} (hσ : 0 < σ) (ne : c ≠ c') (p : PMF ℤ) : ¬ (Near x p (gauss σ c) ∧ Near x p (gauss σ c')) := fun ⟨h, h'⟩ => by
  have t := theta_pos hσ c; have t' := theta_pos hσ c'
  obtain ⟨n, hn⟩ : ∃ n : ℤ, exp x * exp x * theta σ c / theta σ c' < (c - c') / σ ^ 2 * n - (c ^ 2 - c' ^ 2) / (2 * σ ^ 2) := by
    generalize exp x * exp x * theta σ c / theta σ c' = M
    rcases (div_ne_zero (sub_ne_zero.2 ne) (pow_pos hσ 2).ne').lt_or_gt with a | a
    · obtain ⟨n, hn⟩ := exists_int_lt ((M + (c ^ 2 - c' ^ 2) / (2 * σ ^ 2)) / ((c - c') / σ ^ 2))
      exact ⟨n, by rw [lt_div_iff_of_neg a] at hn; linarith⟩
    · obtain ⟨n, hn⟩ := exists_int_gt ((M + (c ^ 2 - c' ^ 2) / (2 * σ ^ 2)) / ((c - c') / σ ^ 2))
      exact ⟨n, by rw [div_lt_iff₀ a] at hn; linarith⟩
  have le := h.2.trans h'.1 n
  rw [gauss_apply hσ.ne', gauss_apply hσ.ne', ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by have := rho_pos σ (n - c'); positivity),
    show rho σ (n - c) = exp ((c - c') / σ ^ 2 * n - (c ^ 2 - c' ^ 2) / (2 * σ ^ 2)) * rho σ (n - c') by rw [rho, rho, ← exp_add]; congr 1; field_simp; ring,
    div_le_iff₀ t, show exp x * exp x * (rho σ (n - c') / theta σ c') * theta σ c = exp x * exp x * theta σ c / theta σ c' * rho σ (n - c') by ring,
    mul_le_mul_iff_left₀ (rho_pos ..)] at le
  linarith [add_one_le_exp ((c - c') / σ ^ 2 * n - (c ^ 2 - c' ^ 2) / (2 * σ ^ 2))]
/-- **With `T` parties nothing is hidden of the first part.** What they hold fixes `s₁` modulo `p'`. -/
theorem pointsFix (c : ρ.Class) {S : Finset (Party ρ)} (hS : #S = ρ.T) {d d' : Deal ρ} (h : Dealt d) (h' : Dealt d') (same : ∀ i ∈ S, d.heldBy i = d'.heldBy i) :
    modp d.secret.1 = modp d'.secret.1 := by
  have e : ρ.D • modp d.secret.1 = ρ.D • modp d'.secret.1 := by
    rw [← shares_sum d c hS.ge h, ← shares_sum d' c hS.ge h']
    exact sum_congr rfl fun i hi => by rw [← share_held d, same i hi, share_held]
  funext k
  have := congrFun e k
  simp only [Pi.smul_apply, nsmul_eq_mul] at this
  exact ((ZMod.isUnit_iff_coprime ..).2 (scale_prime c)).mul_left_cancel this

end Glaze.Game.Joined.Groups.Witness

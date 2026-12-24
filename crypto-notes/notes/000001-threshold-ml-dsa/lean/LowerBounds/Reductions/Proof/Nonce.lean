import LowerBounds.Reductions.Proof.Stock
import LowerBounds.Reductions.Statement.Nonce
/-! # Domination, and three nonces for a signature -/
set_option maxRecDepth 100000
noncomputable section
namespace LowerBounds.Reductions
open Common Classical Finset Function
open scoped ENNReal

theorem domination : Domination := fun H expandA L _ _ _ P ν n φ δ R C forge E good Q N b κ ε h hR hb hC hκ hε => by
  refine (shownSignatures _ _ _ _ _ _ P _ _ ν n φ δ R _ forge h.proves h.forges h.test h.follow
    (fun _ _ _ => id) fun pk v g f e => ?_).trans ?_
  · split_ifs at e with he
    cases e; exact (C.sound pk v g he).1
  · refine add_le_add_left (φ.mono (add_le_add_right ?_ _)) _
    refine chosenKind _ _ _ _ _ _ _ ν R C good Q N b κ (L * ε) hR hb hκ fun k hk hg v => ?_
    · have := hε k.1 hg v
      rw [chance_eq, mean_bind] at this ⊢
      refine le_trans ?_ (mul_le_mul_right this _)
      rw [← mean_mul]
      refine mean_mono _ fun g _ => ?_
      rw [mean_map, mean_map]
      have := nearNonce H expandA L (E k.1 v g) k hk (C.message k.1 v g)
      rw [chance_eq, chance_eq] at this
      exact (mean_ind_mono _ fun o _ ⟨σ, e, hσ⟩ => ⟨σ, e, hC _ _ _ _ hσ⟩).trans this

theorem near_of_inside {H a s mu y} (h : EndsInside H a s mu y) : NearSomePoint H s mu 261691 (a.2.app y) := by
  obtain ⟨σ, hz, hc, -, h2, h3, -⟩ := h
  refine ⟨point H (a, Common.image a.2 s) σ, ?_⟩
  rw [← hc, h3]
  dsimp only at h2 ⊢
  rw [hz, Ladder.rest_eq] at h2 ⊢
  generalize scale (sampleInBall (H σ.ct)) (modq s.2) = u at h2 ⊢
  have e := highBits_add_lowBits (a.2.app y - u)
  rw [show a.2.app y - ((fun i => 523776 * ((highBits (a.2.app y - u) i).val : Fq)) + u) = modq (lowBits (a.2.app y - u)) by
    rw [← sub_eq_iff_eq_add'] at e; rw [← e]; abel]
  exact (size_centred_modq _).trans (by omega)

theorem points_le {α : Type} (p : PMF α) (f : α → Vec 6 Fq) (H s mu B) {e : ℝ≥0∞}
    (h : ∀ x, chance p (fun y => size (centred (f y - x)) ≤ B) ≤ e) :
    chance p (fun y => NearSomePoint H s mu B (f y)) ≤ (16 ^ 1536 : ℕ) * e := by
  simp only [chance_eq] at h ⊢
  refine (mean_ind_mono _ fun y _ ⟨w, hw⟩ => ⟨w, mem_univ w, hw⟩).trans ((mean_ind_exists_le univ _ _).trans
    ((sum_le_card_nsmul _ _ _ fun w _ => h _).trans_eq ?_))
  rw [nsmul_eq_mul, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem ratio {a c d e m n : ℕ} (hd : 0 < d) (he : 0 < e) (h : m ^ n * a ^ n * e ≤ c * d ^ n) :
    ((m ^ n : ℕ) : ℝ≥0∞) * ((a : ℝ≥0∞) / d) ^ n ≤ c / e := by
  have d0 : ((d : ℝ≥0∞) ^ n) ≠ 0 := pow_ne_zero _ (by simpa using hd.ne')
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← mul_assoc, ← div_eq_mul_inv, ENNReal.div_le_iff d0 (by simp),
    mul_comm (_ / _), ← mul_div_assoc, ENNReal.le_div_iff_mul_le (.inl (by simpa using he.ne')) (.inl (by simp)), mul_comm _ (c : ℝ≥0∞)]
  exact_mod_cast h

theorem threeNonces : ThreeNonces := fun H a s mu Y ε h => by
  refine le_trans ?_ ((points_le Y a.2.app H s mu _ h).trans ?_)
  · rw [chance_eq, chance_eq]; exact mean_ind_mono _ fun y _ => near_of_inside
  · rw [mul_left_comm]
    exact mul_le_mul_right (ratio (a := 523383) (c := 3157) (d := 8380417) (e := 10000) (by norm_num) (by norm_num)
      (by decide +kernel)) _

theorem lift_real {N c m : ℕ} {f : ℝ} (hc : (0 : ℝ) < c) (f0 : 0 ≤ f)
    (h : (N : ℝ) / c ≤ (1 + 3.2 * f) * (523383 / 8380417) ^ m) :
    (N : ℝ≥0∞) / c ≤ (1 + .ofReal (3.2 * f)) * (523383 / 8380417) ^ m := by
  have := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat] at this

open Regularity Ladder in
theorem stockSpread : StockSpread := fun A x => by
  let W : Vec 6 (Finset Fq) := fun k => span ((x k).val - 261691) 523383
  have hq : (0 : ℝ) < q := by norm_num [q]
  have hY : (span (-524287) 1048576).Nonempty := ⟨0, mem_span.2 ⟨0, by norm_num, by norm_num, by simp⟩⟩
  have hc : (0 : ℝ) < #(span (-524287) 1048576) := by exact_mod_cast hY.card_pos
  have h := (abs_le.1 (oneMatrix A (fun _ => span (-524287) 1048576) W fun _ => hY)).2
  have env : ∀ k v, ‖hat (W k) v‖ ≤ 523776 * psiF v := fun k v => by
    have := envF _ _ 523776 523383 0 (.inl rfl) rfl (image_subset_image (f := fun j : ℕ => (((x k).val - 261691 + j : ℤ) : Fq))
      (range_mono (by norm_num))) v
    have := norm_nonneg (hat (span ((x k).val - 261691) 523776 \ span ((x k).val - 261691) 523383) v)
    have := norm_nonneg (hat (span ((x k).val - 261691 + (523383 : ℕ)) 0) v)
    push_cast at *; linarith
  have dev := h.trans (sum_le_sum fun v _ => terms_le (n := fun _ => 523776) hc hq (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) (fun i => norm_hat_le (z_envelope envY small_zero) _) fun k => env k _)
  have c : ∏ _i : Fin (5 * 256), (#(span (-524287) 1048576) : ℝ) = Ladder.count := by
    rw [card_span _ (by norm_num [q]), prod_const, card_univ, Fintype.card_fin]
    unfold Ladder.count; exact (Nat.cast_pow _ _).symm
  have w : ∏ k, (#(W k) / q : ℝ) = (523383 / 8380417) ^ 1536 := by
    rw [prod_congr rfl fun k _ => by rw [card_span _ (by norm_num [q])], prod_const, card_univ, Fintype.card_fin]
    rfl
  have num : (523776 / q : ℝ) ^ (6 * 256) ≤ 3.2 * (523383 / 8380417) ^ 1536 := by
    have : 10 * 523776 ^ 1536 ≤ 32 * 523383 ^ 1536 := by decide +kernel
    have : (10 : ℝ) * 523776 ^ 1536 ≤ 32 * 523383 ^ 1536 := by exact_mod_cast this
    rw [show (q : ℝ) = 8380417 from rfl, show 6 * 256 = 1536 from rfl, div_pow, div_pow, ← mul_div_assoc]
    generalize (523776 : ℝ) ^ 1536 = a at this ⊢
    generalize (523383 : ℝ) ^ 1536 = b at this ⊢
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [← mul_sum, c, w, prod_const, card_univ, Fintype.card_fin] at dev
  have f0 := Main.meanFine.1 A
  replace dev := dev.trans (mul_le_mul_of_nonneg_right num f0)
  refine le_trans (b := mean nonce fun y => ind (∀ k, A.app y k ∈ W k)) ?_ ?_
  · rw [chance_eq]
    refine mean_ind_mono _ fun y _ hy k => mem_span.2 ⟨(x k).val + centred (A.app y - x) k, ?_, ?_, ?_⟩
    · have := Common.size_le_iff.1 hy k; omega
    · have := Common.size_le_iff.1 hy k; omega
    · simp [centred]
  · rw [mean_nonce, sum_ind nonces _ (fun y => ∀ k, A.app y k ∈ W k) fun _ => Iff.rfl]
    have p : (0 : ℝ) < Ladder.count := by rw [← c]; exact prod_pos fun _ _ => hc
    refine lift_real p f0 ?_
    unfold nonces
    generalize (523383 / 8380417 : ℝ) ^ 1536 = s at dev ⊢
    unfold fine bound
    linarith

theorem arc_mass {n : ℕ} (B : ℕ) (x : Vec n Fq) :
    chance (unif (Vec n Fq)) (fun y => size (centred (y - x)) ≤ B) ≤ ((2 * B + 1 : ℕ) / (8380417 : ℕ)) ^ (n * 256) := by
  have := mean_unif_set {y : Vec n Fq | size (centred (y - x)) ≤ B} ((2 * B + 1) ^ (n * 256)) (by
    refine (Set.encard_le_encard_of_injOn (t := (Fintype.piFinset fun _ : Fin (n * 256) => Icc (-(B : ℤ)) B : Finset _))
      (f := fun y => centred (y - x)) (fun y hy => Fintype.mem_piFinset.2 fun i => ?_) fun y _ y' _ e => ?_).trans ?_
    · have := size_le_iff.1 hy i; rw [mem_Icc]; dsimp only; omega
    · exact sub_left_injective (funext fun i => ZMod.valMinAbs_inj.1 (congrFun e i))
    · rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Fintype.card_fin,
        show ((B : ℤ) + 1 - -B).toNat = 2 * B + 1 by omega])
  refine (chance_eq _ _).trans_le (this.trans_eq ?_)
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, div_eq_mul_inv, div_eq_mul_inv, mul_pow,
    ENNReal.inv_pow]

theorem threeNoncesTest : ThreeNoncesTest := fun H a s mu => by
  refine ⟨fun y x h hx => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := near_of_inside h
    refine ⟨w, ?_⟩
    rw [add_sub_right_comm]
    exact (size_add _ _).trans (by omega)
  · have m : ∀ x : Vec 6 Fq, chance (unif (Vec 6 Fq)) (fun y => size (centred (y - x)) ≤ 261695) ≤
        (((523391 : ℕ) : ℝ≥0∞) / (8380417 : ℕ)) ^ 1536 := fun x => by
      refine (arc_mass 261695 x).trans_eq ?_
      rw [show 6 * 256 = 1536 from rfl, show 2 * 261695 + 1 = 523391 from rfl]
    exact (points_le _ (fun y => y) H s mu _ m).trans
      (ratio (c := 3232) (e := 10000) (by norm_num) (by norm_num) (by decide +kernel))

end LowerBounds.Reductions

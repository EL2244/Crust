import Glaze.Game.Statement.Whole
import Glaze.Game.Main
import Glaze.Game.Proof.Pool.Top
/-! # The layers and the figures give the joined claim -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Real Finset

theorem nearHaarTame : NearHaarTame := by
  intro R h w hw a
  have hω : w.word ∈ R.law.support := by
    obtain ⟨x, hx, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
    obtain ⟨_, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
    obtain ⟨_, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
    obtain ⟨_, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
    rw [(PMF.mem_support_pure_iff _ _).1 hw]
    exact hx
  set y : Vec 257 := WithLp.toLp 2 fun t => (a t : ℝ)
  set u : Vec 257 := WithLp.toLp 2 fun i => ∑ t, ((w.rounded i t : ℝ) - (R.computed w.word i t : ℝ) / 2 ^ 26) * a t
  have near (i t) : |(w.rounded i t : ℝ) - (R.computed w.word i t : ℝ) / 2 ^ 26| ≤ 1 := by
    have h1 := Int.emod_nonneg (R.computed w.word i t + (w.coins i t).val) (by norm_num : (2 ^ 26 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (R.computed w.word i t + (w.coins i t).val) (by norm_num : (0 : ℤ) < 2 ^ 26)
    have h3 := Int.mul_ediv_add_emod (R.computed w.word i t + (w.coins i t).val) (2 ^ 26)
    have h4 := (w.coins i t).2
    have a1 : (2 ^ 26 * w.rounded i t - R.computed w.word i t : ℤ) ≤ 2 ^ 26 := by unfold Twist.rounded; omega
    have a2 : (-2 ^ 26 : ℤ) ≤ 2 ^ 26 * w.rounded i t - R.computed w.word i t := by unfold Twist.rounded; omega
    have b1 : (2 ^ 26 * w.rounded i t - R.computed w.word i t : ℝ) ≤ 2 ^ 26 := by exact_mod_cast a1
    have b2 : (-2 ^ 26 : ℝ) ≤ 2 ^ 26 * w.rounded i t - R.computed w.word i t := by exact_mod_cast a2
    rw [abs_le]; constructor <;> linarith
  have hy : ‖y‖ ^ 2 = ∑ t, (a t : ℝ) ^ 2 := by simp [y, EuclideanSpace.norm_sq_eq]
  have hu : ‖u‖ ≤ 257 * ‖y‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, hy, EuclideanSpace.norm_sq_eq]
    calc _ ≤ ∑ _i : Fin 257, 257 * ∑ t, (a t : ℝ) ^ 2 := sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs, sq_abs]
          refine (sum_mul_sq_le_sq_mul_sq univ (fun t => (w.rounded i t : ℝ) - (R.computed w.word i t : ℝ) / 2 ^ 26)
            fun t => (a t : ℝ)).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun t _ => sq_nonneg (a t : ℝ)))
          calc _ ≤ ∑ _t : Fin 257, (1 : ℝ) := sum_le_sum fun t _ => (sq_le_one_iff_abs_le_one _).2 (near i t)
            _ = 257 := by simp
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have e : (WithLp.toLp 2 fun i => ((∑ t, w.rounded i t * a t : ℤ) : ℝ) : Vec 257) = (2 ^ 14 : ℝ) • R.mean w.word y + u := by
    ext i
    simp only [Rotation.mean, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, y, u, mul_sum, ← sum_add_distrib]
    push_cast
    exact sum_congr rfl fun t _ => by ring
  have n : ‖(2 ^ 14 : ℝ) • R.mean w.word y + u‖ ≤ 16712 * ‖y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [h.norm _ hω y, norm_nonneg y]
  have s := pow_le_pow_left₀ (norm_nonneg _) n 2
  rw [← e, mul_pow, hy, EuclideanSpace.norm_sq_eq] at s
  simp only [Real.norm_eq_abs, sq_abs] at s
  exact_mod_cast s

theorem keyOnly_le_hardness {Γ : Setting} {n : Numbers} (fit : Γ.Fits n) (U : PieceSet Γ.ρ) (B : Deal Γ.ρ → Public → P (Bytes × Sig)) :
    keyOnly (shownDeal U) B ≤ hardness U B := by
  unfold hardness
  obtain ⟨split, shift⟩ := JointTest.ends _ B
  split_ifs with e
  · refine (split _).trans_eq ?_
    dsimp only
    rw [← shift _ _ Deal.secret, ← (keys Γ n U fit).2.2.2 e]
  · have lt : Γ.ρ.T < Γ.ρ.N := lt_of_le_of_ne (rows_sizes _ fit.row).2.1 e
    refine (keyOnly_le (by positivity) (covers U fit.row lt) B).trans (mul_le_mul_of_nonneg_left ((split _).trans_eq ?_) (by positivity))
    refine congrArg₂ (· + ·) (decides_shift ..) (congrArg (fun known => World.rom.stmsis65 (solving known B)) ?_)
    rw [mappedDeal, PMF.map_bind]; simp only [PMF.map_comp]; rfl

theorem unforgeable_of (h₃ : Argues) (h₂ : Realizes) (hF : Figured) (hR : Reading) : Unforgeable := by
  intro Γ C n Qr U j A sp sub cnt n' Q B
  obtain ⟨⟨z, t, f, l, α⟩, qa, qs, l₁, l₂, q, r⟩ := sp.caps
  have fit : Γ.Fits n'.realized := ⟨sp.row, sp.dealer, by rw [z, t, f, l]; exact hF _ sp.rotation _ sp.row, sp.covers,
    by rw [α]; norm_num, by rw [α]; norm_num, lt_of_lt_of_le (by norm_num) l₁⟩
  obtain ⟨a₃, c₃⟩ := h₃ Γ C n Qr A sp.row (nearHaarTame _ sp.rotation) cnt
  obtain ⟨a₂, c₂⟩ := h₂ Γ C n' Qr _ sp.row (Hybrid.few_of sp.row sub) c₃
  have a₁ := toKeyOnly Γ n'.realized C U j _ fit sub c₂
  have m : Γ.ρ.m ≤ 7 := (by decide : ∀ ρ ∈ rows, ρ.m ≤ 7) _ sp.row
  have rd := hR n'.realized Γ.ρ.m _ sp.caps m (keyOnly_nonneg (shownDeal U) B) sp.covers.1
  rw [show n'.realized.Qa = n.Qa from rfl, show n'.realized.spill = n.spill from rfl] at rd
  have up := keyOnly_le_hardness fit U B
  have R0 : (0 : ℝ) ≤ 2 ^ (0.47 : ℝ) * n.R := mul_nonneg (by positivity) (zero_le_one.trans r)
  have mx := mul_le_mul_of_nonneg_left (max_le_max_left (2⁻¹ ^ 192 : ℝ) (add_le_add_left (add_le_add_left up (n.Qa * n.spill)) ((Q + 2 ^ 102) ^ 2 / 2 ^ 513))) R0
  refine ⟨?_, forgerCounts Γ n'.realized C U j _ fit sub c₂⟩
  exact a₃.trans ((add_le_add_left (a₂.trans (add_le_add_left (a₁.trans (rd.trans (add_le_add_right mx _))) _)) _).trans_eq (by ring))
set_option exponentiation.threshold 600 in
theorem small_sum {Q₁ Q₂ Q₃ Q k r a x x' y y' z : ℝ} (h₁ : 0 ≤ Q₁ ∧ Q₁ ≤ Q) (h₂ : 0 ≤ Q₂ ∧ Q₂ ≤ Q) (h₃ : 0 ≤ Q₃ ∧ Q₃ ≤ Q)
    (lo : 2 ^ 23 ≤ Q) (hi : Q ≤ 2 ^ 180) (hk : k ≤ 440) (hr : 0 ≤ r) (ha : 0 ≤ a) (x0 : 0 ≤ 1 / x)
    (p₁ : 1 / x + 1 / 2 ^ 198 ≤ 1 / x') (p₂ : 2 / y ≤ 1 / y') (p₃ : 7.2 / 2 ^ 165 + 1 / z ≤ 1 / 2 ^ 162) :
    Q₁ / x + 2 * Q₁ ^ 2 / 2 ^ 384 + (12 * Q₂ ^ 2 / 2 ^ 513 + k * Q₂ / 2 ^ 256 + 2 * r / y + a / z) + 7.2 * a / 2 ^ 165 + 2⁻¹ ^ 215 +
      3 * Q₃ ^ 2 / 2 ^ 513 + 29 * Q₃ / 2 ^ 256 ≤ Q / x' + r / y' + a / 2 ^ 162 := by
  have Q0 : 0 ≤ Q := h₁.1.trans h₁.2
  have sq {s : ℝ} (h : 0 ≤ s ∧ s ≤ Q) : s ^ 2 ≤ 2 ^ 180 * Q := by rw [sq]; exact mul_le_mul (h.2.trans hi) h.2 h.1 (by positivity)
  have s₁ := sq h₁; have s₂ := sq h₂; have s₃ := sq h₃
  have kk : k * Q₂ ≤ 440 * Q := (mul_le_mul_of_nonneg_right hk h₂.1).trans (by linarith [h₂.2])
  have t₁ := mul_le_mul_of_nonneg_left p₁ Q0
  have t₂ := mul_le_mul_of_nonneg_left p₂ hr
  have t₃ := mul_le_mul_of_nonneg_left p₃ ha
  have t₄ := mul_le_mul_of_nonneg_right h₁.2 x0
  simp only [div_eq_mul_inv, one_mul, mul_add] at *
  generalize x⁻¹ = x at *; generalize x'⁻¹ = x' at *; generalize y⁻¹ = y at *; generalize y'⁻¹ = y' at *; generalize z⁻¹ = z at *
  norm_num at *
  nlinarith [h₃.2]
theorem in_print {Γ : Setting} {n : Numbers} (sp : Γ.Specified n) (cap : n.total ≤ 2 ^ 180) (Qr : ℕ) (x : ℝ) :
    let Q : ℝ := n.extracted.realized.calls
    proofLoss n Γ.ρ.N + poolLoss n.extracted Qr Γ.ρ.N + 7.2 * n.Qa / 2 ^ 165 + 2⁻¹ ^ 215 + 3 * Q ^ 2 / 2 ^ 513 + 29 * Q / 2 ^ 256 +
      2 ^ (0.47 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + (Q + 2 ^ 102) ^ 2 / 2 ^ 513) ≤ n.inPrint Qr x := by
  intro Q
  have N : Γ.ρ.N ≤ 20 := (by decide : ∀ ρ ∈ rows, ρ.N ≤ 20) _ sp.row
  have ch : Γ.ρ.N.choose 2 ≤ 190 := (Nat.choose_le_choose 2 N).trans (by decide)
  have R0 : (0 : ℝ) ≤ 2 ^ (0.47 : ℝ) * n.R := mul_nonneg (by positivity) (zero_le_one.trans sp.caps.counts.2.2.2.2.2)
  have c₁ : argumentCalls n.q (2 ^ 5 * n.qM) (Γ.ρ.N * n.Qa) ≤ n.total := by
    have := Nat.mul_le_mul_right n.Qa N
    unfold argumentCalls Numbers.total; omega
  have c₂ : n.extracted.q + 2 ^ 10 * (n.extracted.qM + 32) + n.Qa * Γ.ρ.N ^ 2 ≤ n.total := by
    have := Nat.mul_le_mul_left n.Qa (Nat.pow_le_pow_left N 2)
    simp only [Numbers.extracted, Numbers.total]; omega
  have c₃ : n.extracted.realized.calls ≤ n.total := by
    simp only [Numbers.extracted, Numbers.realized, Numbers.calls, Numbers.total]; omega
  have c₄ : 2 ^ 23 ≤ n.total := by unfold Numbers.total; omega
  replace c₁ := (Nat.cast_le (α := ℝ)).2 c₁
  replace c₂ := (Nat.cast_le (α := ℝ)).2 c₂
  replace c₃ := (Nat.cast_le (α := ℝ)).2 c₃
  replace c₄ := (Nat.cast_le (α := ℝ)).2 c₄
  replace cap := (Nat.cast_le (α := ℝ)).2 cap
  have N' : (Γ.ρ.N : ℝ) ≤ 20 := by exact_mod_cast N
  have ch' : (Γ.ρ.N.choose 2 : ℝ) ≤ 190 := by exact_mod_cast ch
  push_cast at c₂ c₄ cap
  have p₁ : (1 : ℝ) / 2 ^ (191.9 : ℝ) + 1 / 2 ^ 198 ≤ 1 / 2 ^ (191.8 : ℝ) := by
    have e : (2 : ℝ) ^ (191.9 : ℝ) = 2 ^ (191.8 : ℝ) * 2 ^ (0.1 : ℝ) := by rw [← rpow_add two_pos]; norm_num
    have u : (2 : ℝ) ^ (191.9 : ℝ) ≤ 2 ^ 192 := by
      rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have g : (65 / 64 : ℝ) ≤ 2 ^ (0.1 : ℝ) := by
      have : ((65 / 64 : ℝ) ^ (10 : ℕ)) ^ (0.1 : ℝ) ≤ 2 ^ (0.1 : ℝ) := rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
      rwa [← rpow_natCast, ← rpow_mul (by norm_num), show ((10 : ℕ) : ℝ) * 0.1 = 1 by norm_num, rpow_one] at this
    have v : (1 : ℝ) / 2 ^ (191.8 : ℝ) = 2 ^ (0.1 : ℝ) * (1 / 2 ^ (191.9 : ℝ)) := by rw [e]; field_simp
    have w : (1 : ℝ) / 2 ^ 192 ≤ 1 / 2 ^ (191.9 : ℝ) := one_div_le_one_div_of_le (by positivity) u
    rw [v]
    nlinarith [mul_le_mul_of_nonneg_right g (by positivity : (0 : ℝ) ≤ 1 / 2 ^ (191.9 : ℝ))]
  have p₂ : (2 : ℝ) / (prime : ℝ) ^ 3 ≤ 1 / 2 ^ (130.7 : ℝ) := by
    have g : (2 : ℝ) ^ (0.7 : ℝ) ≤ 1.63 := by
      have : ((2 : ℝ) ^ (7 : ℕ)) ^ (0.1 : ℝ) ≤ (1.63 ^ (10 : ℕ)) ^ (0.1 : ℝ) := rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
      rwa [← rpow_natCast, ← rpow_natCast, ← rpow_mul (by norm_num), ← rpow_mul (by norm_num),
        show ((10 : ℕ) : ℝ) * 0.1 = 1 by norm_num, show ((7 : ℕ) : ℝ) * 0.1 = 0.7 by norm_num, rpow_one] at this
    have e : (2 : ℝ) ^ (130.7 : ℝ) = 2 ^ 130 * 2 ^ (0.7 : ℝ) := by rw [← rpow_natCast, ← rpow_add two_pos]; norm_num
    rw [div_le_div_iff₀ (by norm_num [prime]) (by positivity), e]
    exact le_trans (b := 2 * (2 ^ 130 * 1.63)) (by gcongr) (by norm_num [prime])
  have p₃ : (7.2 : ℝ) / 2 ^ 165 + 1 / (prime : ℝ) ^ 4 ≤ 1 / 2 ^ 162 := by norm_num [prime]
  refine (add_le_add ?_ (mul_le_mul_of_nonneg_left (max_le_max_left _ (add_le_add_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)) (add_le_add_left c₃ _) 2) (pow_nonneg zero_le_two _)) _)) R0))
  exact small_sum ⟨Nat.cast_nonneg _, c₁⟩ ⟨by positivity, le_trans (by norm_num [Numbers.extracted]) c₂⟩ ⟨Nat.cast_nonneg _, c₃⟩ (by linarith) (by linarith) (by linarith) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by positivity) p₁ p₂ p₃
theorem printed_of (h : Unforgeable) : Printed := fun Γ C n Qr U j A sp sub cnt cap =>
  (h Γ C n Qr U j A sp sub cnt).1.trans (in_print sp cap Qr _)
theorem printedContinuous_of (h : WholeToContinuous) (hF : Figured) (hR : Reading) : PrintedContinuous := by
  intro Γ C n Qr U j A sp sub cnt cap lt
  obtain ⟨⟨z, t, f, l, α⟩, qa, qs, l₁, l₂, q, r⟩ := sp.caps
  have fit : Γ.Fits n := ⟨sp.row, sp.dealer, by
      rw [show n.Z = _ from z, show n.tail = _ from t, show n.fail = _ from f, show n.long = _ from l]; exact hF _ sp.rotation _ sp.row,
    sp.covers, by rw [show n.α = _ from α]; norm_num, by rw [show n.α = _ from α]; norm_num, lt_of_lt_of_le (by norm_num) l₁⟩
  have w := h Γ C n Qr U j A fit (nearHaarTame _ sp.rotation) sub cnt lt
  have m : Γ.ρ.m ≤ 7 := (by decide : ∀ ρ ∈ rows, ρ.m ≤ 7) _ sp.row
  have st (B) : 0 ≤ hardnessContinuous U B :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg))
  refine (le_trans w (add_le_add_right (hR n.extracted.realized Γ.ρ.m _ sp.caps m (st _) sp.covers.1) _)).trans
    (le_trans (le_of_eq ?_) (in_print sp cap Qr _))
  simp only [add_assoc]; rfl
theorem endsLinked : EndsLinked := fun _ U B row lt => (if_neg lt.ne).trans_le (grid_le JointTest.ends row lt U B)
theorem printedSeeded_of (h : Printed) (hS : Seeds) (hN : SpecNearHaar) : PrintedSeeded := by
  intro ρ row Δ heavy Γ oneKey D C n Qr U j A d c caps sub cnt cap
  obtain ⟨a, c₃⟩ := hS Γ oneKey D C n Qr A row d (Hybrid.few_of row sub) cnt
  exact a.trans ((add_comm ..).trans_le (add_le_add_right (h Γ C n Qr U j _ ⟨row, hN, d, c, caps⟩ sub c₃ cap) _))

end Glaze.Game

import CorrelatedParts.Main
import RoomLocal.Tables.Witness
/-! # The tests and the tables: witnesses at a row, the join of the claims, and controls -/
noncomputable section
namespace CorrelatedParts.Witness
open Common Real Finset MomentMatching
open scoped ENNReal
open AllLive (Filter shift wt V₀ εs Xi sharpL sharpN)
open Pingo.Ramp (frac int)
open RoomLocal.Witness (flat gram_flat energy_flat answer answer_eq signs_pass flat_norm)

/-- At 13 of 25 the part whose polynomials are the constant 8,492 passes Check. The part with 8,493 fails it, and its shift passes `γ B²` under some challenge that passes the filter. -/
def CheckTight : Prop := row13of25.Check (flat 8492) ∧ ¬ row13of25.Check (flat 8493) ∧ ∃ o, Filter (sampleInBall o) ∧
  let s := shift (sampleInBall o) (flat 8493); row13of25.live.γ * row13of25.live.B ^ 2 < row13of25.inner s s / (2 ^ 10) ^ 2
/-- At 13 of 25, thirteen parts that sum to `D s` with `s ≠ 0`, a matrix, a challenge and figures with `Ξ ≤ 2⁻⁵⁹` meet all premises of `Costs`. -/
def CostsMet : Prop := ∃ (A : Mat) (o : Out) (x : Fin 13 → Pair) (s : Pair) (F : Figures row13of25 13 row13of25.α), row13of25.Sized ∧
  Good A ∧ Filter (sampleInBall o) ∧ s ≠ 0 ∧ (∀ i, row13of25.Check (x i)) ∧ ∑ i, x i = (2 ^ 10 : ℕ) • s + 0 ∧ F.release ≤ .ofReal (1 / 2 ^ 59)
/-- The target as a function of the known parts `y`, the fraction `φ` of the key and its image `t`. -/
def simulated (r : Row) (A : Mat) (c : Rime.Challenge) {g : ℕ} (e : Fin g ↪ Fin r.N) (w : Fin g → Vec 6 Fq) (y : Fin r.N → Pair) (φ : Pair) (t : Vec 6 Fq) : PMF Pair :=
  let f := frac (φ - ∑ i, y i)
  target r A c g (f + ∑ i, y (e i)) (∑ i, w i + scale c (t - Common.image A (int (f + ∑ i, y i))))
/-- On each row and for each honest set around `H`, values `ξ` and `φ` that meet the bound of `Lost` bound the Rényi sums of the real bit and of the real release by `1 + φ` and `1 + ξ`. -/
def Joined : Prop := ∀ r ∈ rows, ∀ g ∈ Icc r.h r.N, ∃ ξ φ : ℝ, 0 ≤ ξ ∧ 0 ≤ φ ∧ r.carried g ξ φ (1 / 2 ^ 128) ≤ 2 ^ (r.lost / 100 : ℝ) / 2 ^ 128 ∧
  ∀ A o, Good A → Filter (sampleInBall o) → let c := sampleInBall o
    (∀ x w, r.Check x → renyi r.α ((tested r A c x w).map (·.2)) (coin (.ofReal r.live.p)) ≤ 1 + .ofReal φ) ∧
    ∀ (x : Fin r.N → Pair) (H : Finset (Fin r.N)) (e : Fin g ↪ Fin r.N) w, r.Kept x → H ⊆ univ.map e →
      renyi r.α (released r A c (x ∘ e) w (int (∑ i ∈ H, x i)))
        (simulated r A c e w (outside H x) (frac (∑ i, x i)) (Common.image A (int (∑ i, x i)))) ≤ 1 + .ofReal ξ
/-- Control: at the numbers of 13 of 25, a table that accepts each score with the chance 1/2 has `Ξ(13) > 1` under all figures. -/
def FlatFails : Prop := ∀ F : Figures { row13of25 with tab := List.replicate 202 (2 ^ 62) } 13 181, 1 < F.release
/-- On each row a draw is kept with a positive chance. -/
def SomeKept : Prop := ∀ r ∈ rows, 0 < r.π

theorem check_flat (r : Row) {κ : ℤ} (h : 0 ≤ κ ∧ κ < 2 ^ 15) :
    r.Check (flat κ) ↔ 49 * 10 ^ 8 * (197 * κ ^ 2) ≤ 32 * r.bnd ^ 2 * (r.V - V₀ : ℤ) * (2 ^ 10) ^ 2 := by
  have z : ∑ d : Fin 256 with 1 ≤ d.val ∧ d.val ≤ 127,
      (∑ _l : Fin 5, (if d = 0 then κ ^ 2 else 0) + 32 * ∑ _l : Fin 6, if d = 0 then κ ^ 2 else 0) ^ 2 = 0 :=
    sum_eq_zero fun d hd => by
      have : d ≠ 0 := fun e => by simp [e] at hd
      simp [this]
  have range (p : Prop) [Decidable p] : -2 ^ 15 ≤ (if p then κ else 0) ∧ (if p then κ else 0) < 2 ^ 15 := by split_ifs <;> omega
  simp only [Row.Check, flat, gram_flat]
  simp only [z, mul_zero, sq_nonneg, and_true, sub_nonneg, range, implies_true, true_and]
  exact iff_of_eq (congrArg (· ≤ _) (by simp; ring))
theorem checkTight : CheckTight := by
  refine ⟨(check_flat _ (by norm_num)).2 (by norm_num [row13of25, V₀]), fun h => absurd ((check_flat _ (by norm_num)).1 h) (by norm_num [row13of25, V₀]),
    answer, answer_eq ▸ signs_pass.1, ?_⟩
  dsimp only
  rw [Proof.inner_eq (rowsFit.2 _ (by simp [rows])).1, answer_eq]
  simp only [wt, shift, flat, energy_flat, signs_pass.2]
  norm_num [row13of25, V₀, Row.live, AllLive.Row.γ, AllLive.Row.B]
theorem costsMet : CostsMet := by
  have hA : ∃ A, Good A := by
    by_contra h
    have e : {A : Mat | ¬ Good A} = Set.univ := Set.eq_univ_of_forall fun A g => h ⟨A, g⟩
    have := tests.1
    rw [e, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)] at this
    have b : (1 / 2 ^ 219 : ℝ≥0∞) < 1 := by
      rw [one_div, ENNReal.inv_lt_one]; exact one_lt_pow₀ (by norm_num) (by norm_num)
    exact absurd this b.not_ge
  obtain ⟨A, hA⟩ := hA
  have m : row13of25 ∈ rows := by simp [rows]
  obtain ⟨F, f, -⟩ := (tables _ m).2 13 (by decide)
  refine ⟨A, answer, fun _ => flat 8192, flat 104, F, (rowsFit.2 _ m).1, hA, answer_eq ▸ signs_pass.1, fun h => ?_,
    fun _ => (check_flat _ (by norm_num)).2 (by norm_num [row13of25, V₀]), ?_, f.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have := congrFun (congrArg Prod.fst h) ⟨0, by norm_num⟩
    simp [flat, Fin.modNat] at this
  · rw [add_zero, sum_const, card_univ, Fintype.card_fin]
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp only [flat, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply] <;> split_ifs <;> norm_num
  · rw [one_div, ← rpow_natCast, ← rpow_neg zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num [row13of25])
theorem joined : Joined := by
  intro r hr g hg
  obtain ⟨F, ξ, φ, z1, z2, h1, h2, hb⟩ := lost r hr g hg
  obtain ⟨a, -, -, -, -, d, -, K, -⟩ := rowsFit.2 r hr
  refine ⟨ξ, φ, z1, z2, hb, fun A o hA ho => ?_⟩
  obtain ⟨c1, c2⟩ := costs r g r.α F A o a (by exact_mod_cast d) hA ho
  refine ⟨fun x w hx => (c1 x w hx).trans (by gcongr), fun x H e w hx hH => ?_⟩
  obtain ⟨s1, s2⟩ := splits.1 A (∑ i ∈ H, x i) (∑ i, outside H x i)
  rw [Proof.sum_outside (subset_univ H) x] at s1 s2
  have s := splits.2 r.N H (univ.map e) x hH
  simp only [sum_map, ← s1] at s
  simp only [simulated]
  rw [← s1, ← s2]
  exact (c2 (x ∘ e) w _ _ (K.two.trans (mem_Icc.1 hg).1) (fun i => hx _) s).trans (by gcongr)
theorem flat_release {t : Row} (F : Figures t 13 181) (hW : t.live.W = fun _ => 1 / 2) (hγ : 0.867 ≤ t.live.γ ∧ t.live.γ ≤ 1) (B : t.live.B = 0.0337) :
    1 < F.release := by
  have r : (0.25 : ℝ) ≤ √(t.live.γ * (1 : ℕ) / (13 : ℕ)) := le_sqrt_of_sq_le (by push_cast; linarith)
  have n := flat_norm (F.rule.trans hW) t.live.B (ρ := √(t.live.γ * (1 : ℕ) / (13 : ℕ))) (by rw [B]; positivity)
    (by rw [sq_sqrt (by push_cast; linarith)]; push_cast; linarith)
  have L : ENNReal.ofReal 0.05 ≤ sharpL t.live.γ 13 t.live.B F.ψ := by
    refine le_trans ?_ (single_le_sum (f := fun r => ((13 : ℕ).choose r : ℝ≥0∞) * sharpN t.live.γ 13 t.live.B F.ψ r ^ r) (fun _ _ => zero_le) (show 1 ∈ Icc 1 13 by decide))
    simp only [Nat.choose_one_right, pow_one]
    refine le_trans ?_ (mul_le_mul_right n _)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by rw [B]; push_cast at r ⊢; linarith)
  have x (y : ℝ≥0∞) : 1 ≤ expE y := by
    unfold expE; split_ifs
    exacts [le_top, ENNReal.one_le_ofReal.2 (one_le_exp ENNReal.toReal_nonneg)]
  have e : 1 ≤ ENNReal.ofReal (e1r εs) := ENNReal.one_le_ofReal.2 RoomLocal.Tables.Proof.es_le.1
  unfold Figures.release Xi
  refine lt_of_lt_of_le ?_ (le_add_right (mul_le_mul' (le_mul_of_one_le_right' (x _)) (pow_le_pow_left' (le_add_right
    (ENNReal.rpow_le_rpow (le_add_right (le_trans (pow_le_pow_left' L 2) (le_mul_of_one_le_left' e))) (by norm_num))) 2)))
  rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.one_lt_ofReal]
  norm_num
theorem flatFails : FlatFails := fun F => flat_release F (funext fun θ => by
    show min 1 (((List.replicate 202 (2 ^ 62)).getD (card {j ∈ range (20 * 10 + 1) | _}) 0 : ℕ) / 2 ^ 63 : ℝ) = _
    rw [List.getD_replicate _ ((card_filter_le ..).trans_lt (by rw [card_range]; norm_num))]; norm_num)
  (by show (0.867 : ℝ) ≤ 1 - V₀ / (21069498 : ℕ) ∧ 1 - V₀ / (21069498 : ℕ) ≤ (1 : ℝ); norm_num [V₀]) (by show (337 : ℕ) / 10 ^ 4 = (0.0337 : ℝ); norm_num)
theorem zero_kept {r : Row} (hr : r ∈ rows) : r.Kept 0 ∧ 0 ∈ (deal r.N r.common r.own).support := by
  obtain ⟨⟨v, -⟩, -, -, -, -, -, -, K, -⟩ := rowsFit.2 r hr
  obtain ⟨k1, k2, v1, v2⟩ := K.pos
  have z : flat 0 = 0 := Prod.ext (funext fun _ => ite_self _) (funext fun _ => ite_self _)
  have pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (0 : Pair) ∈ (gauss₂ √a √b).support := by
    rw [PMF.mem_support_iff, Gauss.gauss₂_apply]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by positivity) ..).ne') (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by positivity) ..).ne')
  refine ⟨fun i => (show r.Check 0 from z ▸ (check_flat r (by norm_num)).2 ?_), ?_⟩
  · have : (V₀ : ℤ) ≤ r.V := by exact_mod_cast v.le
    have := sub_nonneg.2 this
    rw [zero_pow two_ne_zero, mul_zero, mul_zero]; positivity
  · refine (PMF.mem_support_bind_iff ..).2 ⟨0, pos k1 k2, (PMF.mem_support_bind_iff ..).2 ⟨0, ?_, by simp [pure]; rfl⟩⟩
    rw [PMF.mem_support_iff, Pingo.Game.Ramp.indep_eq, Subgaussian.pi_apply]
    exact prod_ne_zero_iff.2 fun _ _ => pos v1 v2
theorem someKept : SomeKept := fun _ hr => ENNReal.toReal_pos (event_ne_zero_iff.2 ⟨0, zero_kept hr⟩) (event_ne_top _ _)
end CorrelatedParts.Witness

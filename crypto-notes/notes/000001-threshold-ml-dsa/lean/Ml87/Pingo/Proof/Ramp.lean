import Ml87.Pingo.Statement.Ramp
import Ml87.Pingo.Proof.Embeds
import Ml87.Pingo.Proof.Stock
import Ml87.Pingo.Proof.Rows
import Ml87.Pingo.Proof.Base.Game.Ramp.Rows
/-! # Keys on a ramp: the numbers of the rows, and part (c) -/
set_option exponentiation.threshold 400
noncomputable section
namespace Ml87.Pingo.Proof
open Classical Finset Common Common.Gauss _root_.Pingo Coin Pingo.Ramp Game.Ramp Hidden
open JointTest hiding Ends
open scoped ENNReal

/-- The checks on one part, in fractions. -/
def Side (p : ℚ × ℚ) (ϱ : ℚ) : Prop := 0.6 ≤ ϱ ∧ ϱ ≤ 3.6 ∧ (1024 * ϱ) ^ 2 + 18 ≤ p.1⁻¹ ∧ p.1⁻¹ < (1024 * (1.001 * ϱ)) ^ 2 ∧ 0 < p.2 ∧ p.2 ≤ 1 / 32
instance (p ϱ) : Decidable (Side p ϱ) := by unfold Side; infer_instance
theorem ramp_checks : ∀ x ∈ rampRows, let ρ := x.1.1; let K := rampAt ρ x.2
    let p := precise ((ρ.N - ρ.f).choose (holders ρ)) ((ρ.N - ρ.f).choose K.s) ((holders ρ).choose K.s)
    x.1 ∈ rows ∧ ρ.key = .ramp ∧ (ρ.f + 1 ≤ ρ.active ∧ ρ.active ≤ ρ.N ∧ ρ.N ≤ 25) ∧ K.beta.length = K.s ∧ (0 < K.s ∧ K.s < holders ρ) ∧
    (0 < K.piece.1 ∧ 0 < K.piece.2 ∧ 0 < K.noise.1 ∧ 0 < K.noise.2) ∧ Side (p K.piece.1 K.noise.1) x.2.1 ∧ Side (p K.piece.2 K.noise.2) x.2.2 := by
  decide +kernel
theorem side {H M c v w : ℕ} {ϱ : ℚ} (h : Side (precise H M c v w) ϱ) (hH : H ≤ 2 ^ 25) : let s := spread H M c v w; let a := √((ϱ : ℝ) ^ 2 - 2⁻¹ ^ 18)
    (1 / v + c / w : ℝ) ≤ 1 / 32 ∧ 2⁻¹ ≤ a ∧ 18 ≤ s - (1024 * a) ^ 2 - 4 ∧ ((ϱ : ℝ) ≤ √s / 2 ^ 10 ∧ √s / 2 ^ 10 < 1.001 * ϱ) ∧
    3840 * (3 * H * delta √((1 / v + c / w : ℝ)⁻¹ / 2)) < 2⁻¹ ^ 300 ∧ (0 : ℝ) < ϱ ∧ √s / 2 ^ 10 ≤ 4 := by
  obtain ⟨lo, hi, l, u, p, b⟩ := h
  have up {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ y := Rat.cast_le.2 h
  have up' {x y : ℚ} (h : x < y) : (x : ℝ) < y := Rat.cast_lt.2 h
  have lo := up lo; have hi := up hi; have l := up l; have u := up' u; have p := up' p; have b := up b
  rw [← spread_cast] at l u
  simp only [precise] at p b
  push_cast at lo hi l u p b
  intro s a
  have sq : (1024 * a) ^ 2 = (1024 * ϱ) ^ 2 - 4 := by rw [mul_pow, Real.sq_sqrt (by nlinarith)]; ring
  have u' : √s / 2 ^ 10 < 1.001 * ϱ := by
    rw [div_lt_iff₀ (by norm_num)]; exact (Real.sqrt_lt' (by positivity)).2 (by linarith)
  refine ⟨b, Real.le_sqrt_of_sq_le (by nlinarith), by rw [sq]; linarith, ⟨?_, u'⟩, lt_of_le_of_lt ?_ (loss_lt hH), by linarith, by linarith⟩
  · rw [le_div_iff₀ (by norm_num)]; exact Real.le_sqrt_of_sq_le (by linarith)
  · have d : delta √((1 / v + c / w : ℝ)⁻¹ / 2) ≤ delta 4 := delta_antitone four_pos <| Real.le_sqrt_of_sq_le <| by
      have := inv_anti₀ p b
      norm_num at this ⊢; linarith
    gcongr
theorem few_pieces {ρ : Row} (h : ρ.N ≤ 25) : (ρ.N - ρ.f).choose (holders ρ) ≤ 2 ^ 25 :=
  (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos (by omega))
theorem rampRows' : RampRows := ⟨rfl, fun x hx => by
  obtain ⟨-, key, shaped, len, size, pos, s1, s2⟩ := ramp_checks x hx
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := side s1 (few_pieces shaped.2.2)
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := side s2 (few_pieces shaped.2.2)
  exact ⟨key, shaped, len, ⟨⟨size, pos, a1, b1⟩, a2, b2, a3, b3⟩, a4, b4, a5, b5⟩⟩

section
variable [Nonempty Scores.KeptWords] {ρ : Row} {b : ℕ} {ϱ : ℚ × ℚ} {shape : Shape} {C U : Finset (Fin ρ.N)}
omit [Nonempty Scores.KeptWords] in
theorem seen_ramp (row : ((ρ, b), ϱ) ∈ rampRows) (d : (rampAt ρ ϱ).Draw ρ) (x) :
    (rampAt ρ ϱ).seen U (x, d.store shape) = (opened U d, x) := by
  obtain ⟨-, -, shaped, -, size, -⟩ := ramp_checks _ row
  exact seen_deal shape d size (Nat.succ_pos _ |>.trans_le shaped.1) shaped.2.1 x
theorem ramp_ends (core : Core) (row : ((ρ, b), ϱ) ∈ rampRows) (hC : C ⊆ U) (hU : #U = ρ.f) {last}
    (key : ∀ B, keyOnly (((rampAt ρ ϱ).deal ρ shape).map fun d => ((rampAt ρ ϱ).seen U d.1, d.2)) B ≤ last B) :
    Ends C (handed b (rampAt ρ ϱ) shape U C) (fun _ => True) ((rampAt ρ ϱ).deal ρ shape) last := by
  obtain ⟨mem, -, shaped, -⟩ := ramp_checks _ row
  refine ends_of (o := handed b (rampAt ρ ϱ) shape U C) core mem ((card_le_card hC).trans hU.le) (fun d hd A _ => ?_) key
  obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
  have own : ∑ i ∈ A.1 \ C, (d.store shape i A.1).pair = ∑ i ∈ A.1 \ C, (d.part shape i A.1).pair :=
    sum_congr rfl fun i hi => congrArg Part.pair (if_pos (mem_sdiff.1 hi).1)
  exact own.trans ((pair_sum shape d hC A.2 (Nat.succ_pos _ |>.trans_le shaped.1)).trans (congrArg (fun o : (rampAt ρ ϱ).Draw ρ × Pair =>
    real (int d.total) + (∑ i ∈ A.1 \ C, (o.1.part shape i A.1).pair + (1024 : ℝ)⁻¹ • real (o.2 - o.1.total))) (seen_ramp row d _)).symm)
end
theorem onRamp_of (core : Core) : OnRamp := by
  intro _ ρ b ϱ shape C U row hC hU K deal o
  obtain ⟨-, shaped, -, fit, -⟩ := rampRows'.2 _ row
  refine ⟨fun d hd i hi => ?_, ramp_ends core row hC hU (keyOnly_le shape shaped fit hU)⟩
  obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
  exact (congrArg (fun o : K.Draw ρ × Pair => o.1.store shape i) (seen_ramp row d _)).trans (store_opened shape d (hC hi))
end Ml87.Pingo.Proof

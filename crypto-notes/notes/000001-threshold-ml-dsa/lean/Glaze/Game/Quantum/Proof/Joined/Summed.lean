import Glaze.Game.Quantum.Statement.Summed
import Glaze.Game.Quantum.Proof.Joined.Sizes
import Glaze.Game.Quantum.Proof.Argument.Sizes
/-! # The sum with the heavy draws inside, and the edges of the figures -/
set_option exponentiation.threshold 600
noncomputable section
namespace Glaze.Game.Quantum.Summing
open Common Real JointTest _root_.Quantum OnEngine

theorem key_sq {n : Numbers} {x : ℝ} (R0 : 0 ≤ n.R) (R3 : n.R ≤ 3) (a : n.Qa ≤ 2 ^ 72) (s : n.spill ≤ 2⁻¹ ^ 272) :
    keyRoot n x ^ 2 ≤ advantageRoot n x ^ 2 + (2⁻¹ ^ 88) ^ 2 := by
  have p : (2 : ℝ) ^ (0.56 : ℝ) ≤ 2 := (rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (0.56 : ℝ) ≤ 1)).trans_eq (rpow_one 2)
  have c0 : 0 ≤ 2 ^ (0.56 : ℝ) * n.R := by positivity
  have c6 : 2 ^ (0.56 : ℝ) * n.R ≤ 2 * 3 := mul_le_mul p R3 R0 zero_le_two
  have a' : (n.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast a
  have t : n.Qa * n.spill ≤ (2⁻¹ : ℝ) ^ 200 :=
    (mul_le_mul_of_nonneg_left s (Nat.cast_nonneg _)).trans ((mul_le_mul_of_nonneg_right a' (by positivity)).trans (by norm_num))
  have b : 2 ^ (0.56 : ℝ) * n.R * (n.Qa * n.spill + 2⁻¹ ^ 180) ≤ (2⁻¹ ^ 88) ^ 2 :=
    (mul_le_mul_of_nonneg_left (add_le_add t le_rfl) c0).trans ((mul_le_mul_of_nonneg_right c6 (by positivity)).trans (by norm_num))
  unfold keyRoot advantageRoot
  rw [sq_sqrt', sq_sqrt', add_assoc, mul_add]
  exact max_le (add_le_add (le_max_left ..) b) (add_nonneg (le_max_right ..) (by positivity))
theorem summed_of {n : Numbers} {p s x c e : ℝ} (R0 : 0 ≤ n.R) (R3 : n.R ≤ 3) (a : n.Qa ≤ 2 ^ 72) (sp : n.spill ≤ 2⁻¹ ^ 272) (c0 : 0 ≤ c) (c1 : c ≤ 1.32 / 2 ^ 15)
    (h : p ≤ s + 1.0003 * (keyRoot n x ^ 2 + 2 * c * keyRoot n x) + e) : Summed p s (advantageRoot n x) c e := by
  have k := key_sq (x := x) R0 R3 a sp
  have z0 : 0 ≤ advantageRoot n x := sqrt_nonneg _
  have t0 : (0 : ℝ) ≤ 2⁻¹ ^ 88 := by positivity
  have y : keyRoot n x ≤ advantageRoot n x + 2⁻¹ ^ 88 := by
    refine le_of_sq_le_sq ?_ (add_nonneg z0 t0)
    rw [add_sq]; linarith only [k, mul_nonneg z0 t0]
  have m : c * keyRoot n x ≤ c * advantageRoot n x + 1.32 / 2 ^ 15 * 2⁻¹ ^ 88 :=
    (mul_le_mul_of_nonneg_left y c0).trans (by rw [mul_add]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right c1 t0))
  have f : (1.0003 : ℝ) * ((2⁻¹ ^ 88) ^ 2 + 2 * (1.32 / 2 ^ 15 * 2⁻¹ ^ 88)) ≤ 2⁻¹ ^ 100 := by norm_num
  unfold Summed
  generalize (2⁻¹ : ℝ) ^ 100 = u at f ⊢
  generalize ((2⁻¹ : ℝ) ^ 88) ^ 2 = v at f k
  generalize (1.32 / 2 ^ 15 * 2⁻¹ ^ 88 : ℝ) = w at f m
  linarith only [h, k, m, f]
theorem secure_of (main : SecureInFigures) : SecureSummed := fun Γ P oneKey k C R n Qr Φ r U j Z V _ ν 𝒜 q d h l m g sub c b hk meets z sp hq =>
  summed_of (zero_le_one.trans z.specified.1.caps.counts.2.2.2.2.2) z.specified.2.1 z.specified.1.caps.counts.1 sp (by positivity) le_rfl
    ((main Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m g sub c b hk meets z).2.2 hq)
theorem net_of (main : NetInFigures) : NetSummed := fun Γ P oneKey k C R n Qr r U j Z V _ ν 𝒜 q d h l sub c hk meets z sp hq =>
  summed_of (zero_le_one.trans z.specified.1.caps.counts.2.2.2.2.2) z.specified.2.1 z.specified.1.caps.counts.1 sp (by positivity) le_rfl
    ((main Γ P oneKey k C R n Qr r U j Z V ν 𝒜 q d h l sub c hk meets z).2.2 hq)

theorem spillVoid : SpillVoid := by
  intro n x hx R1 a s
  refine one_le_sqrt.2 ?_
  have p : (1 : ℝ) ≤ 2 ^ (0.56 : ℝ) := one_le_rpow (by norm_num) (by norm_num)
  have t : (1 : ℝ) ≤ n.Qa * n.spill := by
    have e : (n.Qa : ℝ) = 2 ^ 72 := by rw [a]; norm_num
    rw [e]
    calc (1 : ℝ) = 2 ^ 72 * 2⁻¹ ^ 72 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left s (by positivity)
  have u : (0 : ℝ) ≤ 2⁻¹ ^ 180 := by positivity
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le p R1) (by linarith)
theorem root_ge (n : Numbers) (N : ℕ) {q d h l : ℕ} (u : 2 ^ 125 ≤ q + h) : 1 ≤ argumentRoot n N q d h l := by
  have a := (Argument.voids q d h (2 ^ 6 * l) (N * n.Qa)).2.1 u
  have r : 0 ≤ proofRoot q d h (2 ^ 6 * l) (N * n.Qa) := by unfold proofRoot; positivity
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_rpow (le_add_of_nonneg_of_le r (one_le_sqrt.2 a)) (by norm_num))
theorem figuresEmpty : FiguresEmpty := by
  intro n N q d h l p s y y0 hq hp
  have a := root_ge n N (q := q) (d := d) (h := h) (l := l) (by omega)
  have q' : (2 : ℝ) ^ 125 ≤ q := by exact_mod_cast hq
  refine ⟨fun _ => ?_, fun _ => ?_, fun c => absurd (hq.trans c) (by norm_num)⟩
  · have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    have s1 : (2 : ℝ) ^ 125 ≤ (q : ℝ) + h + 2 ^ 89 := by linarith [show (0 : ℝ) ≤ 2 ^ 89 by positivity]
    have r : (2 : ℝ) ^ 62 ≤ √((q : ℝ) + h + 2 ^ 89) := le_sqrt_of_sq_le (le_trans (by norm_num) s1)
    have m : (1 : ℝ) ≤ 80 * ((q : ℝ) + h + 2 ^ 89) * √((q : ℝ) + h + 2 ^ 89) / 2 ^ 192 := by
      rw [le_div_iff₀ (by positivity)]
      calc (1 : ℝ) * 2 ^ 192 ≤ 80 * 2 ^ 125 * 2 ^ 62 := by norm_num
        _ ≤ _ := by gcongr
    have o : 1 ≤ otherRoots q d h := by
      have z : (0 : ℝ) ≤ 2.7 * √(d * q) / 2 ^ 96 + ((q : ℝ) + h + 2 ^ 89) / 2 ^ 133 + 3 * √q / 2 ^ 96 + 0.42 / 2 ^ 32 := by positivity
      simp only [otherRoots]; linarith
    have : 1 ≤ (y + otherRoots q d h) ^ 2 := one_le_pow₀ (by linarith)
    have : (0 : ℝ) ≤ 1.001 / 2 ^ 66 := by positivity
    linarith
  · have : 1 ≤ (y + argumentRoot n N q d h l) ^ 2 := one_le_pow₀ (by linarith)
    have : (0 : ℝ) ≤ 2 * (77 / 2 ^ 32) * (y + argumentRoot n N q d h l) := by positivity
    have : (0 : ℝ) ≤ 2 ^ (-51.4 : ℝ) := by positivity
    linarith
theorem plain_ge {q d h m cap : ℕ} {s : ℝ} (hs : 0 ≤ s) (le : s ≤ q + h) : 1440 * s ^ 3 / 2 ^ 384 ≤ proofPlain q d h m cap := by
  have r (ε) := Argument.digests_le d m cap (ε := ε) hs le
  have r₁ := r (2⁻¹ ^ 206); have r₂ := r (2⁻¹ ^ 219); have r₃ := r (2⁻¹ ^ 217); have r₄ := r (2⁻¹ ^ 198)
  have z : (0 : ℝ) ≤ digestReads h m cap / 2 ^ 192 + 17 * (((q : ℝ) + digestReads h m cap) * m / 2 ^ 384) +
    ((q : ℝ) + challengeReads h m) * m / 2 ^ 6000 + (18 * (m : ℝ)) ^ 2 / 2 ^ 512 := by positivity
  have e : 1440 * s ^ 3 / 2 ^ 384 = 4 * (360 * s ^ 3 / 2 ^ 384) := by ring
  simp only [proofPlain]
  linarith only [r₁, r₂, r₃, r₄, z, e]
theorem earlyVoid : EarlyVoid := by
  intro m cap
  refine ⟨?_, le_trans (by norm_num) (plain_ge (s := 3 * 2 ^ 123) (by positivity) (by norm_num))⟩
  have a : (1 / 2 : ℝ) ≤ √(proofPlain (2 ^ 124) (2 ^ 64) 0 m cap) :=
    le_sqrt_of_sq_le (le_trans (by norm_num) (plain_ge (s := 2 ^ 124) (by positivity) (by norm_num)))
  have b : (1 / 4 : ℝ) ≤ √(((2 ^ 64 : ℕ) : ℝ) * ((2 ^ 124 : ℕ) : ℝ) / 2 ^ 192) := le_sqrt_of_sq_le (by norm_num)
  have z : 0 ≤ 17 * √((((2 ^ 124 : ℕ) : ℝ) + digestReads 0 m cap) * m / 2 ^ 384) + √((((2 ^ 124 : ℕ) : ℝ) + challengeReads 0 m) * m / 2 ^ 6000) +
    8 * (((2 ^ 124 : ℕ) : ℝ) + digestReads 0 m cap) * √(extractions m / 2 ^ 384) := by positivity
  simp only [proofRoot]
  linarith only [a, b, z]
theorem splitCross : SplitCross := fun n N h l y y0 =>
  le_trans (by norm_num) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le y0 (root_ge n N (le_add_right (by norm_num)))) (by positivity))
theorem noDealVoid : NoDealVoid := by
  intro Γ C n Qr e q d h l x
  have w : 0 ≤ wholeBound n Qr q d h (2 * l) Γ.ρ.N Γ.ρ.m x := sq_nonneg _
  have p : seedPlain n.R h 0 Γ.ρ.N = 1 := by simp [seedPlain]
  refine one_le_pow₀ (le_add_of_le_of_nonneg (one_le_sqrt.2 ?_) (Joining.seedRoot_nonneg ..))
  rw [p]
  refine le_add_of_nonneg_left ?_
  unfold redrawn
  exact add_nonneg (add_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)))
    (mul_nonneg (exp_pos _).le (rpow_nonneg w _))
end Glaze.Game.Quantum.Summing

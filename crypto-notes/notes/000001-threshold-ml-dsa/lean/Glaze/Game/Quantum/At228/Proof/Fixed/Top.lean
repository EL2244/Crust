import Glaze.Game.Quantum.At228.Proof.Fixed.Plan
import JointTest.Proof.NonceMatrix
import Common.Tools.Renyi
import Common.Tools.Calls
import Common.Smoothing.Proof.Image
import Common.OracleGames.Proof.CountLaw
import Glaze.Game.Proof.Fixed.Top

/-! # Samplers in fixed point: the claims from their parts -/
namespace Glaze.Game.At228.Fixed
export Glaze.Game.Fixed (Composes Kit Over Slot calls_via exp_le_of finer kit le_root_two odds_le_one priceFigures price_nonneg redrawn_mono rpow_le_of split_rpow)
end Glaze.Game.At228.Fixed
noncomputable section
namespace Glaze.Game.At228.Fixed
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Real
open Finset hiding image
open scoped Matrix ENNReal
variable {Γ : Setting}

theorem recastCounts : RecastCounts := fun Γ D n A h x =>
  ⟨calls_via (fun y => by cases y <;> first | exact Prog.Calls.call _ | trivial) (h _).1,
    calls_via (fun y => by cases y <;> first | exact Prog.Calls.call _ | trivial) (h _).2⟩

theorem exists_recast (D D' : Draws Γ.ρ Γ.R) {α : Type} (A : Adversary (Draws.scheme D) α) :
    ∃ A' : Adversary (Draws.scheme D') α, (Draws.recast D') A' = (Draws.recast D) A := by
  let move (x : Move (Draws.scheme D')) : Prog (Move (Draws.scheme D')) Move.Reply x.Reply := call x
  refine ⟨fun (pub, st) => (A (pub, fun i => (st i).map fun s => (s.1, {}))).via fun
    | .oracle x => move (.oracle x) | .step i run x => move (.step i run x) | .ideal c x => move (.ideal c x)
    | .corrupt _ => pure none, funext fun ⟨pub, st⟩ => ?_⟩
  simp only [Draws.recast, via_via, Option.map_map]
  congr 1
  funext x; cases x <;> rfl

theorem redrawn_of (hF : Factors) (hC : Copies) (hU : Composes) : Redrawn := by
  intro Γ D C n Qr A ε a d sound e0 ha d0 near
  obtain ⟨env, count, eq⟩ := hF Γ C n Qr sound
  obtain ⟨A', hA⟩ := exists_recast D (.exact Γ.ρ Γ.R) A
  have a0 : 0 < a := by linarith
  have θ0 : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one a0]; exact ha
  have θ1 : 1 - 1 / a ≤ 1 := sub_le_self _ (by positivity)
  rw [eq, ← hA, ← hC, eq, hA, redrawn]
  set N := n.Qa * honest C
  set E := kit (Draws.exact Γ.ρ Γ.R)
  let Good (x : Rho × Mat) := Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 x.2
  have top {K : Kit Γ.R} {p : Over (Slot Γ) Γ.R Prop} : K.odds Γ.ρ p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (odds_le_one ..)
  have one (x : Rho × Mat) : (kit D x.2).odds Γ.ρ (env ((Draws.recast D) A) x) ≤ ind (¬ Good x) + (.ofReal (N * ε) +
      .ofReal (exp (N * d)) * (E x.2).odds Γ.ρ (env ((Draws.recast D) A) x) ^ (1 - 1 / a)) := by
    by_cases g : Good x
    swap; · exact le_add_right ((odds_le_one ..).trans_eq (ind_pos g).symm)
    have := Nonempty.intro D.listed
    have := Nonempty.intro D.committed
    choose! l c e₁ e₂ h using fun y κ => near x.2 y κ g
    have := hU _ Γ.ρ Γ.R (kit D x.2) (E x.2) (fun y κ => l y κ κ) (fun y κ => c y κ x.2 y) ε a d N _ e0 ha d0 (count ((Draws.recast D) A) x)
      fun y κ p => ⟨e₁ y κ, e₂ y κ, h y κ p⟩
    refine le_add_left ?_
    rw [← ENNReal.ofReal_toReal top, ← ENNReal.ofReal_toReal (a := (E x.2).odds ..) top,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg θ0.le, ← ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal this
  have bad : mean (Common.unif (Rho × Mat)) (fun x => ind (¬ Good x)) ≤ .ofReal (2⁻¹ ^ 219) := by
    rw [mean_unif_prod, inv_pow, ← one_div, Common.Smoothing.ofReal_half_pow]
    exact mean_le _ fun _ _ => JointTest.Proof.goodMatrices
  set y := mean (Common.unif (Rho × Mat)) fun x => (E x.2).odds Γ.ρ (env ((Draws.recast D) A) x)
  have ty : y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => odds_le_one ..)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_mono _ fun x _ => one x).trans ?_)
  rw [mean_add, mean_add, mean_const, mean_mul, add_assoc, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg θ0.le, ENNReal.ofReal_toReal ty]
  exact add_le_add bad (add_le_add_right (mul_le_mul_right (mean_rpow_le _ _ θ0 θ1) _) _)

theorem sampled_of (hR : Redrawn) (hP : Priced) : Sampled := fun Γ P e C n Qr A row sound e0 e1 meets cnt =>
  ⟨hR Γ _ C n Qr A _ _ _ sound (by positivity) (by norm_num) (price_nonneg e) (hP _ row _ P e e0 e1 meets), recastCounts Γ _ n A cnt⟩

theorem sampledUnforgeable_of (hS : Sampled) (hU : Unforgeable) : SampledUnforgeable := by
  intro Γ P e C n Qr A row sound e0 e1 meets cnt U j sp sub
  obtain ⟨a, c⟩ := hS Γ P e C n Qr A row sound e0 e1 meets cnt
  obtain ⟨b, f⟩ := hU Γ C n Qr U j _ sp sub c
  exact ⟨a.trans (redrawn_mono _ _ _ ENNReal.toReal_nonneg b), f⟩

theorem inPrint_of (hS : Sampled) (hU : Printed) {P : Routine Γ.ρ Γ.R} {C : Finset (Party Γ.ρ)} {e H d f₀ f c b : ℝ} {k : ℕ}
    (e0 : 0 ≤ e) (e1 : e ≤ 2⁻¹ ^ 42) (meets : P.Meets e) (few : Γ.ρ ∈ rows → (honest C : ℝ) ≤ H) (cost : price e ≤ d)
    (small : H * 2⁻¹ ^ 209 ≤ 1 / 2 ^ k) (big : exp (2 ^ 72 * H * d) ≤ f₀) (f1 : f₀ ≤ f) (f2 : f₀ ≤ 2 ^ c) (sum : c + 192 / 16384 + 0.47 ≤ b) :
    Routine.InPrint P C k f b := by
  intro n Qr U j A sp sub cnt cap B
  obtain ⟨a, cn⟩ := hS Γ P _ C n Qr A sp.row sp.dealer e0 e1 meets cnt
  refine (a.trans (redrawn_mono _ _ _ ENNReal.toReal_nonneg (hU Γ C n Qr U j _ sp sub cn cap))).trans ?_
  have qa : (n.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast sp.caps.counts.1
  have R1 : 1 ≤ n.R := sp.caps.counts.2.2.2.2.2
  have h7 := few sp.row
  have H0 : 0 ≤ H := (Nat.cast_nonneg _).trans h7
  have e16 : exp ((n.Qa * honest C : ℕ) * price e) ≤ f₀ := by
    refine (exp_le_exp.2 ?_).trans big
    push_cast
    exact mul_le_mul (mul_le_mul qa h7 (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)) cost (price_nonneg _)
      (mul_nonneg (pow_nonneg zero_le_two _) H0)
  have f0 : 0 ≤ f₀ := (exp_pos _).le.trans e16
  unfold redrawn
  set s : ℝ := n.total / 2 ^ (229.1 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162
  set y : ℝ := max (2⁻¹ ^ 192) (hardness U B + n.Qa * n.spill + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)
  have s0 : 0 ≤ s := add_nonneg (add_nonneg (div_nonneg (Nat.cast_nonneg _) (rpow_nonneg zero_le_two _))
    (div_nonneg (Nat.cast_nonneg _) (rpow_nonneg zero_le_two _))) (div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _))
  have y1 : (2⁻¹ : ℝ) ^ 192 ≤ y := le_max_left ..
  clear_value s y
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) y1
  have k1 : 1 ≤ 2 ^ (0.47 : ℝ) * n.R := one_le_mul_of_one_le_of_one_le (one_le_rpow one_le_two (by norm_num)) R1
  have sub := rpow_add_le_add_rpow (p := 1 - 1 / 16384) s0 (show 0 ≤ 2 ^ (0.47 : ℝ) * n.R * y by positivity) (by norm_num) (by norm_num)
  have low : (2 ^ (0.47 : ℝ) * n.R * y) ^ (1 - 1 / 16384 : ℝ) ≤ 2 ^ (0.47 : ℝ) * n.R * y * 2 ^ (192 / 16384 : ℝ) := by
    have z : (2⁻¹ : ℝ) ^ 192 ≤ 2 ^ (0.47 : ℝ) * n.R * y := y1.trans (le_mul_of_one_le_left y0.le k1)
    rw [rpow_sub (by positivity), rpow_one, div_eq_mul_inv, ← rpow_neg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((rpow_le_rpow_of_nonpos (by positivity) z (by norm_num)).trans_eq ?_) (by positivity)
    rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two, ← rpow_mul zero_le_two]; norm_num
  have fac : f₀ * 2 ^ (192 / 16384 : ℝ) * 2 ^ (0.47 : ℝ) ≤ (2 : ℝ) ^ b := by
    refine le_trans (b := 2 ^ c * 2 ^ (192 / 16384 : ℝ) * 2 ^ (0.47 : ℝ)) (by gcongr) ?_
    rw [← rpow_add two_pos, ← rpow_add two_pos]; exact rpow_le_rpow_of_exponent_le one_le_two sum
  have t1 : ((n.Qa * honest C : ℕ) : ℝ) * 2⁻¹ ^ 209 ≤ n.Qa / 2 ^ k := by
    push_cast
    have q0 := Nat.cast_nonneg (α := ℝ) n.Qa
    calc _ ≤ (n.Qa : ℝ) * H * 2⁻¹ ^ 209 := by gcongr
      _ ≤ (n.Qa : ℝ) * (1 / 2 ^ k) := by rw [mul_assoc]; gcongr
      _ = _ := by ring
  have t2 := mul_le_mul e16 (sub.trans (add_le_add_right low _)) (by positivity) f0
  have t3 := mul_le_mul_of_nonneg_right fac (show 0 ≤ n.R * y by positivity)
  have t4 := mul_le_mul_of_nonneg_right f1 (show 0 ≤ s ^ (1 - 1 / 16384 : ℝ) by positivity)
  nlinarith

theorem sampledPrinted_of (hS : Sampled) (hU : Printed) : SampledPrinted := by
  intro Γ P C
  have p := priceFigures
  have q (x : ℝ) : (0 : ℝ) < 2 ^ x := by positivity
  refine ⟨fun meets => inPrint_of hS hU (H := 20) (f₀ := 1.053) (c := 1 / (13 : ℕ)) (by positivity) (by norm_num) meets (fun row => ?_) p.1
      (by norm_num) ?_ le_rfl (le_root_two 13 (by norm_num) (by norm_num)) (by norm_num),
    fun meets few => inPrint_of hS hU (H := 7) (f₀ := 1.0162) (c := 1 / (40 : ℕ)) (by positivity) (finer.trans (by norm_num)) meets
      (fun _ => by exact_mod_cast few) p.2.1 (by norm_num) ((exp_le_exp.2 p.2.2.2).trans (exp_le_of (by norm_num) (by norm_num) (by norm_num)))
      (by norm_num) (le_root_two 40 (by norm_num) (by norm_num)) (by norm_num)⟩
  · exact_mod_cast (min_le_left ..).trans ((by decide : ∀ ρ ∈ rows, ρ.T ≤ 20) _ row)
  · have d' := rpow_le_of (x := -0.6) (y := 0.6598) 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (exp_le_exp.2 ?_).trans (exp_le_of (x := 0.05155) (by norm_num) (by norm_num) (by norm_num))
    rw [show (-80.6 : ℝ) = -0.6 - (80 : ℕ) by norm_num, split_rpow]
    exact le_trans (b := 2 ^ 72 * 20 * (0.6598 * 2⁻¹ ^ 80)) (by gcongr) (by norm_num)

end Glaze.Game.At228.Fixed

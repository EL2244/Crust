import Graupel.Proof.Resharing.Release.Costs
import Graupel.Reshare.Strong.Statement.Solvers
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Proof.Commit Graupel.Reductions
/-! # Graupel across resharing, the strong form by points: the bound over gains, and its two closed forms -/
noncomputable section
namespace Graupel.Reshare.Strong
open Classical Finset Function Common Common.Threshold Real
open Common (Gains)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Up (xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Mixed (mixed part)
open Graupel.Proof.Sign (phi)
/-- The bound over gains. -/
def gained (outer ε rows low k : ℝ) (v : Gains) (x e : ℕ → ℕ → ℝ) (M : ℕ) : ℝ :=
  outer + chances M + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ) +
    (√(Up.Held.Z1 128 (2 ^ 32) (ε + 2 ^ (-194 : ℝ)) 4096 (splitFactor * (rows + proved.eK + (√(Sign.eb caps (atSign v M) + low +
      phi ^ caps.tries * (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * k) ^ (1 - 1 / 450 : ℝ) + proved.est)) +
      Sign.xb caps (atSign v M)) ^ 2)) + ea caps engine.toEngine (atWide v M) (shifted e M) (sentWide M)) +
      xa caps engine.toEngine (atWide v M) (shifted x M) (sentWide M)) ^ 2
section
variable {p out ε rows low' all k δ : ℝ} (one : p ≤ 1) (o : 0 ≤ out) (pos : 0 ≤ ε) (r : 0 ≤ rows) (l : 0 ≤ low') (sum : all = rows + low') (c : 0 ≤ k)
include one o pos r l sum c
set_option exponentiation.threshold 600 in
theorem classical_fold {qH M : ℕ} (small : calls qH M ≤ 2 ^ 256 → 0 ≤ δ ∧ δ ≤ 1 / 2 ^ 197)
    (main : p ≤ gained out ε rows low' (k + δ) (Gains.counted qH) (fun _ _ => 0)
    (fun k n => (Gains.counted qH).factor k n (2 ^ 512)) M) : p ≤ bound (calls qH M) ε out all k := by
  have j := rejection_nonneg c
  have n0 := calls_nonneg qH M
  rw [bound, sum]
  rcases le_total (2 ^ 256) (calls qH M) with top | top
  · refine one.trans ((one_le_rpow ?_ (by norm_num)).trans (le_add_of_nonneg_left (by linarith)))
    have : 2 ≤ calls qH M / 2 ^ 255 := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  obtain ⟨e0, out⟩ := counted_outside qH M top
  obtain ⟨x0, b0, ins⟩ := counted_inside qH M
  obtain ⟨y0, y1⟩ := chances_le (D := calls qH M) M (by have : (0 : ℝ) ≤ qH := qH.cast_nonneg; unfold calls; linarith)
  obtain ⟨s0, s1⟩ := small top
  have j' := LastMessage.rejection_le c s0 s1
  have g0 := gate_nonneg (add_nonneg c s0)
  have k0 : 0 ≤ proved.eK := rpow_nonneg zero_le_two _
  rw [gained, xa_eq, Up.Held.Z1, ← mul_assoc _ splitFactor, x0, add_zero, sq_sqrt (by linarith)] at main
  generalize phi ^ caps.tries * _ = g at main g0 j'
  generalize hZ : _ + proved.eK + _ = Z at main
  have Z0 : 0 ≤ Z := by linarith
  have p0 : 0 ≤ exp (Flood.lnR 128 (2 ^ 32)) * splitFactor * Z := mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) Z0
  have p' : (exp (Flood.lnR 128 (2 ^ 32)) * splitFactor * Z) ^ (1 - 1 / 4096 : ℝ) ≤ (1.048 * Z) ^ (4095 / 4096 : ℝ) := by
    rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num]
    exact rpow_le_rpow p0 (mul_le_mul_of_nonneg_right flood_le Z0) (by norm_num)
  have p1 := rpow_nonneg p0 (1 - 1 / 4096); have p2 := rpow_nonneg zero_le_two (-194 : ℝ)
  rw [show (Gains.counted qH).hideX _ _ _ = 0 from rfl, add_zero, add_zero,
    sq_sqrt (add_nonneg (add_nonneg (add_nonneg pos p2) p1) e0)] at main
  generalize (exp (Flood.lnR 128 (2 ^ 32)) * splitFactor * Z) ^ (1 - 1 / 4096 : ℝ) = u at main p'
  generalize ea _ _ _ _ _ = w at main out
  refine (fold (δ := calls qH M / 2 ^ 257 + 1 / 2 ^ 193 + chances M) (c := 1.048) (θ := 4095 / 4096) one (add_nonneg o pos)
    (by linarith) Z0 (by norm_num) (by norm_num) (by norm_num) ?_).trans
    (add_le_add_right (rpow_le_rpow (by linarith) ?_ (by norm_num)) _)
  all_goals linarith

set_option exponentiation.threshold 600 in
theorem quantum_fold {q d h M : ℕ} (small : d * q + calls (q + h) M ≤ 2 ^ 250 → 0 ≤ δ ∧ δ ≤ 1 / 2 ^ 197)
    (main : p ≤ gained out ε rows low' (k + δ) (mixed q d h) (Proof.Mixed.part q d h) (fun _ _ => 0) M) :
    p ≤ quantumBound (d * q + calls (q + h) M) ε out all k := by
  have j := rejection_nonneg c
  have D1 : 2 ^ 21 * (M : ℝ) + 2 ^ 66 ≤ d * q + calls (q + h) M := by
    have : (0 : ℝ) ≤ d * q + 2 * (q + h : ℕ) := by positivity
    unfold calls; linarith
  have D0 : (0 : ℝ) ≤ d * q + calls (q + h) M := le_trans (by positivity) D1
  rcases le_total (2 ^ 250) (d * q + calls (q + h) M) with top | top
  · refine one.trans (le_add_of_nonneg_of_le o (one_le_pow₀ ?_))
    exact le_add_of_nonneg_of_le (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ((one_le_div (by positivity)).2 top)
  obtain ⟨δ0, δ1⟩ := small top
  have j' := LastMessage.rejection_le c δ0 δ1
  have g0 := gate_nonneg (add_nonneg c δ0)
  have k0 : 0 ≤ proved.eK := rpow_nonneg zero_le_two _
  obtain ⟨x0, b0, -⟩ := mixed_inside q d h M
  obtain ⟨s, s0, ins, ins'⟩ := mixed_room q d h M
  obtain ⟨x1, e0, t, y, t0, y0, col, ou, out'⟩ := mixed_outside q d h M
  obtain ⟨z0, z1⟩ := chances_le M D1
  have z2 : √(chances M) ≤ 0.01 * √((d * q + calls (q + h) M) / 2 ^ 252) := root_le (by norm_num) (by linarith)
  rw [gained, Up.Held.Z1, ← mul_assoc _ splitFactor, col] at main
  rw [quantumBound, sum]
  generalize phi ^ caps.tries * _ = g at main g0 j'
  generalize Sign.eb _ _ = eb at main b0 ins
  generalize Sign.xb _ _ = xb at main x0 ins'
  generalize ea _ _ _ _ _ = e at main e0 ou
  generalize xa _ _ _ _ _ = x at main x1 out'
  have low := gather (c := rows + proved.eK) (y := √(chances M)) (b := eb + low' + g)
    (b' := rows + low' + rejection k) (x' := √((d * q + calls (q + h) M) / 2 ^ 252))
    (by linarith) (sqrt_nonneg _) (by linarith) x0 s0 (by linarith) (by linarith) (by linarith)
  rw [sq_sqrt z0, add_right_comm] at low
  generalize hZ : _ + proved.eK + _ = Z at main low
  have Z0 : 0 ≤ Z := by rw [← hZ]; exact add_nonneg (add_nonneg r k0) (sq_nonneg _)
  have p0 : 0 ≤ exp (Flood.lnR 128 (2 ^ 32)) * splitFactor * Z := mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) Z0
  have p' := rpow_le_rpow p0 (mul_le_mul_of_nonneg_right flood_le Z0) (show 0 ≤ (4095 / 4096 : ℝ) by norm_num)
  have p1 := rpow_nonneg p0 (4095 / 4096)
  have p2 := (fold (a := 0) (c := 1.048) (θ := 4095 / 4096) (min_le_left 1 _) le_rfl z0 Z0 (by norm_num) (by norm_num)
    (by norm_num) (min_le_right ..)).trans ((zero_add _).trans_le (rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left low (by norm_num)) (by norm_num)))
  rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num] at main
  generalize (exp (Flood.lnR 128 (2 ^ 32)) * splitFactor * Z) ^ (4095 / 4096 : ℝ) = u at main p' p1
  generalize (1.048 * Z) ^ (4095 / 4096 : ℝ) = u₀ at p' p2
  generalize (1.048 * _ : ℝ) ^ (4095 / 4096 : ℝ) = u' at p2 ⊢
  have f1 := Flood.two_small (k := 1248) 300 (by norm_num)
  have f2 := Flood.two_small (k := 194) 194 (by norm_num)
  have f3 : (1 : ℝ) / 2 ^ 193 = 2 ^ (-193 : ℝ) := by rw [rpow_neg zero_le_two, one_div]; norm_num
  have f4 := rpow_nonneg zero_le_two (-1248 : ℝ); have f5 := rpow_nonneg zero_le_two (-194 : ℝ)
  generalize (2 : ℝ) ^ (-1248 : ℝ) = w at main f1 f4
  generalize (2 : ℝ) ^ (-194 : ℝ) = w' at main f2 f5
  rw [← f3, add_assoc (√_)]
  rcases min_le_iff.1 p2 with p3 | p3
  · refine one.trans (le_add_of_nonneg_of_le o (one_le_pow₀ (le_add_of_le_of_nonneg (one_le_sqrt.2 ?_)
      (add_nonneg (sqrt_nonneg _) (div_nonneg D0 (by norm_num))))))
    linarith [show (0 : ℝ) ≤ 1 / 2 ^ 193 by positivity]
  have up := gather (c := chances M + w) (b := ε + w' + u + e) (b' := ε + 1 / 2 ^ 193 + u') (by linarith) y0 (by linarith) x1 t0
    (by linarith) (by linarith) out'
  linarith
end

/-! ## The terms -/
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {Q : Type} {R : Q → Type} (S : Solvers F R) (A : Lister F R)
/-- Each choice of the terms for the generator and for the key raises both bounds. -/
theorem Solvers.rises {x y} (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) (asks : Asks (S.generator.run A ()) (2 ^ 64))
    {n ε : ℝ} (n0 : 0 ≤ n) (e : 0 ≤ ε) (o : ℝ) :
    S.terms A (advantage Graupel.generator) (World.rom.nma65 true) o (bound n ε) ≤ S.terms A x y o (bound n ε) ∧
    S.terms A (advantage Graupel.generator) (World.rom.nma65 true) o (quantumBound n ε) ≤ S.terms A x y o (quantumBound n ε) :=
  (Release.Solver.rises n0 e (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    (sum_nonneg fun _ _ => abs_nonneg _)) ENNReal.toReal_nonneg
    (add_le_add_left (add_le_add_right (Top.generator_term u _ asks) _) _) (f _)).imp (add_le_add_right · _) (add_le_add_right · _)
/-- The hops on the key stores, for each caller. -/
theorem stores_le (C : Finset (Seat L)) (B) : Game.chance (real F C fitting) B ≤
    max 0 ((kems L kem true).chance ((toKem F C).run B) - (kems L kem false).chance ((toKem F C).run B)) +
      ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) ((toPrf F C level).run B ()) + (prfs F false).chance ((toPrf F C 6).run B) := by
  obtain ⟨l, l'⟩ := Keys.lasting E L kem F C B
  obtain ⟨b, b'⟩ := Keys.capsules E L kem F C B
  obtain ⟨c, c', -⟩ := Keys.derived E L kem F C B
  have k1 := le_max_right 0 ((kems L kem true).chance ((toKem F C).run B) - (kems L kem false).chance ((toKem F C).run B))
  have k2 (n : ℕ) : (prfs F true).chance ((toPrf F C n).run B) - (prfs F false).chance ((toPrf F C n).run B) ≤
      advantage (prfs F) ((toPrf F C n).run B ()) := le_abs_self _
  have k3 := k2 1; have k4 := k2 2; have k5 := k2 4; have k6 := k2 5; have k7 := k2 6
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  linarith
theorem counted_signs (q : ℕ) : Sign.Positive (Gains.counted q) ∧ ∀ k m, (0 : ℝ) ≤ 0 ∧ 0 ≤ (Gains.counted q).factor k m (2 ^ 512) :=
  ⟨fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity, fun k n =>
    ⟨le_rfl, by have := pairs_nonneg (k * q + n); push_cast at this; simp only [Gains.counted]; positivity⟩⟩
theorem mixed_signs (q d h : ℕ) : Sign.Positive (mixed q d h) ∧ ∀ k m, 0 ≤ part q d h k m ∧ (0 : ℝ) ≤ 0 :=
  ⟨fun _ _ _ _ _ => by simp only [mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity,
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩⟩
end Graupel.Reshare.Strong

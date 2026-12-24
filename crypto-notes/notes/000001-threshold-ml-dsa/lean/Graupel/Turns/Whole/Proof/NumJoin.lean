import Graupel.Turns.Whole.Proof.NumGains
/-! # Graupel with tokens: the closed bounds -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Finset Function Common Common.Threshold Real
open Graupel.Proof Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Mixed (mixed part)
open Graupel.Proof.Sign (phi eCell eTau eName eSeed eSmooth eApart)
open Graupel.Proof.Sign.Tokens (eToken eMask flag eb xb)
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

theorem chance_le_one {α : Type} (win : Goal (scheme F Z) α) (A) : chance F Z win C A ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
/-- The bound over gains, with the names of the problems. -/
theorem gained_le (A : Adversary F Z (Forgery types)) {ε v x e M}
    (x0 : 0 ≤ xa caps engine.toEngine (atWide v M) (shifted x M) (sentWide M)) : gained F Z C A ε v x e M ≤
    outer F Z C A + 1 / 2 ^ 257 + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ) +
    (√(ε + 2 ^ (-194 : ℝ) + (exp (Flood.lnR Z.N 0) * (splitFactor * (eMask + (advOpening F Z C A + advCircular F Z C A + proved.eK +
      (√(eb caps (atSign v M) + (advLock F Z C A + advGenerator F Z C A) + caps.tries * eToken + phi ^ caps.tries *
      (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (2 ^ (1.21 : ℝ) * advForgery F Z C A + beside v M)) ^
        (1 - 1 / 450 : ℝ) + proved.est)) + xb caps (atSign v M)) ^ 2)))) ^ (1 - 1 / 4096 : ℝ) +
      ea caps engine.toEngine (atWide v M) (shifted e M) (sentWide M)) +
      xa caps engine.toEngine (atWide v M) (shifted x M) (sentWide M)) ^ 2 := by
  rw [gained, Up.Held.Z1, below_eq]
  have r := rows_nonneg F Z C A
  have k0 : 0 ≤ proved.eK := rpow_nonneg zero_le_two _
  generalize hz : _ + proved.eK + _ = z
  have z0 : 0 ≤ z := by rw [← hz]; exact add_nonneg (add_nonneg r k0) (sq_nonneg _)
  have a := rpow_le_rpow (mul_nonneg (exp_pos (Flood.lnR Z.N 0)).le (add_nonneg (mul_nonneg (sq_nonneg _) z0) tokens_le.1))
    (mul_le_mul_of_nonneg_left (under_split (z := z)) (exp_pos _).le) (show 0 ≤ (1 - 1 / 4096 : ℝ) by norm_num)
  exact add_le_add_right (pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) x0)
    (add_le_add_left (sqrt_le_sqrt (add_le_add_left (add_le_add_right a _) _)) _) 2) _
set_option exponentiation.threshold 600 in
/-- The bound for a classical adversary. -/
theorem classical (hops : Hops) (A : Adversary F Z (Forgery types)) {ε : ℝ} {qH M : ℕ} (fit : Z.Fit) (few : #C ≤ Z.f)
    (pos : 0 ≤ ε) (right : E.Correct ε) (b : Bounded F Z A qH M) : chance F Z (clean F Z) C A ≤
    tokensBound (calls qH M) ε (outer F Z C A) (machinery F Z C A) (2 ^ (1.21 : ℝ) * advForgery F Z C A) := by
  have one := chance_le_one F Z C (clean F Z) A; have o := outer_nonneg F Z C A; have most := fit.2.2.2
  obtain ⟨m0, k1, k2⟩ := tokens_le
  have gains : (Gains.counted qH).Bounds Move.isOracle A := (Hop.Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1
  have main := le_gained (A := A) hops fit few pos right gains ((Commit.parted _ _ _ _ _).1 A _ gains)
    (fun x => (b x).2) (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    fun k n => ⟨le_rfl, by
      have := pairs_nonneg (k * qH + n); push_cast at this; simp only [Gains.counted]; positivity⟩
  have r := rows_nonneg F Z C A; have l := low_nonneg F Z C A
  have c := core_nonneg F Z C A
  have j := rejection_nonneg c
  have n0 := calls_nonneg qH M; have n2 := sq_nonneg (calls qH M)
  unfold tokensBound machinery
  rcases le_total (2 ^ 256) (calls qH M) with top | top
  · refine one.trans ((one_le_rpow ?_ (by norm_num)).trans (le_add_of_nonneg_left (by linarith)))
    have := pow_le_pow_left₀ (by positivity) top 2
    linarith
  obtain ⟨e0, out⟩ := counted_outside qH M
  obtain ⟨x0, b0, ins⟩ := counted_inside qH M
  obtain ⟨s0, s1⟩ := counted_beside qH M top
  have j' := LastMessage.rejection_le c s0 s1
  have g0 := gate_nonneg (add_nonneg c s0)
  have k0 : 0 ≤ proved.eK := rpow_nonneg zero_le_two _
  replace main := main.trans (gained_le F Z C A (by rw [xa_eq]; exact add_nonneg le_rfl le_rfl))
  rw [xa_eq, ← mul_assoc _ splitFactor, x0, add_zero, sq_sqrt (by linarith)] at main
  generalize phi ^ caps.tries * _ = g at main g0 j'
  generalize hZ : eMask + _ = W at main
  have Z0 : 0 ≤ W := by linarith
  have p0 : 0 ≤ exp (Flood.lnR Z.N 0) * splitFactor * W := mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) Z0
  have p' : (exp (Flood.lnR Z.N 0) * splitFactor * W) ^ (1 - 1 / 4096 : ℝ) ≤ (1.048 * W) ^ (4095 / 4096 : ℝ) := by
    rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num]
    exact rpow_le_rpow p0 (mul_le_mul_of_nonneg_right (flood_le most) Z0) (by norm_num)
  have p1 := rpow_nonneg p0 (1 - 1 / 4096); have p2 := rpow_nonneg zero_le_two (-194 : ℝ)
  rw [show (Gains.counted qH).hideX _ _ _ = 0 from rfl, add_zero, add_zero,
    sq_sqrt (add_nonneg (add_nonneg (add_nonneg pos p2) p1) e0)] at main
  generalize (exp (Flood.lnR Z.N 0) * splitFactor * W) ^ (1 - 1 / 4096 : ℝ) = u at main p'
  generalize ea _ _ _ _ _ = w at main out
  refine (fold (δ := calls qH M ^ 2 / 2 ^ 514 + calls qH M / 2 ^ 320 + 1 / 2 ^ 193) (c := 1.048) (θ := 4095 / 4096) one (add_nonneg o pos) (by linarith) Z0
    (by norm_num) (by norm_num) (by norm_num) ?_).trans (add_le_add_right (rpow_le_rpow (by linarith) ?_ (by norm_num)) _)
  all_goals linarith
set_option exponentiation.threshold 600 in
/-- The bound for a quantum adversary. -/
theorem quantum (hops : Hops) (B : Quantum.Attacker (Given E) (Move (scheme F Z)) Move.Reply (Forgery types)) {ε : ℝ}
    {q d h M : ℕ} (fit : Z.Fit) (few : #C ≤ Z.f) (pos : 0 ≤ ε) (right : E.Correct ε) (caps' : B.Caps Move.isOracle 1 q d h)
    (sends : ∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) : let A : Adversary F Z (Forgery types) := B.shadow
    chance F Z (clean F Z) C A ≤ quantumTokensBound (d * q + calls (q + h) M) ε (outer F Z C A) (machinery F Z C A)
      (2 ^ (1.21 : ℝ) * advForgery F Z C A) := by
  intro A
  have one := chance_le_one F Z C (clean F Z) A; have o := outer_nonneg F Z C A; have most := fit.2.2.2
  obtain ⟨m0, k1, k2⟩ := tokens_le
  have main := le_gained (A := A) hops fit few pos right (Mixed.meets _ _ _ _ _ B q d h caps').1
    (Mixed.meets _ _ _ _ _ B q d h caps').2 sends
    (fun _ _ _ _ _ => by simp only [mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
  have r := rows_nonneg F Z C A; have l := low_nonneg F Z C A
  have c := core_nonneg F Z C A
  have j := rejection_nonneg c
  rcases le_total (2 ^ 250) (d * q + calls (q + h) M) with top | top
  · refine one.trans (le_add_of_nonneg_of_le o (one_le_pow₀ ?_))
    exact le_add_of_nonneg_of_le (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ((one_le_div (by positivity)).2 top)
  obtain ⟨δ0, δ1⟩ := mixed_beside q d h M top
  have j' := LastMessage.rejection_le c δ0 δ1
  have g0 := gate_nonneg (add_nonneg c δ0)
  have k0 : 0 ≤ proved.eK := rpow_nonneg zero_le_two _
  obtain ⟨x0, b0, s, s0, ins, ins'⟩ := mixed_inside q d h M
  obtain ⟨x1, e0, t, y, t0, y0, col, out, out'⟩ := mixed_outside q d h M
  replace main := main.trans (gained_le F Z C A x1)
  rw [← mul_assoc _ splitFactor, ← add_assoc eMask, col] at main
  unfold quantumTokensBound machinery
  generalize phi ^ caps.tries * _ = g at main g0 j'
  generalize eb _ _ = eb at main b0 ins
  generalize xb _ _ = xb at main x0 ins'
  generalize ea _ _ _ _ _ = e at main e0 out
  generalize xa _ _ _ _ _ = x at main x1 out'
  have low := gather (c := eMask + (advOpening F Z C A + advCircular F Z C A + proved.eK)) (y := 0)
    (b := eb + (advLock F Z C A + advGenerator F Z C A) + caps.tries * eToken + g) (b' := advOpening F Z C A +
      advCircular F Z C A + advGenerator F Z C A + advLock F Z C A + 2 ^ (-131.9 : ℝ) +
      rejection (2 ^ (1.21 : ℝ) * advForgery F Z C A))
    (by linarith) le_rfl (by linarith) x0 s0 (by linarith) (by linarith) ((add_zero xb).symm ▸ ins')
  rw [zero_pow two_ne_zero, add_zero] at low
  generalize hZ : eMask + _ + _ = W at main low
  have Z0 : 0 ≤ W := by rw [← hZ]; exact add_nonneg (add_nonneg m0 (add_nonneg r k0)) (sq_nonneg _)
  have p0 : 0 ≤ exp (Flood.lnR Z.N 0) * splitFactor * W := mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) Z0
  have p' := rpow_le_rpow p0 (mul_le_mul (flood_le most) low Z0 (by norm_num)) (show 0 ≤ (4095 / 4096 : ℝ) by norm_num)
  have p1 := rpow_nonneg p0 (4095 / 4096)
  rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num] at main
  generalize (exp (Flood.lnR Z.N 0) * splitFactor * W) ^ (4095 / 4096 : ℝ) = u at main p' p1
  dsimp only
  generalize (1.048 * _ : ℝ) ^ (4095 / 4096 : ℝ) = u' at p' ⊢
  have f1 := Flood.two_small (k := 1248) 300 (by norm_num)
  have f2 := Flood.two_small (k := 194) 194 (by norm_num)
  have f3 : (1 : ℝ) / 2 ^ 193 = 2 ^ (-193 : ℝ) := by rw [rpow_neg zero_le_two, one_div]; norm_num
  have f4 := rpow_nonneg zero_le_two (-1248 : ℝ); have f5 := rpow_nonneg zero_le_two (-194 : ℝ)
  generalize (2 : ℝ) ^ (-1248 : ℝ) = w at main f1 f4
  generalize (2 : ℝ) ^ (-194 : ℝ) = w' at main f2 f5
  rw [← f3]
  have up := gather (c := 1 / 2 ^ 257 + w) (b := ε + w' + u + e) (b' := ε + 1 / 2 ^ 193 + u') (by linarith) y0 (by linarith) x1 t0
    (by linarith) (by linarith) out'
  rw [add_assoc (√_)]
  linarith
theorem unless_barred_of (h : Hops) : UnlessBarred := fun E F Z C moment _ A _ _ fit few pos right b =>
  (h.split E F Z C A fit few moment).trans (add_le_add_right (classical F Z C h A fit few pos right b) _)
theorem quantum_unless_barred_of (h : Hops) : QuantumUnlessBarred := fun E F Z C moment _ B _ _ _ _ fit few pos right caps' sends =>
  (h.split E F Z C _ fit few moment).trans (add_le_add_right (quantum F Z C h B fit few pos right caps' sends) _)
theorem members_alone_of (c : UnlessBarred) (q : QuantumUnlessBarred) (n : NoApprovers) : MembersAlone :=
  fun E F Z C moment ε fit few pos right no =>
    ⟨fun A qH M b => by simpa only [n E F Z C _ A no, zero_add] using c E F Z C moment ε A qH M fit few pos right b,
      fun B q' d h M caps' sends => (q E F Z C moment ε B q' d h M fit few pos right caps' sends).trans_eq
        ((congrArg (· + _) (n E F Z C _ B.shadow no)).trans (zero_add _))⟩
theorem unforgeable_of (t : UnlessBarred) (a : Approvals) : Unforgeable := fun E F Z C moment ε A qH M fit few pos right b => by
  have u := t E F Z C moment ε A qH M fit few pos right b
  have v := a E F Z C _ A qH M b
  unfold tokensBound at u ⊢
  linarith
end Graupel.Turns.Whole

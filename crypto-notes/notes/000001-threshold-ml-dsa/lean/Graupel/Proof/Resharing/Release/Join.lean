import Graupel.Proof.Release.Main
import Graupel.Proof.Resharing.LastMessageMain
import Graupel.Proof.Resharing.Release.Mirror
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Proof.Commit Graupel.Reductions
/-! # Graupel across resharing at a true release: the hops joined -/
noncomputable section
namespace Graupel.Reshare.Release
open Classical Finset Function Common Common.Threshold Real
open Common (Layer Gains Sends)
open Common.Gains (counted)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Two
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Mixed (mixed part)
open Graupel.Proof.Sign (phi eCell)
attribute [local irreducible] rings
def gained (outer ε rows low k : ℝ) (v : Gains) (x e : ℕ → ℕ → ℝ) (M : ℕ) : ℝ :=
  outer + chances M + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ) +
    (√(Up.Held.Z1 128 (2 ^ 32) (ε + 2 ^ (-194 : ℝ)) 4096 (splitFactor * (rows + proved.eK + (√(Sign.eb caps (atSign v M) + low +
      phi ^ caps.tries * (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (k + LastMessage.beside v M)) ^ (1 - 1 / 450 : ℝ) + proved.est)) +
      Sign.xb caps (atSign v M)) ^ 2)) + ea caps engine.toEngine (atWide v M) (shifted e M) (sentWide M)) +
      xa caps engine.toEngine (atWide v M) (shifted x M) (sentWide M)) ^ 2
section
variable {p out ε rows low' all k : ℝ} (one : p ≤ 1) (o : 0 ≤ out) (pos : 0 ≤ ε) (r : 0 ≤ rows) (l : 0 ≤ low') (sum : all = rows + low') (c : 0 ≤ k)
include one o pos r l sum c
set_option exponentiation.threshold 600 in
theorem classical_fold {qH M : ℕ} (main : p ≤ gained out ε rows low' k (Gains.counted qH) (fun _ _ => 0)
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
  obtain ⟨s0, s1⟩ := counted_beside qH M top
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
theorem quantum_fold {q d h M : ℕ} (main : p ≤ gained out ε rows low' k (mixed q d h) (Proof.Mixed.part q d h) (fun _ _ => 0) M) :
    p ≤ quantumBound (d * q + calls (q + h) M) ε out all k := by
  have j := rejection_nonneg c
  have D1 : 2 ^ 21 * (M : ℝ) + 2 ^ 66 ≤ d * q + calls (q + h) M := by
    have : (0 : ℝ) ≤ d * q + 2 * (q + h : ℕ) := by positivity
    unfold calls; linarith
  have D0 : (0 : ℝ) ≤ d * q + calls (q + h) M := le_trans (by positivity) D1
  rcases le_total (2 ^ 250) (d * q + calls (q + h) M) with top | top
  · refine one.trans (le_add_of_nonneg_of_le o (one_le_pow₀ ?_))
    exact le_add_of_nonneg_of_le (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ((one_le_div (by positivity)).2 top)
  obtain ⟨δ0, δ1⟩ := mixed_beside q d h M top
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
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (A : Adversary F)
def upper : ℝ := advantage openingLwe (Graupel.Release.toOpening.run (central F C A) ()) +
  advantage circular (Graupel.Release.toCircular.run (central F C A) ())
set_option exponentiation.threshold 600 in
def lower : ℝ := (∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run
    ((Graupel.Release.toLock caps engine).run (freshBlocks F C A)) ())) +
  advantage generator ((Graupel.Release.toBlocks caps engine).run (tableless F C A) ())
theorem asks_blocks : Asks ((Graupel.Release.toBlocks caps engine).run (tableless F C A) ()) (2 ^ 64) :=
  Graupel.Release.blocks_sends caps engine _ ()
attribute [local irreducible] Leaves in
theorem hinted (i) : Leaves Key.Hinted (freshBlocks F C A i) :=
  LastMessage.hinted_inner (E := engine) (Graupel.Release.hinted_sign (rosters E C) caps (2 ^ 32) (Reshare.hinted F C A)) i
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem sign_le {v : Gains} {M : ℕ} (p : Sign.Positive (atSign v M)) (b : (atSign v M).Bounds Sign.Call.isOra (central F C A)) :
    (Graupel.Release.sign caps engine).chance (central F C A) ≤ splitFactor * (upper F C A + proved.eK +
      (√(Sign.eb caps (atSign v M) + lower F C A + phi ^ caps.tries *
        (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (2 ^ (1.21 : ℝ) * core F C A +
          LastMessage.beside v M)) ^ (1 - 1 / 450 : ℝ) + proved.est)) + Sign.xb caps (atSign v M)) ^ 2) := by
  have h := Graupel.Release.hops
  have P := Actual.premised caps _ _ _ _ ready
  have b1 := (Sign.through _).1 engine _ b
  have y := h.ending caps engine.toEngine (freshBlocks F C A) _ rfl LastMessage.capped p.under.under
    ((Sign.through _).2 _ b1) (hinted F C A)
  simp only [Gains.under, max_self, mul_zero, add_zero] at y
  have y' := y.trans (le_of_le_of_eq (add_le_add_left (LastMessage.unseen_fold ENNReal.toReal_nonneg
    (p _ _ _ _ (by unfold eCell; positivity)).2.1) _) (add_assoc ..))
  have low := Graupel.Release.core_le h P _ p.under b1 y'
  have e : Sign.xb caps ((atSign v M).under (max · 1) 0) = Sign.xb caps (atSign v M) ∧
      Sign.eb caps ((atSign v M).under (max · 1) 0) = Sign.eb caps (atSign v M) := by
    simp only [Sign.xb, Sign.eb, Gains.under, max_self, mul_zero, add_zero, and_self]
  rw [e.1, e.2] at low
  have d : lower F C A = _ := congrArg₂ (· + ·) (sum_congr rfl fun m _ => lock_eq (lock_asks _ m _)) (generator_eq (asks_blocks F C A))
  rw [d]
  exact (h.rows _ (central F C A) P).trans (mul_le_mul_of_nonneg_left ((add_le_add_left low _).trans_eq (add_comm ..)) (sq_nonneg _))
set_option exponentiation.threshold 600 in
theorem le_gained {ε v x e M} (fits : Fits C) (pos : 0 ≤ ε) (right : E.Correct ε) (gains : v.Bounds Move.isOracle A)
    (parts : Commit.Parts Move.isOracle A x e) (sends : Sends Move.isOracle A M) (signs : Sign.Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) :
    forge F C A ≤ gained (outer F C A) ε (upper F C A) (lower F C A) (2 ^ (1.21 : ℝ) * core F C A) v x e M := by
  have h := Graupel.Release.hops
  have r := ranged E L C ε fits pos right
  have lim := limits_pass E L kem F C .opened A fits v x e M gains parts sends signs signs'
  obtain ⟨g, s⟩ := Wide.through caps engine _ (rosters E C) (links F C) _ _ _ _ lim.gains lim.sends
  have w := (Up.Held.through caps (2 ^ 32) engine _ (rosters E C) Sign.Output _ _).2 _ (fun a _ _ => a) _ g s
  have sign := sign_le F C A (v := v) (M := M) (fun _ _ _ _ u => signs _ _ _ _ u)
    ((Graupel.Release.counts_toSign (rosters E C) caps (2 ^ 32) _).gains w.2 le_rfl w.1)
  have wide := Graupel.Release.wide_le h (N := links F C) r.fits _ lim (Graupel.Release.handed_le h r _ sign)
  have a := layered F C A
  obtain ⟨l, l'⟩ := Keys.lasting E L kem F C (caller F C A)
  obtain ⟨b, b'⟩ := Keys.capsules E L kem F C (caller F C A)
  obtain ⟨c, c', c''⟩ := Keys.derived E L kem F C (caller F C A)
  have d := Keys.tagged E L kem F C (caller F C A) _ (tests F C _ A M sends :)
  have d' : Game.chance (named F C 1 sound) (caller F C A) = (staged F C (verdict F (Apart F)) 1).chance A := (chance_comp ..).symm
  have f := coins F C (verdict F (Apart F)) A; have f' := novel F C A; have p := placed F C A
  have m := mus F C A v M gains sends; have z := sorted_ge F C A; have i := Mirror.free_mirrors F C Mirror.hands fits A
  have k1 := le_max_right 0 ((kems L kem true).chance ((toKem F C).run (caller F C A)) - (kems L kem false).chance ((toKem F C).run (caller F C A)))
  have k2 (n : ℕ) : (prfs F true).chance ((toPrf F C n).run (caller F C A)) - (prfs F false).chance ((toPrf F C n).run (caller F C A)) ≤
      advantage (prfs F) ((toPrf F C n).run (caller F C A) ()) := le_abs_self _
  have k3 := k2 1; have k4 := k2 2; have k5 := k2 4; have k6 := k2 5; have k7 := k2 6
  refine le_trans (b := outer F C A + chances M + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ) +
    (Graupel.Release.wide (rosters E C) (links F C) caps (2 ^ 32)).chance ((toWide F C).run A)) ?_ (add_le_add le_rfl wide)
  rw [outer, chances, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  have join {s1 s2 s3 s4 s5 s6 w t1 t2 cc e : ℝ} (f : s1 ≤ s2 + t1) (f' : s2 ≤ s3 + t2) (p : s3 ≤ s4) (m : s4 ≤ s5 + cc) (z : s5 ≤ s6)
    (i : s6 ≤ w + e) : s1 ≤ t1 + t2 + (cc + e + w) := by linarith
  have j := join f f' p m z i
  rw [add_assoc (_ + _) (v.collide ..), add_assoc (_ + _) (_ + _)]
  refine le_trans ?_ (add_le_add le_rfl ((le_refl _).trans_eq rfl))
  generalize v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ) + _ = y at j ⊢
  linarith
theorem signs : forge F C A ≤ 1 ∧ 0 ≤ outer F C A ∧ 0 ≤ upper F C A ∧ 0 ≤ lower F C A ∧ machinery F C A = upper F C A + lower F C A ∧
    0 ≤ 2 ^ (1.21 : ℝ) * core F C A :=
  ⟨ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..),
    add_nonneg (add_nonneg ENNReal.toReal_nonneg (le_max_left ..)) (sum_nonneg fun _ _ => abs_nonneg _), add_nonneg (abs_nonneg _) (abs_nonneg _),
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _), by unfold machinery upper lower; ring,
    mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg⟩
theorem unforgeable : Unforgeable := fun E L kem F C ε A qH M fits pos right b => by
  have gains : (Gains.counted qH).Bounds Move.isOracle A := (Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1
  obtain ⟨one, o, r, l, s, c⟩ := signs F C A
  exact classical_fold one o pos r l s c (le_gained F C A fits pos right gains ((parted _ _ _ _ _).1 A _ gains)
    (fun x => (b x).2) (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    fun k n => ⟨le_rfl, by have := pairs_nonneg (k * qH + n); push_cast at this; simp only [Gains.counted]; positivity⟩)
theorem quantumUnforgeable : QuantumUnforgeable := fun E L kem F C ε B q d h M fits pos right caps' sends => by
  intro A
  obtain ⟨one, o, r, l, s, c⟩ := signs F C A
  exact quantum_fold one o pos r l s c (le_gained F C A fits pos right (Mixed.meets _ _ _ _ _ B q d h caps').1
    (Mixed.meets _ _ _ _ _ B q d h caps').2 sends
    (fun _ _ _ _ _ => by simp only [mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩)
end Graupel.Reshare.Release

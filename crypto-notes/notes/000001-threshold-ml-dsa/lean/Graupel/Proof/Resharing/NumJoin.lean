import Graupel.Proof.Resharing.NumThrough
import Graupel.Proof.Top.NumQuantum
open Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Reductions
/-! # Graupel across resharing: the hops joined, and the closed bounds -/
noncomputable section
namespace Graupel.Reshare
open Classical Finset Function Common Common.Threshold Real
open Common (Gains Sends)
open Common.Gains (counted)
open Graupel.Proof.Two
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Up.Held (forging)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Mixed (mixed part)
open Graupel.Proof.Sign (phi eCell eTau eName eSeed eSmooth eApart)
attribute [local irreducible] rings

theorem ranged : Ranged := fun E L C ε fits pos h =>
  Two.Actual.handed caps _ _ _ _ E.host _ _ _ (rosters E C) ε 4096 ready
    (fun r => ⟨(fits.2 r).2.1, (fits.2 r).2.2, by
      show #(kept C r) < L.t r
      unfold kept
      split_ifs with a b
      exacts [a ▸ fits.1, b, (fits.2 r).1]⟩) le_rfl (by norm_num) le_rfl (fun _ zero => zero ▸ rfl)
    (h.kept pos (L.t 0) (L.n 0) (bad C 0))

variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment) (A : Adversary F)
theorem hinted (i) : Leaves Key.Hinted ((toHanded (rosters E C) (links F C) caps _).run
    ((Reductions.control (rosters E C) (links F C) caps _).run ((toWide F C).run A)) i) := by
  have few (f : Forgery (types L kem.EK)) : Key.Hinted (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  have a (i) : Leaves Key.Hinted ((toWide F C).run A i) := by
    refine Key.leaves_run (P := fun _ => True) _ (fun _ => Hop.leaves_true _) (fun f _ _ => ?_) i; exact few f
  have b (i) : Leaves (fun o : Sign.Output × _ => Key.Hinted o.1)
      ((Reductions.control (rosters E C) (links F C) caps _).run ((toWide F C).run A) i) := by
    refine Key.leaves_run _ a (fun _ _ h => ?_) i; exact h
  refine Key.leaves_run _ b (fun _ _ h => ?_) i; exact h
/-- The terms on the table's rows, and those on the generator and the lock. -/
def upper : ℝ := advantage openingLwe (toOpening.run (central F C A) ()) +
  advantage circular (toCircular.run (central F C A) ())
set_option exponentiation.threshold 600 in
def lower : ℝ :=
  (∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run ((toLock caps engine).run (freshBlocks F C A)) ())) +
  advantage generator ((toBlocks caps engine).run (tableless F C A) ())
theorem machinery_eq : machinery F C A = upper F C A + lower F C A := by unfold machinery upper lower; ring
theorem upper_nonneg : 0 ≤ upper F C A := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem lower_nonneg : 0 ≤ lower F C A := add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
theorem outer_nonneg : 0 ≤ outer F C moment A :=
  add_nonneg (add_nonneg ENNReal.toReal_nonneg (le_max_left ..)) (sum_nonneg fun _ _ => abs_nonneg _)
theorem core_nonneg : 0 ≤ core F C A := ENNReal.toReal_nonneg
theorem forge_le_one : forge F moment C A ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
theorem asks_blocks : Asks ((toBlocks caps engine).run (tableless F C A) ()) (2 ^ 64) :=
  (Sign.profiles caps engine).2.2.2.2.1.2 (tableless F C A) ()
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem ended_eq (v f rows y) : Key.ended caps engine proved v f rows (central F C A) y = f * (rows +
    (√(Sign.eb caps v + lower F C A + phi ^ caps.tries * (proved.CG *
      (proved.eγ + proved.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + proved.est)) + Sign.xb caps v) ^ 2) := by
  have d : lower F C A = _ :=
    congrArg₂ (· + ·) (sum_congr rfl fun m _ => lock_eq (lock_asks _ m _)) (generator_eq (asks_blocks F C A))
  rw [d]; rfl

/-! ## The bound over gains -/
/-- The terms on tags, on repeated strings and on nonces. -/
def chances (M : ℕ) : ℝ := 1 / 2 ^ 321 + (256 * (M + 2) : ℕ) / 2 ^ 256 + 1 / 2 ^ 255 + 1 / 2 ^ 440
def below (ε : ℝ) (v : Gains) (x e : ℕ → ℕ → ℝ) (M : ℕ) : ℝ :=
  (√(Up.Held.Z1 128 (2 ^ 32) (ε + 2 ^ (-194 : ℝ)) 4096 (Key.ended caps engine proved (atSign v M) splitFactor
    (upper F C A + proved.eK) (central F C A) (core F C A + looping v M)) +
    ea caps engine.toEngine (atWide v M) (shifted e M) (sentWide M)) +
    xa caps engine.toEngine (atWide v M) (shifted x M) (sentWide M)) ^ 2
/-- All hops above the game on single attempts. -/
structure Hops : Prop where
  (la : Layered) (ls : Lasting) (ca : Capsules) (de : Derived) (ta : Tagged) (te : Tests) (fr : Fresh) (pl : Placed) (mu : Mus)
  (mi : Mirrors) (th : Through) (ra : Ranged)
set_option exponentiation.threshold 600 in
/-- The hops above the ideal game. -/
theorem forge_le_ideal (h : Hops) {v : Gains} {M} (fits : Fits C) (gains : v.Bounds Move.isOracle A) (sends : Sends Move.isOracle A M) :
    forge F moment C A ≤ outer F C moment A + chances M + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) +
      (ideal F C moment).chance A := by
  have a := h.la E L kem F C moment A fits
  obtain ⟨l, l'⟩ := h.ls E L kem F C (caller F C moment A)
  obtain ⟨b, b'⟩ := h.ca E L kem F C (caller F C moment A)
  obtain ⟨c, c', c''⟩ := h.de E L kem F C (caller F C moment A)
  have d := h.ta E L kem F C (caller F C moment A) _ (h.te E L kem F C moment A fits M sends)
  have d' : Game.chance (named F C 1 sound) (caller F C moment A) = (staged F C moment 1 (Apart F)).chance A :=
    (chance_comp ..).symm
  obtain ⟨f, f'⟩ := h.fr E L kem F C moment A fits
  have p := h.pl E L kem F C moment A fits
  have m := h.mu E L kem F C moment A fits v M gains sends
  have k1 := le_max_right 0 ((kems L kem true).chance ((toKem F C).run (caller F C moment A)) -
    (kems L kem false).chance ((toKem F C).run (caller F C moment A)))
  have k2 (second : ℕ) : (prfs F true).chance ((toPrf F C second).run (caller F C moment A)) -
      (prfs F false).chance ((toPrf F C second).run (caller F C moment A)) ≤
      advantage (prfs F) ((toPrf F C second).run (caller F C moment A) ()) := le_abs_self _
  have k3 := k2 1; have k4 := k2 2; have k5 := k2 4; have k6 := k2 5; have k7 := k2 6
  rw [outer, chances, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  linarith
set_option exponentiation.threshold 600 in
theorem forge_le_gained (h : Hops) {ε v x e M} (fits : Fits C) (pos : 0 ≤ ε) (right : E.Correct ε)
    (gains : v.Bounds Move.isOracle A) (parts : Commit.Parts Move.isOracle A x e) (sends : Sends Move.isOracle A M)
    (signs : Sign.Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) :
    forge F .opened C A ≤ outer F C .opened A + chances M + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ) +
      below F C A ε v x e M := by
  have r := h.ra E L C ε fits pos right
  have lim := h.th E L kem F C .opened A fits v x e M gains parts sends signs signs'
  obtain ⟨g, s⟩ := Wide.through caps engine _ (rosters E C) (links F C) _ _ _ _ lim.gains lim.sends
  have low := Key.handed_le (H := 2 ^ 32) (L := proved) r (Actual.premised caps _ _ _ _ ready) _ _
    (by exact fun _ _ _ _ h => signs _ _ _ _ h) g s (hinted F C A) (sq_nonneg _)
    (rows_hop _ (Actual.premised caps _ _ _ _ ready))
  have wide : (wideGame F C).chance ((toWide F C).run A) ≤ below F C A ε v x e M :=
    simulated caps (2 ^ 32) engine _ (rosters E C) (links F C) _ _ (fun a _ _ => a) forging _ r.fits (fair _).1 (fair _).2
      _ _ _ _ lim _ low
  have a := forge_le_ideal F C .opened A h fits gains sends
  have i := h.mi E L kem F C .opened A fits
  linarith

/-! ## Sizes -/
theorem flood_le : exp (Flood.lnR 128 (2 ^ 32)) * splitFactor ≤ 1.048 := by
  have l : Flood.lnR 128 (2 ^ 32) ≤ 0.04671 := (Flood.lnR_le (P := 16384) _ rfl).trans (by norm_num)
  refine (mul_le_mul_of_nonneg_right ((exp_le_exp.2 l).trans
    (exp_bound' (n := 3) (by norm_num) (by norm_num) (by norm_num))) (sq_nonneg _)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial, splitFactor]
set_option exponentiation.threshold 600 in
theorem chances_le {D : ℝ} (M : ℕ) (h : 2 ^ 21 * M + 2 ^ 66 ≤ D) : 0 ≤ chances M ∧ chances M ≤ D / 2 ^ 267 := by
  have m0 : (0 : ℝ) ≤ M := M.cast_nonneg
  unfold chances
  push_cast
  exact ⟨by positivity, by linarith⟩

/-! ## The classical bound -/
set_option exponentiation.threshold 600 in
theorem classical (h : Hops) : Unforgeable := fun E L kem F C ε A qH M fits pos right b => by
  have gains : (Gains.counted qH).Bounds Move.isOracle A := (Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1
  have main := forge_le_gained F C A h fits pos right gains ((parted _ _ _ _ _).1 A _ gains)
    (fun x => (b x).2) (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    fun k n => ⟨le_rfl, by
      have := pairs_nonneg (k * qH + n); push_cast at this; simp only [Gains.counted]; positivity⟩
  have one := forge_le_one F C .opened A
  have o := outer_nonneg F C .opened A; have r := upper_nonneg F C A; have l := lower_nonneg F C A
  have c := core_nonneg F C A
  have j := rejection_nonneg c
  have n0 := calls_nonneg qH M
  rw [bound, machinery_eq]
  rcases le_total (2 ^ 256) (calls qH M) with top | top
  · refine one.trans ((one_le_rpow ?_ (by norm_num)).trans (le_add_of_nonneg_left (by linarith)))
    have : 2 ≤ calls qH M / 2 ^ 255 := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  obtain ⟨e0, out⟩ := counted_outside qH M top
  obtain ⟨x0, b0, ins⟩ := counted_inside qH M
  obtain ⟨y0, y1⟩ := chances_le (D := calls qH M) M (by have : (0 : ℝ) ≤ qH := qH.cast_nonneg; unfold calls; linarith)
  have j' := rejection_le c (looping_nonneg _ M) (counted_looping qH M top)
  have g0 := gate_nonneg (add_nonneg c (looping_nonneg (Gains.counted qH) M))
  have k0 : 0 ≤ proved.eK := rpow_nonneg zero_le_two _
  rw [below, xa_eq, Up.Held.Z1, ended_eq, ← mul_assoc _ splitFactor, x0, add_zero, sq_sqrt (by linarith)] at main
  generalize phi ^ caps.tries * _ = g at main g0 j'
  generalize hZ : _ + proved.eK + _ = Z at main
  have Z0 : 0 ≤ Z := by linarith
  have p0 : 0 ≤ exp (Flood.lnR 128 (2 ^ 32)) * splitFactor * Z := mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) Z0
  have p : (exp (Flood.lnR 128 (2 ^ 32)) * splitFactor * Z) ^ (1 - 1 / 4096 : ℝ) ≤ (1.048 * Z) ^ (4095 / 4096 : ℝ) := by
    rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num]
    exact rpow_le_rpow p0 (mul_le_mul_of_nonneg_right flood_le Z0) (by norm_num)
  have p1 := rpow_nonneg p0 (1 - 1 / 4096); have p2 := rpow_nonneg zero_le_two (-194 : ℝ)
  rw [show (Gains.counted qH).hideX _ _ _ = 0 from rfl, add_zero, add_zero,
    sq_sqrt (add_nonneg (add_nonneg (add_nonneg pos p2) p1) e0)] at main
  generalize (exp (Flood.lnR 128 (2 ^ 32)) * splitFactor * Z) ^ (1 - 1 / 4096 : ℝ) = u at main p
  generalize ea _ _ _ _ _ = w at main out
  refine (fold (δ := calls qH M / 2 ^ 257 + 1 / 2 ^ 193 + chances M) (c := 1.048) (θ := 4095 / 4096) one (add_nonneg o pos)
    (by linarith) Z0 (by norm_num) (by norm_num) (by norm_num) ?_).trans
    (add_le_add_right (rpow_le_rpow (by linarith) ?_ (by norm_num)) _)
  all_goals linarith

/-! ## The quantum bound -/
set_option exponentiation.threshold 6000 in
/-- The terms on oracles in the game with one ideal party leave room. -/
theorem mixed_room (q d h M : ℕ) : let D := d * q + calls (q + h) M; let v := atSign (mixed q d h) M
    ∃ s, 0 ≤ s ∧ Sign.eb caps v + proved.eK ≤ s ^ 2 + 1 / 2 ^ 198 ∧ Sign.xb caps v + s ≤ 0.99 * √(D / 2 ^ 252) := by
  obtain ⟨-, -, -, k⟩ := counts' M
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h0 : (0 : ℝ) ≤ h := h.cast_nonneg
  have a0 : (0 : ℝ) ≤ d * q := by positivity
  have t0 : (0 : ℝ) ≤ nearSign M := Nat.cast_nonneg _
  have x := Flood.two_small (k := 1480) 1480 (by norm_num)
  intro D v
  have n : 2 * q + (nearSign M + 2 * h) + d * q ≤ D := by simp only [D, calls]; push_cast; linarith
  have D0 : 0 ≤ D / 2 ^ 252 := by linarith
  have r := sq_sqrt D0
  simp only [v, xb_eq, eb_eq, mixed, Gains.quantum, proved, eCell, eTau, eName, Sign.eSeed, eSmooth, eApart, Lock.mass,
    Nat.cast_pow, Nat.cast_ofNat]
  clear_value D
  refine ⟨0.26 * √(D / 2 ^ 252), by positivity, by rw [mul_pow, r]; linarith, ?_⟩
  have small {μ : ℝ} (m : ℕ) (l : 2 ^ m * μ ≤ 1 / 2 ^ 320) :
      √((2 * q + (nearSign M + 2 * h)) * 2 ^ m * μ) ≤ 0.001 * √(D / 2 ^ 252) :=
    root_le (by norm_num) (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left l (by linarith)).trans (by linarith))
  have a1 := small (μ := 1 / 2 ^ 5359) 60 (by norm_num)
  have a2 := small (μ := 16 / 2 ^ 384) 60 (by norm_num)
  have a3 := small (μ := 1 / 2 ^ 512) 64 (by norm_num)
  have a4 := small (μ := 1 / 2 ^ 384) 64 (by norm_num)
  have a5 : √(2 * d * q * (1 / 2 ^ 256)) ≤ 0.36 * √(D / 2 ^ 252) := root_le (by norm_num) (by rw [mul_assoc 2]; linarith)
  linarith [sqrt_nonneg (D / 2 ^ 252)]
set_option exponentiation.threshold 600 in
theorem quantum (hops : Hops) : QuantumUnforgeable := fun E L kem F C ε B q d h M fits pos right caps' sends => by
  intro A
  have main := forge_le_gained F C A hops fits pos right (Mixed.meets _ _ _ _ _ B q d h caps').1
    (Mixed.meets _ _ _ _ _ B q d h caps').2 sends
    (fun _ _ _ _ _ => by simp only [mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
  have r := upper_nonneg F C A; have l := lower_nonneg F C A
  have c := core_nonneg F C A; have o := outer_nonneg F C .opened A; have one := forge_le_one F C .opened A
  have j := rejection_nonneg c
  have D1 : 2 ^ 21 * (M : ℝ) + 2 ^ 66 ≤ d * q + calls (q + h) M := by
    have : (0 : ℝ) ≤ d * q + 2 * (q + h : ℕ) := by positivity
    unfold calls; linarith
  have D0 : (0 : ℝ) ≤ d * q + calls (q + h) M := le_trans (by positivity) D1
  rcases le_total (2 ^ 250) (d * q + calls (q + h) M) with top | top
  · refine one.trans (le_add_of_nonneg_of_le o (one_le_pow₀ ?_))
    exact le_add_of_nonneg_of_le (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ((one_le_div (by positivity)).2 top)
  have j' := rejection_le c (looping_nonneg _ M) (mixed_looping q d h M top)
  have g0 := gate_nonneg (add_nonneg c (looping_nonneg (mixed q d h) M))
  have k0 : 0 ≤ proved.eK := rpow_nonneg zero_le_two _
  obtain ⟨x0, b0, -⟩ := mixed_inside q d h M
  obtain ⟨s, s0, ins, ins'⟩ := mixed_room q d h M
  obtain ⟨x1, e0, t, y, t0, y0, col, out, out'⟩ := mixed_outside q d h M
  obtain ⟨z0, z1⟩ := chances_le M D1
  have z2 : √(chances M) ≤ 0.01 * √((d * q + calls (q + h) M) / 2 ^ 252) := root_le (by norm_num) (by linarith)
  rw [below, Up.Held.Z1, ended_eq, ← mul_assoc _ splitFactor, col] at main
  rw [quantumBound, machinery_eq]
  generalize phi ^ caps.tries * _ = g at main g0 j'
  generalize Sign.eb _ _ = eb at main b0 ins
  generalize Sign.xb _ _ = xb at main x0 ins'
  generalize ea _ _ _ _ _ = e at main e0 out
  generalize xa _ _ _ _ _ = x at main x1 out'
  have low := gather (c := upper F C A + proved.eK) (y := √(chances M)) (b := eb + lower F C A + g)
    (b' := upper F C A + lower F C A + rejection (core F C A)) (x' := √((d * q + calls (q + h) M) / 2 ^ 252))
    (by linarith) (sqrt_nonneg _) (by linarith) x0 s0 (by linarith) (by linarith) (by linarith)
  rw [sq_sqrt z0, add_right_comm] at low
  generalize hZ : _ + proved.eK + _ = Z at main low
  have Z0 : 0 ≤ Z := by rw [← hZ]; exact add_nonneg (add_nonneg r k0) (sq_nonneg _)
  have p0 : 0 ≤ exp (Flood.lnR 128 (2 ^ 32)) * splitFactor * Z := mul_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _)) Z0
  have p := rpow_le_rpow p0 (mul_le_mul_of_nonneg_right flood_le Z0) (show 0 ≤ (4095 / 4096 : ℝ) by norm_num)
  have p1 := rpow_nonneg p0 (4095 / 4096)
  have p2 := (fold (a := 0) (c := 1.048) (θ := 4095 / 4096) (min_le_left 1 _) le_rfl z0 Z0 (by norm_num) (by norm_num)
    (by norm_num) (min_le_right ..)).trans ((zero_add _).trans_le (rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left low (by norm_num)) (by norm_num)))
  rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num] at main
  generalize (exp (Flood.lnR 128 (2 ^ 32)) * splitFactor * Z) ^ (4095 / 4096 : ℝ) = u at main p p1
  generalize (1.048 * Z) ^ (4095 / 4096 : ℝ) = u₀ at p p2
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

theorem joined : Joined := fun la ls ca de ta te fr pl mu mi th ra =>
  ⟨classical ⟨la, ls, ca, de, ta, te, fr, pl, mu, mi, th, ra⟩, quantum ⟨la, ls, ca, de, ta, te, fr, pl, mu, mi, th, ra⟩⟩
/-- The claims from the hops above the game on single attempts. -/
theorem claims_of (la : Layered) (ls : Lasting) (ca : Capsules) (de : Derived) (ta : Tagged) (te : Tests) (fr : Fresh) (pl : Placed)
    (mu : Mus) (mi : Mirrors) : Unforgeable ∧ QuantumUnforgeable := joined la ls ca de ta te fr pl mu mi limits_pass ranged
end Graupel.Reshare

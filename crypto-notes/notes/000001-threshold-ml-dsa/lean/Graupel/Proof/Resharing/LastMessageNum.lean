import Graupel.Proof.LastMessage.NumJoin
import Graupel.Proof.Resharing.NumJoin
import Graupel.Statement.Resharing.LastMessage
open Common.Hop Graupel.LastMessage Graupel.Proof Graupel.Proof.Commit
/-! # Graupel across resharing: the closed bounds for the count at the last message -/
noncomputable section
namespace Graupel.Reshare.LastMessage
open Classical Finset Function Common Common.Threshold Real
open Common (Layer Gains Sends)
open Common.Gains (counted)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Whole (Pays sided costs_elim costs_map costs_then)
open Graupel.Proof.Two
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Mixed (mixed part)
open Graupel.Proof.Sign (phi eCell)
open Graupel.LastMessage (Ending Silenced valid watch beside muBelow Watched)
attribute [local irreducible] rings
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (A : Adversary F) {d g e : ℕ}

/-! ## The limits under both layers -/
theorem pays_watch : Pays (LastMessage.watch (rosters E C) caps) (rateBelow d g) e (rateBelow d (g + 2 * d)) 0 (2 * d) := by
  refine ⟨fun _ => costs_pure, fun x s => ?_, fun _ _ => costs_elim costs_pure fun _ => costs_map (costs_mu ..)⟩
  have after (r) : Whole.Costs (sided (rateBelow (E := E) (T := L.t 0) (N := L.n 0) (C := bad C 0) d g) e) (s.2.after s.1 x r)
      (rateBelow d (g + 2 * d) x - rateBelow d g x) := by
    unfold Watched.after
    split <;> first
      | exact costs_pure
      | exact costs_elim costs_pure fun _ => costs_then (costs_mu ..) (Nat.add_sub_cancel_left ..).ge
  refine ⟨?_, fun r => costs_map (after r)⟩
  show rateBelow d g x ≤ rateBelow d (g + 2 * d) x
  cases x <;> simp [rateBelow, Wide.Call.isOra]
/-- The two layers as one. -/
def toWatched := (toWide F C).comp (LastMessage.watch (rosters E C) caps)
theorem watched_eq : watched F C A = (toWatched F C).run A := (composes ..).symm
theorem pays_watched : Pays (toWatched F C) (rateBelow d g) e
    (fun x => if x.isOracle then max d e else 8960 * d + 112 * (g + 2 * d) + 46928 * e) (0 + (3 * d + (g + 2 * d))) (0 + 2 * d) :=
  pays_toWide.comp (pays_watch C)
theorem profile_watch : (LastMessage.watch (rosters E C) caps).Profile Wide.Call.isOra Wide.Call.isOra id := by
  intro x s hx
  cases x <;> try cases hx
  exact ⟨_, rfl, fun _ => weigh_below rfl le_rfl⟩
theorem profile_watched : (toWatched F C).Profile Move.isOracle Wide.Call.isOra (max · 1) :=
  Pass.profile_comp profile_toWide (profile_watch C)
theorem counts_watched : Up.Counts (toWatched F C) Move.isOracle Wide.Call.isOra (max · 1) 9184 112 := by
  obtain ⟨t⟩ := (counts_toWide (F := F) (C := C)).some
  refine ⟨⟨(t, key 0 0, ⟨fun _ => none, fun _ _ => (0, fun _ => none), fun _ _ => none, fun _ _ _ _ => none, [], []⟩)⟩,
    profile_watched F C,
    steps_of_pays (pays_watched F C (d := 1) (g := 0) (e := 0)) ?_ (by decide) (by decide) fun _ hx => (if_neg hx).le,
    steps_of_pays (pays_watched F C (d := 0) (g := 1) (e := 0)) ?_ (by decide) (by decide) fun _ hx => (if_neg hx).le⟩ <;>
    rintro (y | y) <;> first | exact le_rfl | exact Nat.zero_le _ | cases y <;> exact le_rfl
variable {F C A} in
theorem through {v : Gains} {x e M} (gains : v.Bounds Move.isOracle A) (parts : Commit.Parts Move.isOracle A x e)
    (sends : Sends Move.isOracle A M) (pos : Sign.Positive v) (signs : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) :
    Wide.Limits caps (watched F C A) (atWide v M) (shifted x M) (shifted e M) (sentWide M) :=
  have c := counts_watched F C
  watched_eq F C A ▸ ⟨c.gains sends (show _ ≤ 2 ^ 15 * (M + 2) by omega) gains,
    (parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ A _ x e c.some c.profile (c.own sends (show _ ≤ 2 ^ 15 * (M + 2) by omega)) parts,
    fun i => Law.calls_mono (c.sent sends i) (show _ ≤ 113 * (M + 2) by omega), fun _ _ _ _ u => pos _ _ _ _ u,
    fun _ _ => signs ..⟩
theorem hinted_wide (i) : Leaves Key.Hinted ((toWide F C).run A i) := by
  have few (f : Forgery (types L kem.EK)) : Key.Hinted (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  refine Key.leaves_run (P := fun _ => True) _ (fun _ => Hop.leaves_true _) (fun f _ _ => ?_) i; exact few f
attribute [local irreducible] Leaves in
theorem hinted (i) : Leaves Key.Hinted (freshBlocks F C A i) :=
  hinted_inner (E := engine) (hinted_caller (rosters E C) caps (2 ^ 32) (hinted_handed (rosters E C) (links F C) caps
    (hinted_watch (rosters E C) caps (hinted_wide F C A)))) i

/-! ## The bound over gains -/
def upper : ℝ := advantage openingLwe (LastMessage.toOpening.run (central F C A) ()) +
  advantage circular (LastMessage.toCircular.run (central F C A) ())
set_option exponentiation.threshold 600 in
def lower : ℝ := (∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run
    ((Sign.Blind.toLock caps engine).run (freshBlocks F C A)) ())) +
  advantage generator ((Sign.Blind.toBlocks caps engine).run (tableless F C A) ())
theorem machinery_eq : machinery F C A = upper F C A + lower F C A := by unfold machinery upper lower; ring
theorem upper_nonneg : 0 ≤ upper F C A := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem lower_nonneg : 0 ≤ lower F C A := add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
theorem core_nonneg : 0 ≤ 2 ^ (1.21 : ℝ) * core F C A := mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg
theorem asks_blocks : Asks ((Sign.Blind.toBlocks caps engine).run (tableless F C A) ()) (2 ^ 64) :=
  (Sign.Blind.labelled_shaped caps engine _ fun _ => calls_one _).2 (tableless F C A) ()
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem ended_eq (v f rows y) : Sign.Blind.ended caps engine proved v f rows (central F C A) y = f * (rows +
    (√(Sign.eb caps v + lower F C A + phi ^ caps.tries * (proved.CG *
      (proved.eγ + proved.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + proved.est)) + Sign.xb caps v) ^ 2) := by
  have d : lower F C A = _ :=
    congrArg₂ (· + ·) (sum_congr rfl fun m _ => lock_eq (lock_asks _ m _)) (generator_eq (asks_blocks F C A))
  rw [d]; rfl
def below (ε : ℝ) (v : Gains) (x e : ℕ → ℕ → ℝ) (M : ℕ) : ℝ :=
  (√(Up.Held.Z1 128 (2 ^ 32) (ε + 2 ^ (-194 : ℝ)) 4096 (Sign.Blind.ended caps engine proved (atSign v M) splitFactor
    (upper F C A + proved.eK) (central F C A) (2 ^ (1.21 : ℝ) * core F C A + LastMessage.beside v M)) +
    ea caps engine.toEngine (atWide v M) (shifted e M) (sentWide M)) +
    xa caps engine.toEngine (atWide v M) (shifted x M) (sentWide M)) ^ 2
/-- The simulation, toward the game on single attempts that any valid signature wins. -/
def Mirrored : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (A : Adversary F),
  Fits C → (ideal F C .answered).chance A ≤
    (Wide.game (rosters E C) (links F C) caps (2 ^ 32) (fun a _ _ => a) valid).chance (watched F C A) + 2 ^ (-1248 : ℝ)
set_option exponentiation.threshold 600 in
theorem forge_le_gained (h : Hops) (mi : Mirrored) (en : Ending) (si : Silenced) {ε v x e M} (fits : Fits C) (pos : 0 ≤ ε)
    (right : E.Correct ε) (gains : v.Bounds Move.isOracle A) (parts : Commit.Parts Move.isOracle A x e)
    (sends : Sends Move.isOracle A M) (signs : Sign.Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) :
    forge F .answered C A ≤ outer F C .answered A + chances M + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ) +
      below F C A ε v x e M := by
  have r := h.ra E L C ε fits pos right
  have lim := through (C := C) gains parts sends signs signs'
  obtain ⟨g, s⟩ := Wide.through caps engine _ (rosters E C) (links F C) _ _ _ _ lim.gains lim.sends
  have low := Sign.Blind.handed_le (H := 2 ^ 32) (L := proved) (y := 2 ^ (1.21 : ℝ) * core F C A + LastMessage.beside v M) r
    (Actual.premised caps _ _ _ _ ready) _ _ (by exact fun _ _ _ _ h => signs _ _ _ _ h) g s (sq_nonneg _)
    (LastMessage.rows_hop _ (Actual.premised caps _ _ _ _ ready)) fun p b => by
      have y := en caps engine.toEngine (freshBlocks F C A) _ rfl capped p.under.under
        ((Sign.through _).2 _ ((Sign.through _).1 engine _ b)) (hinted F C A) (si caps (2 ^ 32) engine _ _ (links F C) _)
      simp only [Gains.under, max_self, mul_zero, add_zero] at y
      refine y.trans (le_of_le_of_eq (add_le_add_left (unseen_fold ENNReal.toReal_nonneg
        (p _ _ _ _ (by unfold eCell; positivity)).2.1) _) (add_assoc ..))
  have wide : _ ≤ below F C A ε v x e M := simulated caps (2 ^ 32) engine _ (rosters E C) (links F C) _ _ (fun a _ _ => a) valid _
    r.fits (LastMessage.fair _).1 (LastMessage.fair _).2 _ _ _ _ lim _ low
  have a := forge_le_ideal F C .answered A h fits gains sends
  have i := mi E L kem F C A fits
  linarith

/-! ## The classical bound -/
set_option exponentiation.threshold 600 in
theorem classical (h : Hops) (mi : Mirrored) (en : Ending) (si : Silenced) : UnforgeableAtLastMessage :=
    fun E L kem F C ε A qH M fits pos right b => by
  have gains : (Gains.counted qH).Bounds Move.isOracle A := (Pass.meets _ _ _ _ _).1 A qH fun x => (b x).1
  have main := forge_le_gained F C A h mi en si fits pos right gains ((parted _ _ _ _ _).1 A _ gains)
    (fun x => (b x).2) (fun _ _ _ _ _ => by simp only [Gains.counted]; refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> positivity)
    fun k n => ⟨le_rfl, by
      have := pairs_nonneg (k * qH + n); push_cast at this; simp only [Gains.counted]; positivity⟩
  have one := forge_le_one F C .answered A
  have o := outer_nonneg F C .answered A; have r := upper_nonneg F C A; have l := lower_nonneg F C A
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
  obtain ⟨s0, s1⟩ := counted_beside qH M top
  have j' := LastMessage.rejection_le c s0 s1
  have g0 := gate_nonneg (add_nonneg c s0)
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
set_option exponentiation.threshold 600 in
theorem quantum (hops : Hops) (mi : Mirrored) (en : Ending) (si : Silenced) : QuantumUnforgeableAtLastMessage :=
    fun E L kem F C ε B q d h M fits pos right caps' sends => by
  intro A
  have main := forge_le_gained F C A hops mi en si fits pos right (Mixed.meets _ _ _ _ _ B q d h caps').1
    (Mixed.meets _ _ _ _ _ B q d h caps').2 sends
    (fun _ _ _ _ _ => by simp only [mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
  have r := upper_nonneg F C A; have l := lower_nonneg F C A
  have c := core_nonneg F C A; have o := outer_nonneg F C .answered A; have one := forge_le_one F C .answered A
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
    (b' := upper F C A + lower F C A + rejection (2 ^ (1.21 : ℝ) * core F C A)) (x' := √((d * q + calls (q + h) M) / 2 ^ 252))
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
end Graupel.Reshare.LastMessage

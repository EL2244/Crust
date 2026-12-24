import Graupel.Proof.LastMessage.RowHop
import Graupel.Proof.LastMessage.SignChain
import Graupel.Proof.LastMessage.Through
import Graupel.Proof.Top.NumSizes
open Graupel.Proof
/-! # Graupel: the hops joined for the count at the last message, for any bound on the gains at the random oracles -/
noncomputable section
namespace Graupel.LastMessage
open Classical Finset Function Common Common.Threshold Real
open Common (Gains Sends)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Sign (phi eCell)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)

/-- The game on single attempts, won by any valid signature. -/
abbrev wideGame := Wide.game (rosters E T N C) (links F T N C) caps 0 (fun a _ _ => a) valid
/-- The chance p is bounded by the terms outer, the small terms of the hops above the game on single attempts, and the
chance in that game. -/
def Above (p outer : ℝ) : Prop := ∀ (v : Gains) (M : ℕ), v.Bounds Move.isOracle A → Sends Move.isOracle A M →
  p ≤ outer + 1 / 2 ^ 257 + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ) +
    (wideGame F T N C).chance (watched F T N C A)
theorem fair (E : Proof.Sign.Engine) : Whole.Wide.Lowers (valid (E := E)) ∧ Whole.Wide.Brief (valid (E := E)) :=
  ⟨fun _ _ _ _ _ _ => le_rfl, fun o pk _ => (Graupel.fair E).2 o pk []⟩
theorem capped (l) : 0 ≤ engine.toEngine.g l ∧ engine.toEngine.g l ≤ 0.5675 :=
  (Gamma.capped engine.toEngine _ _ _ _ Head.certified l).imp_left le_of_lt

/-! ## The price of the unseen verdict -/
theorem unseen_le : 0 ≤ unseen ∧ unseen ≤ 2.31268 := by
  have a : 0 ≤ phi := Sign.phi_nonneg
  have b : phi ≤ 1 + 1 / 10 ^ 7 := by unfold phi; rw [div_le_iff₀ (by norm_num)]; norm_num
  have c := pow_le_pow_left₀ a b 2
  unfold unseen most
  constructor
  · positivity
  · rw [mul_div_assoc]; norm_num at c ⊢; linarith
/-- The small terms beside the key-only forger's advantage. -/
def beside (v : Gains) (M : ℕ) : ℝ := 3 * (atSign v M).freshE 1 (Sign.own caps) caps.tries eCell +
  2 ^ 14 * (atSign v M).freshX 1 (Sign.own caps) caps.tries eCell ^ 2 + (looping v M + 1 / 2 ^ 198)
theorem unseen_fold {a e x : ℝ} (a0 : 0 ≤ a) (e0 : 0 ≤ e) :
    unseen * (√(a + e) + x) ^ 2 ≤ 2 ^ (1.21 : ℝ) * a + (3 * e + 2 ^ 14 * x ^ 2) := by
  have two : 2 ^ (1 : ℤ) * 1.15665 ≤ (2 : ℝ) ^ (1.21 : ℝ) :=
    Flood.le_two 1 21 100 1.15665 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r := sq_sqrt (add_nonneg a0 e0)
  have s : (√(a + e) + x) ^ 2 ≤ (1 + 1 / 4096) * (a + e) + 4097 * x ^ 2 := by nlinarith [sq_nonneg (√(a + e) / 64 - 64 * x)]
  refine (mul_le_mul unseen_le.2 s (sq_nonneg _) (by norm_num)).trans ?_
  nlinarith [sq_nonneg x, mul_le_mul_of_nonneg_right two a0]
/-- The bound over gains. -/
def gained (outer ε : ℝ) (v : Gains) (x e : ℕ → ℕ → ℝ) (M : ℕ) : ℝ :=
  outer + 1 / 2 ^ 257 + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ) +
    (√(Up.Held.Z1 N 0 (ε + 2 ^ (-194 : ℝ)) 4096 (Sign.Blind.ended caps engine proved (atSign v M) splitFactor
      (advOpening F T N C A + advCircular F T N C A + proved.eK) (central F T N C A)
      (2 ^ (1.21 : ℝ) * advForgery F T N C A + beside v M)) +
      ea caps engine.toEngine (atWide v M) (shifted e M) (sentWide M)) +
      xa caps engine.toEngine (atWide v M) (shifted x M) (sentWide M)) ^ 2
set_option exponentiation.threshold 600 in
theorem le_gained (en : Ending) (si : Silenced) {p outer ε v x e M} (top : Above F T N C A p outer) (tn : T ≤ N)
    (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : E.Correct ε) (gains : v.Bounds Move.isOracle A)
    (parts : Commit.Parts Move.isOracle A x e) (sends : Sends Move.isOracle A M) (signs : Sign.Positive v)
    (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) : p ≤ gained F T N C A outer ε v x e M := by
  have r := ranged E T N C ε tn most few pos right
  have lim := through (C := C) A gains parts sends signs signs'
  obtain ⟨g, s⟩ := Wide.through caps engine _ (rosters E T N C) (links F T N C) _ _ _ _ lim.gains lim.sends
  have low := Sign.Blind.handed_le (H := 0) (L := proved) (y := 2 ^ (1.21 : ℝ) * advForgery F T N C A + beside v M) r
    (Actual.premised caps _ _ _ _ ready) _ _ (by exact fun _ _ _ _ h => signs _ _ _ _ h) g s (sq_nonneg _)
    (rows_hop _ (Actual.premised caps _ _ _ _ ready)) fun p b => by
      have y := en caps engine.toEngine (freshBlocks F T N C A) _ rfl capped p.under.under
        ((Sign.through _).2 _ ((Sign.through _).1 engine _ b)) (hinted A) (si caps 0 engine _ _ (links F T N C) _)
      simp only [Gains.under, max_self, mul_zero, add_zero] at y
      refine y.trans (le_of_le_of_eq (add_le_add_left (unseen_fold ENNReal.toReal_nonneg
        (p _ _ _ _ (by unfold eCell; positivity)).2.1) _) (add_assoc ..))
  have wide := simulated caps 0 engine _ (rosters E T N C) (links F T N C) _ _ (fun a _ _ => a) valid _ r.fits (fair _).1 (fair _).2
    _ _ _ _ lim _ low
  exact (top v M gains sends).trans (add_le_add_right wide _)

/-! ## The sizes -/
set_option exponentiation.threshold 600 in
/-- The rejection test's term, with a small term beside core and with room for 2 ^ (-150). -/
theorem rejection_le {core δ : ℝ} (h : 0 ≤ core) (δ0 : 0 ≤ δ) (small : δ ≤ 1 / 2 ^ 197) : phi ^ caps.tries * (proved.CG *
    (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (core + δ)) ^ (1 - 1 / 450 : ℝ) + proved.est) + 1 / 2 ^ 150 ≤ rejection core := by
  have k : 0 ≤ keyTestRate⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have a : (2 : ℝ) ^ (0.0001 : ℝ) * 2 ^ (0.115 : ℝ) = 2 ^ (0.1151 : ℝ) := by rw [← rpow_add two_pos]; norm_num
  have b : (2 : ℝ) ^ (0.0001 : ℝ) * 2 ^ (-136.7 : ℝ) + 1 / 2 ^ 149 ≤ 2 ^ (-136.6 : ℝ) := by
    rw [← rpow_add two_pos]
    have u : (2 : ℝ) ^ (0.0001 + -136.7 : ℝ) ≤ 2 ^ (-136.65 : ℝ) := rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have := Flood.two_le (x := -136.65) (-137) 7 20 1.275 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have := Flood.le_two (x := -136.6) (-137) 2 5 1.319 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (add_le_add_left (u.trans (by assumption)) _).trans (le_trans (by norm_num) this)
  simp only [proved, rejection, zero_add, show (1 - 1 / 450 : ℝ) = 449 / 450 by norm_num, div_eq_mul_inv (2 ^ (0.0001 : ℝ) : ℝ)]
  have two {x : ℝ} (l : x ≤ 1) : (2 : ℝ) ^ x ≤ 2 := (rpow_le_rpow_of_exponent_le one_le_two l).trans_eq (rpow_one 2)
  have c : 2 ^ (0.0001 : ℝ) * keyTestRate⁻¹ * δ ≤ 2 ^ (-195 : ℝ) := by
    have r : keyTestRate⁻¹ ≤ 2 := (inv_anti₀ (by norm_num) Sign.Stock.rate).trans (by norm_num)
    refine (mul_le_mul (mul_le_mul (two (by norm_num)) r k zero_le_two) small δ0 (by norm_num)).trans (le_of_eq ?_)
    rw [rpow_neg zero_le_two]; norm_num
  have d : (2 ^ (0.0001 : ℝ) * keyTestRate⁻¹ * δ) ^ (449 / 450 : ℝ) ≤ 1 / 2 ^ 190 := by
    refine (rpow_le_rpow (by positivity) c (by norm_num)).trans ?_
    rw [← rpow_mul zero_le_two]
    exact (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans (Flood.two_small (k := 190) 190 (by norm_num))
  have y : (2 ^ (0.0001 : ℝ) * keyTestRate⁻¹ * (core + δ)) ^ (449 / 450 : ℝ) ≤
      (2 ^ (0.0001 : ℝ) * keyTestRate⁻¹ * core) ^ (449 / 450 : ℝ) + 1 / 2 ^ 190 := by
    rw [mul_add]
    exact (rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)).trans (add_le_add_right d _)
  refine (add_le_add_left (mul_le_mul_of_nonneg_right phi_le (by positivity)) _).trans ?_
  rw [mul_add (2 ^ (0.0001 : ℝ) : ℝ), ← mul_assoc, a]
  have z := mul_le_mul_of_nonneg_left y (rpow_nonneg zero_le_two (0.1151 : ℝ))
  have w := two (x := 0.1151) (by norm_num)
  rw [mul_add (2 ^ (0.1151 : ℝ) : ℝ)] at z
  linarith
theorem rows_nonneg : 0 ≤ advOpening F T N C A + advCircular F T N C A := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem low_nonneg : 0 ≤ advGenerator F T N C A + advLock F T N C A :=
  add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
theorem core_nonneg : 0 ≤ 2 ^ (1.21 : ℝ) * advForgery F T N C A :=
  mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg
theorem asks_blocks : Asks ((Sign.Blind.toBlocks caps engine).run (tableless F T N C A) ()) (2 ^ 64) :=
  (Sign.Blind.labelled_shaped caps engine _ fun _ => Hop.calls_one _).2 (tableless F T N C A) ()
theorem asks_lock (m : Fin 5) : Asks ((Lock.reduction (Sign.setup caps engine) m).run
    ((Sign.Blind.toLock caps engine).run (freshBlocks F T N C A)) ()) (2 ^ 60 * 768 * 64) :=
  lock_asks _ m _
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
/-- The bound of the inner proof names the problems of the statement. -/
theorem Z2_eq {v} (f rows y : ℝ) : Sign.Blind.ended caps engine proved v f rows (central F T N C A) y = f * (rows +
    (√(Sign.eb caps v + (advLock F T N C A + advGenerator F T N C A) + phi ^ caps.tries * (proved.CG *
      (proved.eγ + proved.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + proved.est)) + Sign.xb caps v) ^ 2) := by
  have c : advGenerator F T N C A = _ := generator_eq (asks_blocks F T N C A)
  have d : advLock F T N C A = _ := sum_congr rfl fun m _ => lock_eq (asks_lock F T N C A m)
  rw [c, d]; rfl
theorem beside_eq (v : Gains) (M : ℕ) : beside v M = 3 * v.freshE 2 (nearSign M) (2 ^ 60) eCell +
    2 ^ 14 * v.freshX 2 (nearSign M) (2 ^ 60) eCell ^ 2 + (looping v M + 1 / 2 ^ 198) := rfl
end Graupel.LastMessage

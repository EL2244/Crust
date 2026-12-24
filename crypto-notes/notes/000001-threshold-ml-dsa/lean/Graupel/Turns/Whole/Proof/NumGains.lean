import Graupel.Proof.LastMessage.EndAll
import Graupel.Turns.Whole.Proof.NumSizes
import Graupel.Turns.Whole.Proof.OwnMasks
import Graupel.Turns.Whole.Proof.RowHop
import Graupel.Turns.Whole.Proof.SignChain
import Graupel.Turns.Whole.Proof.SignShape
/-! # Graupel with tokens: the hops joined, for any bound on the gains at the random oracles -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Finset Function Common Common.Threshold Real
open Graupel.Proof Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Mixed (mixed part)
open Graupel.Proof.Sign (phi eCell eTau eName eSeed eSmooth eApart)
open Graupel.Proof.Sign.Tokens (eToken eMask flag eb xb ownMasks)
open Graupel.LastMessage (unseen_fold capped ending)

/-- The hops that other files prove. -/
structure Hops : Prop where
  (split : Split) (outer : Outer) (mus : Mus) (mirrors : Mirrors) (through : Through) (silent : Silent)
  (wide : Tokens.Simulated) (wideThrough : Tokens.Through) (relayed : Up.Tokens.Held.Relayed)
  (held : Up.Tokens.Held.Simulated) (heldThrough : Up.Tokens.Held.Through) (carried : Sign.Tokens.Carried)
  (raised : Sign.Tokens.Raised) (tokensThrough : Sign.Tokens.Through)
theorem ranged : Ranged := fun E Z C ε ⟨one, t, n, most⟩ few pos right =>
  have r := Graupel.ranged E (Z.f + 1) Z.N C ε (t.trans n) most (Nat.lt_succ_of_le few) pos right
  ⟨r, r.fits, fun _ => Nat.succ_le_succ one, fun d m x h => aims (NoiseDraw.bits d) m h x _⟩
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) (A : Adversary F Z (Forgery types))
/-- The bound on the game with tokens. -/
def below (v : Gains) (M : ℕ) : ℝ := Sign.Tokens.ended caps engine proved (atSign v M) splitFactor
  (advOpening F Z C A + advCircular F Z C A + proved.eK) ((ownMasks engine).run (central F Z C A))
  (2 ^ (1.21 : ℝ) * advForgery F Z C A + beside v M)
/-- The bound over gains. -/
def gained (ε : ℝ) (v : Gains) (x e : ℕ → ℕ → ℝ) (M : ℕ) : ℝ :=
  outer F Z C A + 1 / 2 ^ 257 + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ) +
    (√(Up.Held.Z1 Z.N 0 (ε + 2 ^ (-194 : ℝ)) 4096 (below F Z C A v M) +
      ea caps engine.toEngine (atWide v M) (shifted e M) (sentWide M)) +
      xa caps engine.toEngine (atWide v M) (shifted x M) (sentWide M)) ^ 2
variable {F Z C A}
theorem fresh_eq (o) : Sign.Tokens.fresh engine o ((ownMasks engine).run (central F Z C A)) = freshBlocks F Z C A o := rfl
set_option exponentiation.threshold 600 in
theorem plain_le (h : Hops) {v M} (p : Sign.Positive (atSign v M))
    (b : (atSign v M).Bounds Sign.Call.isOra (carried F Z C A none)) :
    (Sign.Blind.plain caps engine fun A => Stock.key.map (image A)).chance (freshBlocks F Z C A none) ≤
      2 ^ (1.21 : ℝ) * advForgery F Z C A + beside v M := by
  have b' : (((atSign v M).under (max · 1) 0).under (max · 1) 0).Bounds Sign.Call.isOra (freshBlocks F Z C A none) :=
    (Sign.through _).2 _ ((Sign.through _).1 engine _ b)
  obtain ⟨quiet, hinted⟩ := h.silent E F Z C A
  unfold advForgery beside looping
  generalize freshBlocks F Z C A none = B at *
  generalize atSign v M = u at *
  have y := ending caps engine.toEngine B _ rfl capped p.under.under b' hinted quiet
  simp only [Gains.under, max_self, mul_zero, add_zero] at y
  exact y.trans (le_of_le_of_eq (add_le_add_left (unseen_fold ENNReal.toReal_nonneg
    (p _ _ _ _ (by unfold eCell; positivity)).2.1) _) (add_assoc ..))
attribute [local irreducible] Sign.Tokens.Pays in
theorem tokens_below (h : Hops) {v M} (p : Sign.Positive (atSign v M))
    (b : ∀ o, (atSign v M).Bounds Sign.Call.isOra (carried F Z C A o)) :
    (Sign.Tokens.tokens caps engine LastMessage.valid).chance (central F Z C A) ≤ below F Z C A v M :=
  have P := Actual.premised caps _ _ _ _ ready
  (Sign.Tokens.masked (fun o pk _ => Sign.Tokens.forging_calls o pk []) _).trans
    (Sign.Tokens.lower h.carried h.raised caps engine proved _ _ _ _ _ P p b (Sign.Tokens.masks_few none _) (sq_nonneg _)
      (Sign.Tokens.rows_hop _ P) (fresh_eq none ▸ plain_le h p (b none)))
set_option exponentiation.threshold 600 in
theorem le_gained (h : Hops) {ε v x e M} (fit : Z.Fit) (few : #C ≤ Z.f) (pos : 0 ≤ ε) (right : E.Correct ε)
    (gains : v.Bounds Move.isOracle A) (parts : Commit.Parts Move.isOracle A x e) (sends : Sends Move.isOracle A M)
    (signs : Sign.Positive v) (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) :
    chance F Z (clean F Z) C A ≤ gained F Z C A ε v x e M := by
  have r := ranged E Z C ε fit few pos right
  have lim := h.through E F Z C A fit few v x e M gains parts sends signs signs'
  obtain ⟨g, s⟩ := h.wideThrough caps engine _ (rosters E Z C) (links F Z C) _ _ _ _ lim.gains lim.sends
  have t := h.heldThrough caps 0 engine _ (rosters E Z C) Sign.Output
  have u := (t _ _).2 _ (fun a _ _ => a) _ g s
  have w' := (t _ _).1 _ u.1 u.2
  have w := Sign.Tokens.masks_through _ _ _ w'.1 w'.2
  have low := tokens_below (A := A) (v := v) (M := M) h (fun _ _ _ _ l => signs _ _ _ _ l)
    fun o => h.tokensThrough engine o _ _ _ w.1 w.2
  have mid := (h.relayed caps 0 engine _ (rosters E Z C) _ _ (fun a _ _ => a) LastMessage.valid r.fits _).trans
    (h.held caps 0 engine _ (rosters E Z C) _ _ r _ LastMessage.valid _ _ low)
  have wide := h.wide caps 0 engine _ (rosters E Z C) (links F Z C) _ _ (fun a _ _ => a) LastMessage.valid _ r.fits
    (LastMessage.fair _).1 (LastMessage.fair _).2 _ _ _ _ lim _ mid
  have a1 := h.outer E F Z C A fit few
  have a2 := h.mus E F Z C A fit few v M gains sends
  have a3 := h.mirrors E F Z C A fit few
  exact (show _ ≤ _ + (wideGame F Z C).chance (watched F Z C A) by linarith).trans (add_le_add_right wide _)
variable (F Z C A)

theorem rows_nonneg : 0 ≤ advOpening F Z C A + advCircular F Z C A := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem low_nonneg : 0 ≤ advGenerator F Z C A + advLock F Z C A :=
  add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
theorem core_nonneg : 0 ≤ 2 ^ (1.21 : ℝ) * advForgery F Z C A :=
  mul_nonneg (rpow_nonneg zero_le_two _) ENNReal.toReal_nonneg
theorem outer_nonneg : 0 ≤ outer F Z C A := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
attribute [local irreducible] Law.Calls in
theorem asks_blocks : Asks ((Sign.Tokens.toBlocks caps engine).run (tableless F Z C A flag) ()) (2 ^ 64) :=
  (Sign.Tokens.blocks_shaped caps engine).2 (tableless F Z C A flag) ()
theorem asks_lock (m : Fin 5) : Asks ((Lock.reduction (Sign.setup caps engine) m).run
    ((Sign.Tokens.toLock caps engine).run (freshBlocks F Z C A flag)) ()) (2 ^ 60 * 768 * 64) :=
  lock_asks _ m _
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
/-- The bound of the inner proof names the problems of the statement. -/
theorem below_eq (v M) : below F Z C A v M = splitFactor * (advOpening F Z C A + advCircular F Z C A + proved.eK +
    (√(eb caps (atSign v M) + (advLock F Z C A + advGenerator F Z C A) + caps.tries * eToken + phi ^ caps.tries *
      (proved.CG * (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (2 ^ (1.21 : ℝ) * advForgery F Z C A + beside v M)) ^
        (1 - 1 / 450 : ℝ) + proved.est)) + xb caps (atSign v M)) ^ 2) + eMask := by
  have c : advGenerator F Z C A = _ := generator_eq (asks_blocks F Z C A)
  have d : advLock F Z C A = _ := sum_congr rfl fun m _ => lock_eq (asks_lock F Z C A m)
  rw [c, d]; rfl
/-- The term on masks moves under the factor of the split. -/
theorem under_split {z : ℝ} : splitFactor * z + eMask ≤ splitFactor * (eMask + z) := by
  have : 1 ≤ splitFactor := one_le_pow₀ (by norm_num)
  nlinarith [tokens_le.1]
end Graupel.Turns.Whole

import Graupel.Proof.Top.KeyChain
import Graupel.Proof.Top.NumRanged
import Graupel.Proof.Top.RowHop
import Graupel.Proof.TwoWholeWideCountShares
import Graupel.Proof.TwoWholeWideJoinTop
import Graupel.Proof.TwoWholeWideMoreCount
import Graupel.Proof.TwoWholeWideName
import Graupel.Proof.TwoWholeWideWaitAll
import Graupel.Proof.UpPad
import Graupel.Proof.WholeOuterLast
open Common.Hop Graupel.Proof Graupel.Proof.Commit Graupel.Reductions
/-! # Graupel: the hops joined, for any bound on what the adversary gains at the random oracles -/
noncomputable section
namespace Graupel
open Graupel.Proof.Up.Held (forging)
section
open Classical Graupel.Proof.Games Common Graupel.Proof.Hops.Tool Graupel.Proof.Up Graupel.Proof.Whole Graupel.Proof.Whole.Outer
theorem fair (E : Sign.Engine) : Whole.Wide.Lowers (forging (E := E)) ∧ Whole.Wide.Brief (forging (E := E)) := by
  refine ⟨fun g o pk l l' sub => ?_, fun o pk l => ?_⟩
  · rcases o with _ | f
    · exact le_rfl
    obtain ⟨ok, mu, u, v⟩ := reads_pure g pk f.1 f.2
    simp only [forging, Option.elim, fixed_bind, fixed_pure, u, v, PMF.pure_bind]
    exact Outer.pure_le fun h => decide_eq_true ((of_decide_eq_true h).imp_right fun n m => n (sub m))
  · rcases o with _ | f
    · exact ⟨trivial, trivial⟩
    exact ⟨fun _ _ _ _ _ _ => trivial, calls_le (calls_verify (d := 1) (fun _ => by exact calls_one _) ..)
      (fun _ => calls_add (m := 0) (calls_digest (d := 1) (fun _ => by exact calls_one _) ..) fun _ => trivial) le_rfl⟩
end
open Classical Finset Function Common Common.Threshold
open Common (Gains Sends)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Up (tests xa ea)
open Graupel.Proof.Actual (proved)

theorem simulated : Wide.Simulated :=
  Wide.chain Commit.bound parted Wide.upward Wide.waits Wide.names Up.Pad.uniform Wide.agrees Wide.fresh
/-- The calls of oracles that toWide makes itself, and the messages that it sends, for M messages of the adversary. -/
abbrev ownWide (M : ℕ) : ℕ := 2 ^ 15 * (M + 2)
abbrev sentWide (M : ℕ) : ℕ := 113 * (M + 2)
/-- The gains in the game on single attempts, and in the game with one ideal party. -/
def atWide (v : Gains) (M : ℕ) : Gains := v.under (max · 1) (ownWide M)
def shifted (x : ℕ → ℕ → ℝ) (M k n : ℕ) : ℝ := x (max k 1) (n + k * ownWide M)
def atSign (v : Gains) (M : ℕ) : Gains := Up.Held.passed
  (((atWide v M).under id (32 * (sentWide M + 2))).under (max · 2) (3 * tests (sentWide M))) (tests (sentWide M))
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
/-- The chance that the hash's answer at an input of the key-only forger begins as the input does. -/
def looping (v : Gains) (M : ℕ) : ℝ := max 0 ((atSign v M).search 1 (Sign.own caps) (1 / 2 ^ 512))
/-- No layer lets a signature with more than 55 hints through. -/
theorem hinted (i) : Leaves Key.Hinted ((toHanded (rosters E T N C) (links F T N C) caps _).run
    ((Reductions.control (rosters E T N C) (links F T N C) caps _).run ((toWide F T N C).run A)) i) := by
  have few (f : Forgery types) : Key.Hinted (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  have a (i) : Leaves Key.Hinted ((toWide F T N C).run A i) := by
    refine Key.leaves_run (P := fun _ => True) _ (fun _ => Hop.leaves_true _) (fun f _ _ => ?_) i; exact few f
  have b (i) : Leaves (fun o : Sign.Output × _ => Key.Hinted o.1)
      ((Reductions.control (rosters E T N C) (links F T N C) caps _).run ((toWide F T N C).run A) i) := by
    refine Key.leaves_run _ a (fun _ _ h => ?_) i; exact h
  refine Key.leaves_run _ b (fun _ _ h => ?_) i; exact h
/-- The bound over gains. -/
def gained (ε : ℝ) (v : Gains) (x e : ℕ → ℕ → ℝ) (M : ℕ) : ℝ :=
  advPrf F T N C A .opened + advCollision F T N C A + 1 / 2 ^ 257 + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ) +
    (√(Up.Held.Z1 N 0 (ε + 2 ^ (-194 : ℝ)) 4096 (Key.ended caps engine proved (atSign v M) splitFactor
      (advOpening F T N C A + advCircular F T N C A + proved.eK) (central F T N C A) (advForgery F T N C A + looping v M)) +
      ea caps engine.toEngine (atWide v M) (shifted e M) (sentWide M)) +
      xa caps engine.toEngine (atWide v M) (shifted x M) (sentWide M)) ^ 2
set_option exponentiation.threshold 600 in
theorem forge_le_gained (ou : Outer .opened) (mu : Mus .opened) (mi : Mirrors) (th : Through) (ra : Ranged) {ε v x e M} (tn : T ≤ N)
    (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : E.Correct ε) (gains : v.Bounds Move.isOracle A)
    (parts : Commit.Parts Move.isOracle A x e) (sends : Sends Move.isOracle A M) (signs : Sign.Positive v)
    (signs' : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) : forge F T N .opened C A ≤ gained F T N C A ε v x e M := by
  have r := ra E T N C ε tn most few pos right
  have lim := th E F T N C A tn most few v x e M gains parts sends signs signs'
  obtain ⟨g, s⟩ := Wide.through caps engine _ (rosters E T N C) (links F T N C) _ _ _ _ lim.gains lim.sends
  have low := Key.handed_le (H := 0) (L := proved) r (Actual.premised caps _ _ _ _ ready) _ _
    (by exact fun _ _ _ _ h => signs _ _ _ _ h) g s (hinted F T N C A) (sq_nonneg _)
    (rows_hop _ (Actual.premised caps _ _ _ _ ready))
  have wide := simulated caps 0 engine _ (rosters E T N C) (links F T N C) _ _ (fun a _ _ => a) forging _ r.fits (fair _).1 (fair _).2
    _ _ _ _ lim _ low
  have a := ou E F T N C A tn most few
  have b := mu E F T N C A tn most few v M gains sends
  have c := mi E F T N C A tn most few
  have d : (wideGame F T N C).chance ((toWide F T N C).run A) ≤ gained F T N C A ε v x e M - (advPrf F T N C A .opened +
      advCollision F T N C A + 1 / 2 ^ 257 + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512) + 2 ^ (-1248 : ℝ)) :=
    wide.trans_eq (add_sub_cancel_left ..).symm
  linarith
end Graupel

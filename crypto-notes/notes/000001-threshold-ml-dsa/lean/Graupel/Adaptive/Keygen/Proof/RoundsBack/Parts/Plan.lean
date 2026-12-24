import Graupel.Adaptive.Keygen.Proof.RoundsBack.Plan
import Graupel.Adaptive.Keygen.Proof.Rounds.Couples
/-! # Part (b) on real messages: the plan for the split -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Part
open Classical Finset Function Common Common.Threshold
open Common.Channels (win)
open Moulin.Engine (Crs)
open Moulin.Engine.End (stringP)
open Graupel.Keygen.Links (guesses)
open Graupel.Keygen.Program (rules)
open Net (Seat Base rivals)
open Rounds (Joint Move tracked ground tossed fell afterwards)
open scoped ENNReal
variable (T : ℕ) {N : ℕ} (J : Joint N) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count) (h : Seat N)

/-- A caller of the moves. -/
abbrev Caller := Prog (Move T J F) (Move.Ans T J F) (Forgery types)
def spoilt (f : Forgery types) : Forgery types := { f with sig := ⟨[], 0, fun _ => false⟩ }
/-- The flag for a fall of h that the game would serve, and the fallen parties. -/
def watching (x : Move T J F) (u : Prop × Finset Party) : Prog (Move T J F) (Move.Ans T J F) (x.Ans T J F × Prop × Finset Party) :=
  (fun r => (r, u.1 ∨ x = .late (.fall h.party) ∧ #u.2 + 1 < T, fell x r u.2)) <$> call x
/-- The adversary that gives up at such a fall. -/
def wary (A : Rounds.Adversary T J F) : Rounds.Adversary T J F := fun s =>
  (fun r => if r.2.1 then spoilt r.1 else r.1) <$> (A s).serve (watching T J F h) (False, ∅)
abbrev State := (Rounds.Front J × Finset Party) × Rounds.Left T J F h
/-- The game for h on ideal tosses, with no test on the last echo and with it. -/
abbrev loose (s : Crs (Base N)) := under (Rounds.lower T J loads F c h) (tracked 1 (Rounds.own T J F s))
abbrev strict (s : Crs (Base N)) := under (Rounds.lower T J loads F c h) (agreeing (Rounds.own T J F s))
def outset : State T J F h := ((.start J, ∅), Rounds.first T J F, fun _ => none, .init _)
/-- The verdict on the last state. -/
def verdict (f : Forgery types) (u : State T J F h) : ℝ≥0∞ :=
  win (ro (Wire.Cell.law J.late)) ((Rounds.host T J loads F c h).last f u.2.1) fun z => u.2.2.1 (.inl z)

/-- A win lies in the game of the least party that never falls, and the adversary did not ask for its fall. -/
def Wary : Prop := ∀ T N (J : Joint N) loads (E : Evaluator) (F : Primitives E) c (A : Rounds.Adversary T J F) qH q M m,
  2 ≤ T → T ≤ N → N ≤ 128 → Rounds.Counted T J F A qH q M m → .ofReal (Rounds.forge T J loads F c 1 A) ≤ ∑ h : Seat N with h.val < T,
    ((mean (stringP (Base N)) fun s => mean (lawWith (loose T J loads F c h s) (wary T J F h A s) (outset T J F h)) fun r =>
      verdict T J loads F c h r.1 r.2) + .ofReal (Rounds.tosses q m))
/-- A win needs that h went on, but for a guess. -/
def Went : Prop := ∀ T N (J : Joint N) loads (E : Evaluator) (F : Primitives E) c (h : Seat N) (A : Rounds.Adversary T J F) qH q M m s,
  2 ≤ T → T ≤ N → N ≤ 128 → h.val < T → Rounds.Counted T J F A qH q M m →
  (mean (lawWith (loose T J loads F c h s) (wary T J F h A s) (outset T J F h)) fun r =>
    ind (r.2.1.1.went h.party = none) * verdict T J loads F c h r.1 r.2) ≤ .ofReal (guesses q M)
/-- A last echo passes only on a common digest, but for a guessed tag. -/
def Agrees : Prop := ∀ T N (J : Joint N) loads (E : Evaluator) (F : Primitives E) c (h : Seat N) shown (A : Rounds.Adversary T J F) qH q M m
  (s : Crs (Net.Far N h)) (φ : Forgery types → Rounds.Front J × Finset Party → Wire.Stage J.late T N F →
    Rounds.Table' J → ℝ≥0∞), N ≤ 128 → ¬ shown default → (∀ s, Discreet T F J shown ∅ (A s)) → Rounds.Counted T J F A qH q M m → (∀ f u v t, φ f u v t ≤ 1) →
  (mean (lawWith (loose T J loads F c h (Net.string s)) (wary T J F h A (Net.string s)) (outset T J F h)) fun r =>
      φ r.1 r.2.1 r.2.2.1 fun z => r.2.2.2.1 (.inl z)) ≤
    (mean (lawWith (strict T J loads F c h (Net.string s)) (wary T J F h A (Net.string s)) (outset T J F h)) fun r =>
      φ r.1 r.2.1 r.2.2.1 fun z => r.2.2.2.1 (.inl z)) + 128 * M / 2 ^ 256
/-- With this test, the game for h lies in the static game around the cell. -/
def Lies : Prop := ∀ T N (J : Joint N) loads (E : Evaluator) (F : Primitives E) c (h : Seat N) (A : Rounds.Adversary T J F), N ≤ 128 →
  (mean (stringP (Net.Far N h)) fun s => mean (lawWith (strict T J loads F c h (Net.string s)) (wary T J F h A (Net.string s)) (outset T J F h))
    fun r => ind (r.2.1.1.went h.party ≠ none) * verdict T J loads F c h r.1 r.2) ≤ .ofReal (Real.exp (N * 2 ^ (-75.79 : ℝ))) *
      .ofReal (((afterwards T J loads F c h).real (rules N N (rivals N h) 0 1)).chance (cell T loads F c J h A))
end Graupel.Adaptive.Keygen.RoundsBack.Part

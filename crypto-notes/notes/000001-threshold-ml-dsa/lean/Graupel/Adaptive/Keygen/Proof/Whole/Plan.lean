import Graupel.Adaptive.Keygen.Statement.Whole
import Graupel.Adaptive.Keygen.Proof.Made.Renames
/-! # Keys from the KEM in many sessions: the plan -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Entire
open Classical Finset Function Common Common.Threshold Common.Channels
open Moulin.Engine (Crs)
open Net (Seat Base)
open Rounds (Joint Nonces)
open ManyRounds (Move)
open RoundsKeyed (joint Naming Book under)
open SessionsKeyed (inner)
open Made (Slot Drawn drawn Alike Marks Fronts Stages)
open scoped ENNReal
variable (T : ℕ) {N : ℕ} (J : Joint N) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count) (n Q : ℕ)
  {K₀ : Type} [Fintype K₀] [Inhabited K₀] (κ : Capsule K₀)

/-! ## Names count only by their keys -/
section
variable {T J F} {m : ℕ}
/-- The two states differ in names alone, and in the marks on the keys of the coordinator. -/
structure Twins (K K' : RoundsKeyed.Keys m) (u u' : SessionsKeyed.Stage T J m F) : Prop where
  front : Fronts K K' u.1.1.front u'.1.1.front
  went : ∀ i s, Option.Rel (fun y y' => y.1.nonces = y'.1.nonces ∧ y.2 = y'.2 ∧ Alike K K' i y.1.names y'.1.names) (u.1.1.went i s) (u'.1.1.went i s)
  gone : u.1.1.gone = u'.1.1.gone
  fallen : u.1.1.fallen = u'.1.1.fallen
  heads : u.1.2.1 = u'.1.2.1 ∧ u.1.2.2.1 = u'.1.2.2.1
  halls : List.Forall₂ (fun y y' => y.1 = y'.1 ∧ Stages K K' y.2 y'.2) u.1.2.2.2 u'.1.2.2.2
  tosses : u.2 = u'.2
end
/-- One move on the keys K, over the oracles. -/
abbrev moved {m : ℕ} (K : RoundsKeyed.Keys m) (s : Crs (Base N)) (x : Move T (joint J m) F) (u : SessionsKeyed.Stage T J m F) (t : Tab (RoundsKeyed.Cell.Ans (N := N))) :=
  lawWith (ro RoundsKeyed.Cell.law) ((inner T J m loads F n Q s x u).via fun z => under J m K (.inl z)) t

/-! ## The layer in the game of SessionsKeyed, with a mark for each capsule -/
abbrev Laid := (Made.Desk n κ N × Marks N n) × Book (N := N) (2 * n) × SessionsKeyed.Stage T J (2 * n) F
def laid (d : Drawn n κ N) (K : RoundsKeyed.Keys (2 * n)) (s : Crs (Base N)) (x : Call T J F n κ) (u : Laid T J F n κ) :
    Prog (RoundsKeyed.Cell N) RoundsKeyed.Cell.Ans (x.Ans × Laid T J F n κ) :=
  (fun r => (r.1.1, (r.1.2, fun y => mark d.2 u.1.1.fallen y (u.1.2 y) x), r.2)) <$>
    (serving (Z := Empty) (V := Nothing) T J F d.2 (fun j => (d.1 j).2) (fun j y => pure (κ.decaps (d.1 j).2 y)) x u.1.1).serve
      (fun | .inl x, v => step T J loads F n Q K s x v | .inr z, _ => z.elim) u.2
def closing {m : ℕ} (K : RoundsKeyed.Keys m) (f : Nonces N × Forgery types) (u : SessionsKeyed.Stage T J m F) :
    Prog (RoundsKeyed.Cell N) RoundsKeyed.Cell.Ans Prop := (ManyRounds.won T (joint J m) F c f u.1.2).via fun z => under J m K (.inl (.inl z))
/-- The mean of φ on the verdict and the marks, for the capsules d. -/
def worth (A : Adversary T J F n κ) (d : Drawn n κ N) (φ : Prop → Marks N n → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif (RoundsKeyed.Keys (2 * n))) fun K => mean (Moulin.Engine.distM 0 (Moulin.Engine.crs (G := Base N))) fun s =>
    mean (lawWith (ro RoundsKeyed.Cell.law) (do
      let r ← (A (s, fun j => (d.1 j).1, fun x => (d.2 x).1)).serve (laid T J loads F n Q κ d K s)
        ((.start n κ, fun _ => (0, False)), .start _, .start T J _ F)
      (·, r.2.1.2) <$> closing T J F c K r.1 r.2.2.2) fun _ => none) fun r => φ r.1.1 r.1.2

/-! ## The steps -/
def Each (p : ∀ T N (J : Joint N) (_ : Table → Prop) (E : Evaluator) (F : Primitives E) (_ : Count) n (_ : ℕ) (K₀ : Type) [Fintype K₀] [Inhabited K₀]
    (κ : Capsule K₀), Adversary T J F n κ → Prop) : Prop :=
  ∀ T N J loads E F c n Q K₀ [Fintype K₀] [Inhabited K₀] κ A, N ≤ 128 → p T N J loads E F c n Q K₀ κ A
/-- The game with uniform keys, read on the layer. -/
def Unmade : Prop := Each fun T _ J loads _ F c n Q _ _ _ κ A => .ofReal (SessionsKeyed.forge T J (2 * n) loads F c n Q (unmade T J F n κ A)) =
  mean (drawn n κ) fun d => worth T J loads F c n Q κ A d fun ok _ => ind ok
/-- On good capsules the real game is the layer's game until a call is marked. -/
def Couples : Prop := Each fun T _ J loads _ F c n Q _ _ _ κ A => .ofReal (forge T J loads F c n Q κ A) ≤
  mean (drawn n κ) fun d => if Made.Good d then worth T J loads F c n Q κ A d fun ok u => ind (ok ∨ ∃ s, (u s).2) else 1
/-- The chance that the solver for s accepts, with the true secret or with a uniform one. -/
def accepts (q : ℕ) (s : Slot N n) (A : Adversary T J F n κ) (real : Bool) : ℝ := (Env.random fun e : Empty => e.elim).Pr do
  let k ← (κ.kem (O := Empty) (RO := Nothing)).keygen; let x ← κ.kem.encaps k.1; let u ← sample (unif K₀)
  (toKem T J loads F n Q κ q s A (k.1, x.1, if real then x.2 else u)).via fun
    | .inl y => call y
    | .inr y => if y = x.1 then pure none else some <$> κ.kem.decaps k.2 y
/-- With the true secret the solver runs the layer's game. -/
def Runs : Prop := Each fun T _ J loads _ F c n Q K₀ _ _ κ A => ∀ q s, q ≤ Fintype.card K₀ → .ofReal (accepts T J loads F n Q κ q s A true) =
  mean (drawn n κ) fun d => worth T J loads F c n Q κ A d fun _ u => if (u s).2 then 1 else ((q - (u s).1 : ℕ) : ℝ≥0∞) / Fintype.card K₀
/-- With a uniform secret it accepts with chance q over the number of secrets at most. -/
def Guesses : Prop := Each fun T _ J loads _ F _ n Q K₀ _ _ κ A => ∀ q s, (∀ x, Law.Calls (fun | .half .. => true | _ => false) (A x) q) →
  accepts T J loads F n Q κ q s A false ≤ q / Fintype.card K₀
/-- The counts of all capsules add up to q at most. -/
def Tallies : Prop := Each fun T _ J loads _ F c n Q _ _ _ κ A => ∀ q d, (∀ x, Law.Calls (fun | .half .. => true | _ => false) (A x) q) →
  worth T J loads F c n Q κ A d (fun _ u => ind ¬ ∑ s, (u s).1 ≤ q) = 0
end Graupel.Adaptive.Keygen.Entire

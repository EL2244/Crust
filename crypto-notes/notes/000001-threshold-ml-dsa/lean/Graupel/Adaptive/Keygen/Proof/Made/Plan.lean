import Graupel.Adaptive.Keygen.Statement.Made
import Graupel.Adaptive.Keygen.Proof.Wire.KeyTools
import Graupel.Adaptive.Keygen.Proof.Net.Splits
/-! # Keys from the KEM: the plan -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made
open Classical Finset Function Common Common.Threshold Common.Channels
open Moulin.Engine (Crs)
open Net (Seat Base)
open Rounds (Joint Move)
open RoundsKeyed (joint Naming Book under inner)
open scoped ENNReal
variable (T : ℕ) {N : ℕ} (J : Joint N) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count) (n : ℕ)
  {K₀ : Type} [Fintype K₀] [Inhabited K₀] (κ : Capsule K₀)

/-! ## Names count only by their keys -/
section
variable {T J F} {m : ℕ}
/-- The names of party i give the same keys under K and K'. -/
def Alike (K K' : RoundsKeyed.Keys m) (i : Party) (a a' : Party → Naming m) : Prop :=
  ∀ j, (a j).elim (K.1 (min i j, max i j)) id = (a' j).elim (K'.1 (min i j, max i j)) id
/-- The two states differ in names alone, and in the marks on the keys of the coordinator. -/
structure Twins (K K' : RoundsKeyed.Keys m) (u u' : RoundsKeyed.Stage T J m F) : Prop where
  world : u.1.1.1.world = u'.1.1.1.world
  lines : ∀ j i, let a := u.1.1.1.lines j i; let a' := u'.1.1.1.lines j i
    a.first = a'.first ∧ a.nonces = a'.nonces ∧ a.listed = a'.listed ∧ Alike K K' j.party a.names a'.names
  went : ∀ i, Option.Rel (fun y y' => y.1.nonces = y'.1.nonces ∧ y.2 = y'.2 ∧ Alike K K' i y.1.names y'.1.names) (u.1.1.1.went i) (u'.1.1.1.went i)
  fallen : u.1.1.2 = u'.1.1.2
  ended : u.1.2.1 = u'.1.2.1
  seats : u.1.2.2.1 = u'.1.2.2.1 ∧ ∀ i, (u.1.2.2.1 i).me = i
  ring : u.1.2.2.2.1.1.vowed = u'.1.2.2.2.1.1.vowed ∧ ∀ i, Alike K K' i (u.1.2.2.2.1.1.names i) (u'.1.2.2.2.1.1.names i)
  signing : u.1.2.2.2.2 = u'.1.2.2.2.2
  tosses : u.2 = u'.2
end
/-- One move on the keys K, over the oracles. -/
abbrev moved {m : ℕ} (K : RoundsKeyed.Keys m) (s : Crs (Base N)) (x : Move T (joint J m) F) (u : RoundsKeyed.Stage T J m F) (t : Tab (RoundsKeyed.Cell.Ans (N := N))) :=
  lawWith (ro RoundsKeyed.Cell.law) ((inner T J m loads F n s x u).via fun z => under J m K (.inl z)) t
/-- **Moves on twins.** A move that is no look gives the same answer. A reply may name alike keys, and an order to begin any marks. -/
def Renames : Prop := ∀ T N (J : Joint N) m loads (E : Evaluator) (F : Primitives E) n (K K' : RoundsKeyed.Keys m) s u u' t, K.2 = K'.2 → Twins K K' u u' →
  let Same {α : Type} (r r' : (α × RoundsKeyed.Stage T J m F) × Tab (RoundsKeyed.Cell.Ans (N := N))) := r.1.1 = r'.1.1 ∧ r.2 = r'.2 ∧ Twins K K' r.1.2 r'.1.2
  (∀ x, (∀ z, x ≠ .look z) → (∀ z, x ≠ .late (.look z)) → (∀ j i r y g a, x ≠ .reply j i r y g a) →
    Coupled Same 1 0 (moved T J loads F n K s x u t) (moved T J loads F n K' s x u' t)) ∧
  (∀ (j : Seat N) i r y g a a', Alike K K' j.party a a' →
    Coupled Same 1 0 (moved T J loads F n K s (.reply j i r y g a) u t) (moved T J loads F n K' s (.reply j i r y g a') u' t)) ∧
  ∀ i x y z k k', Coupled Same 1 0 (moved T J loads F n K s (.late (.order i (.begin x y z k))) u t)
    (moved T J loads F n K' s (.late (.order i (.begin x y z k'))) u' t)

/-! ## The layer in the game of RoundsKeyed, with a mark for each capsule -/
abbrev Marks (N n : ℕ) := Slot N n → ℕ × Prop
abbrev Laid := (Desk n κ N × Marks N n) × Book (N := N) (2 * n) × RoundsKeyed.Stage T J (2 * n) F
def laid (d : Drawn n κ N) (K : RoundsKeyed.Keys (2 * n)) (s : Crs (Base N)) (x : Call T J F n κ) (u : Laid T J F n κ) :
    Prog (RoundsKeyed.Cell N) RoundsKeyed.Cell.Ans (x.Ans × Laid T J F n κ) :=
  (fun r => (r.1.1, (r.1.2, fun y => mark d.2 u.1.1.fallen y (u.1.2 y) x), r.2)) <$>
    (serving (Z := Empty) (V := Nothing) T J F d.2 (fun j => (d.1 j).2) (fun j y => pure (κ.decaps (d.1 j).2 y)) x u.1.1).serve
      (fun | .inl x, v => step T J loads F n K s x v | .inr z, _ => z.elim) u.2
def closing {m : ℕ} (K : RoundsKeyed.Keys m) (f : Forgery types) (u : RoundsKeyed.Stage T J m F) : Prog (RoundsKeyed.Cell N) RoundsKeyed.Cell.Ans Prop :=
  (((∃ i, (u.1.2.2.1 i).round = 32) ∧ ·) <$> Wire.onAsk (joint J m).late
    (onQuery ((model F T N).forged 4 (c.new T N F u.1.2.2.2.2.2) f u.1.2.2.2.2.1))).via fun z => under J m K (.inl (.inl z))
/-- The mean of φ on the verdict and the marks, for the capsules d. -/
def worth (A : Adversary T J F n κ) (d : Drawn n κ N) (φ : Prop → Marks N n → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif (RoundsKeyed.Keys (2 * n))) fun K => mean (Moulin.Engine.distM 0 (Moulin.Engine.crs (G := Base N))) fun s =>
    mean (lawWith (ro RoundsKeyed.Cell.law) (do
      let r ← (A (s, fun j => (d.1 j).1, fun x => (d.2 x).1)).serve (laid T J loads F n κ d K s)
        ((.start n κ, fun _ => (0, False)), .start _, .start T J _ F)
      (·, r.2.1.2) <$> closing T J F c K r.1 r.2.2.2) fun _ => none) fun r => φ r.1.1 r.1.2
variable {n κ} in
/-- Each capsule decapsulates to its secret, and no two capsules for one party are equal. -/
def Good (d : Drawn n κ N) : Prop := (∀ s : Slot N n, κ.decaps (d.1 s.2.2).2 (d.2 s).1 = (d.2 s).2) ∧
  ∀ s s' : Slot N n, s.2.2 = s'.2.2 → (d.2 s).1 = (d.2 s').1 → s = s'

/-! ## The steps -/
def Each (p : ∀ T N (J : Joint N) (_ : Table → Prop) (E : Evaluator) (F : Primitives E) (_ : Count) n (K₀ : Type) [Fintype K₀] [Inhabited K₀]
    (κ : Capsule K₀), Adversary T J F n κ → Prop) : Prop :=
  ∀ T N J loads E F c n K₀ [Fintype K₀] [Inhabited K₀] κ A, N ≤ 128 → p T N J loads E F c n K₀ κ A
/-- The game with uniform keys, read on the layer. -/
def Unmade : Prop := Each fun T _ J loads _ F c n _ _ _ κ A => .ofReal (RoundsKeyed.forge T J (2 * n) loads F c n (unmade T J F n κ A)) =
  mean (drawn n κ) fun d => worth T J loads F c n κ A d fun ok _ => ind ok
/-- On good capsules the real game is the layer's game until a call is marked. -/
def Couples : Prop := Each fun T _ J loads _ F c n _ _ _ κ A => .ofReal (forge T J loads F c n κ A) ≤
  mean (drawn n κ) fun d => if Good d then worth T J loads F c n κ A d fun ok u => ind (ok ∨ ∃ s, (u s).2) else 1
/-- Capsules are good but for failures and repeats. -/
def Faults : Prop := ∀ N n (K₀ : Type) [Fintype K₀] [Inhabited K₀] (κ : Capsule K₀), mean (drawn (N := N) n κ) (fun d => ind ¬ Good d) ≤
  .ofReal ((N ^ 2 * n : ℝ) * κ.failure + (N ^ 2 * n : ℝ) ^ 2 * repeats κ)
/-- The chance that the solver for s accepts, with the true secret or with a uniform one. -/
def accepts (q : ℕ) (s : Slot N n) (A : Adversary T J F n κ) (real : Bool) : ℝ := (Env.random fun e : Empty => e.elim).Pr do
  let k ← (κ.kem (O := Empty) (RO := Nothing)).keygen; let x ← κ.kem.encaps k.1; let u ← sample (unif K₀)
  (toKem T J loads F n κ q s A (k.1, x.1, if real then x.2 else u)).via fun
    | .inl y => call y
    | .inr y => if y = x.1 then pure none else some <$> κ.kem.decaps k.2 y
/-- With the true secret the solver runs the layer's game. -/
def Runs : Prop := Each fun T _ J loads _ F c n K₀ _ _ κ A => ∀ q s, q ≤ Fintype.card K₀ → .ofReal (accepts T J loads F n κ q s A true) =
  mean (drawn n κ) fun d => worth T J loads F c n κ A d fun _ u => if (u s).2 then 1 else ((q - (u s).1 : ℕ) : ℝ≥0∞) / Fintype.card K₀
/-- With a uniform secret it accepts with chance q over the number of secrets at most. -/
def Guesses : Prop := Each fun T _ J loads _ F _ n K₀ _ _ κ A => ∀ q s, (∀ x, Law.Calls (fun | .half .. => true | _ => false) (A x) q) →
  accepts T J loads F n κ q s A false ≤ q / Fintype.card K₀
/-- The counts of all capsules add up to q at most. -/
def Tallies : Prop := Each fun T _ J loads _ F c n _ _ _ κ A => ∀ q d, (∀ x, Law.Calls (fun | .half .. => true | _ => false) (A x) q) →
  worth T J loads F c n κ A d (fun _ u => ind ¬ ∑ s, (u s).1 ≤ q) = 0
end Graupel.Adaptive.Keygen.Made

import Graupel.Adaptive.Keygen.Statement.RoundsKeyed
import Graupel.Adaptive.Keygen.Witness.RoundsSpec
/-! # All rounds under keys: a store is reached and the game is won

The coordinator is that of RoundsSpec. It keeps the keys that the falls show, and it reads a stream of a fallen party by a call of the
oracle at such a key. It names the first key of each pair and no key of its own. The win has a positive chance along one path, on
which the oracle gives simple values under all keys. So the claim shows a store, and it does not test the keys. The limits of
RoundsSpec hold here, and no control cuts a part of this game. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsKeyed.Control
open Classical Finset Function Common Common.Threshold
variable (T : ℕ) {N : ℕ} (J : Rounds.Joint N) (m : ℕ) {E : Evaluator} (F : Primitives E)

/-- The keys that the falls have shown. -/
abbrev Known := Party → Option ((Party → Fin (m + 1) → Key) × (Fin 4 → Digest))
def ask (x : Call T J m F) : Prog (Call T J m F) (Call.Ans T J m F) x.Ans := call x
/-- A move of Rounds, made under keys. -/
def lifted : (x : Rounds.Move T (joint J m) F) → Known m → Prog (Call T J m F) (Call.Ans T J m F) (x.Ans T _ F × Known m)
  | .late (.fall j), s => (fun r => (r.map (·.1), r.elim s fun y => update s j y.2)) <$> ask T J m F (.fall j)
  | .late (.look (.inl ((a, i, j), x))), s => (((s i).map (·.1 j)).or ((s j).map (·.1 i))).elim (pure (none, s)) fun k =>
      (some ·, s) <$> ask T J m F (.pair (a.elim k id) x)
  | .late (.look (.inr d)), s => let l := label J m d; (s l.2.1).elim (pure (none, s)) fun k => (some ·, s) <$> ask T J m F (.own (k.2 l.1) d)
  | x, s => (·, s) <$> ask T J m F (.move x)
def forging (when : Party → ℕ) (ι : ℕ) (msg : Bytes) : Adversary T J m F := fun s =>
  Prod.fst <$> (Rounds.Control.forging T (joint J m) F when ι msg s).serve (lifted T J m F) fun _ => none
/-- **The game under keys is won**, with fewer than T falls, in the engine and after it, and no test on loading. -/
def Won : Prop := ∀ T N (J : Rounds.Joint N) m (E : Evaluator) (F : Primitives E) c n when ι msg, 2 ≤ T → T ≤ N → N ≤ 128 → 1 ≤ n →
  ι ≤ 21 → (∀ j, when j ≠ 30) → #(Wire.Control.falling N when) < T → 0 < forge T J m (fun _ => True) F c n (forging T J m F when ι msg)
end Graupel.Adaptive.Keygen.RoundsKeyed.Control

import Graupel.Adaptive.Keygen.Witness.MadeKeys
import Graupel.Adaptive.Keygen.Witness.RoundsSpec
/-! # Keys from the KEM: a store is reached and the game is won

The coordinator hands the first run of each party the true capsules, and then it is the coordinator of RoundsSpec. It forms the key of
a fallen party with a peer from the decapsulation key and the secret that the fall showed, and it reads the streams by calls of the
oracle at this key. The win has a positive chance along one path, on which the oracles give simple values at all secrets and keys. So
this claim shows a store, a coordinator that hands on false capsules meets it too, and MadeKeys has the claims on keys. The limits of RoundsSpec hold here, and no control cuts a part. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made.Control
open Classical Finset Function Common Common.Threshold Common.Channels
open Net (Seat)
open RoundsKeyed (joint label)
variable (T : ℕ) {N : ℕ} (J : Rounds.Joint N) {E : Evaluator} (F : Primitives E) (n : ℕ) {K₀ : Type} (κ : Capsule K₀)
  (ct : Slot N n → κ.CT) (z : Fin n)

/-- What the falls have shown: the place, the keys of coins, the decapsulation key and the secrets. -/
abbrev Known (N : ℕ) := Party → Option (Seat N × (Fin 4 → Digest) × κ.DK × (Fin n → Seat N → K₀))
abbrev Player := Prog (Call T J F n κ) (Call.Ans T J F n κ)
def ask (x : Call T J F n κ) : Player T J F n κ x.Ans := call x
/-- The key of a fallen party with the peer p in run z. -/
def formed (y : Seat N × (Fin 4 → Digest) × κ.DK × (Fin n → Seat N → K₀)) (p : Party) : Player T J F n κ Key := do
  let a := y.1; let b : Seat N := if l : p.val < N then ⟨p, l⟩ else a
  let k : Key ← ask T J F n κ (.half (κ.decaps y.2.2.1 (ct (b, z, a))) (b, a, ct (b, z, a), ct (a, z, b)))
  let k' : Key ← ask T J F n κ (.half (y.2.2.2 z b) (a, b, ct (a, z, b), ct (b, z, a)))
  pure (k + k')
/-- A move of Rounds, made under keys from the KEM. -/
def lifted : (x : Rounds.Move T (joint J (2 * n)) F) → Known n κ N → Player T J F n κ (x.Ans T _ F × Known n κ N)
  | .late (.fall j), s => if l : j.val < N then (fun r => (r.map (·.1), r.elim s fun y => update s j (some (⟨j, l⟩, y.2)))) <$>
      ask T J F n κ (.fall ⟨j, l⟩) else pure (none, s)
  | .late (.look (.inl ((_, i, j), x))), s => (((s i).map (·, j)).or ((s j).map (·, i))).elim (pure (none, s)) fun y => do
      (some ·, s) <$> ask T J F n κ (.pair (← formed T J F n κ ct z y.1 y.2) x)
  | .late (.look (.inr d)), s => let l := label J _ d; (s l.2.1).elim (pure (none, s)) fun y => (some ·, s) <$> ask T J F n κ (.own (y.2.1 l.1) d)
  | x, s => (·, s) <$> ask T J F n κ (.move x)
def forging (when : Party → ℕ) (ι : ℕ) (msg : Bytes) : Adversary T J F n κ := fun (s, _, ct) => do
  let _ ← each N fun j => ask T J F n κ (.hand j z fun p => ct (p, z, j))
  Prod.fst <$> (Rounds.Control.forging T (joint J (2 * n)) F when ι msg s).serve (lifted T J F n κ ct z) fun _ => none
/-- **The game with keys from the KEM is won**, with fewer than T falls, in the engine and after it, and no test on loading. -/
def Won : Prop := ∀ T N (J : Rounds.Joint N) (E : Evaluator) (F : Primitives E) c n (K₀ : Type) (κ : Capsule K₀) (z : Fin n) when ι msg,
  2 ≤ T → T ≤ N → N ≤ 128 → z.val = 0 → ι ≤ 21 → (∀ j, when j ≠ 30) → #(Wire.Control.falling N when) < T →
  0 < forge T J (fun _ => True) F c n κ (forging T J F n κ z when ι msg)
def Claims : Prop := Won ∧ Agrees ∧ Opens
end Graupel.Adaptive.Keygen.Made.Control

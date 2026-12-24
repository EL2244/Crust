import Graupel.Adaptive.Keygen.Statement.Whole
import Graupel.Adaptive.Keygen.Witness.ManyRoundsSpec
/-! # The joined game: a store is reached, a fall shows the keys of the KEM, and a run needs its capsules

The coordinator hands the first run of each party the true capsules, and then it is the coordinator of ManyRoundsSpec, in one session
and with falls from round 24 on. It forms the key of a fallen party with a peer from the decapsulation key and the secret that the
fall showed, and it reads the streams by calls of the oracle at this key. The win has a positive chance along one path, on which the
oracles give simple values at all secrets and keys. So the claim holds for each KEM, it shows a store, and it tests no key. The other
claims read single states. No claim plays a second session to a store, gives a rate or cuts a part of the game. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Entire.Control
open Classical Finset Function Common Common.Threshold Common.Channels
open Net (Seat)
open RoundsKeyed (joint label)
open Made (Slot Drawn)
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
/-- A move of ManyRounds, made under keys from the KEM. -/
def lifted : (x : ManyRounds.Move T (joint J (2 * n)) F) → Known n κ N → Player T J F n κ (x.Ans × Known n κ N)
  | .fall j, s => if l : j.val < N then (fun r => (r.map (·.1), r.elim s fun y => update s j (some (⟨j, l⟩, y.2)))) <$>
      ask T J F n κ (.fall ⟨j, l⟩) else pure (none, s)
  | .within _ (.look (.inl ((_, i, j), x))), s => (((s i).map (·, j)).or ((s j).map (·, i))).elim (pure (some none, s)) fun y => do
      (fun r => (some (some r), s)) <$> ask T J F n κ (.pair (← formed T J F n κ ct z y.1 y.2) x)
  | .within _ (.look (.inr d)), s => let l := label J _ d
      (s l.2.1).elim (pure (some none, s)) fun y => (fun r => (some (some r), s)) <$> ask T J F n κ (.own (y.2.1 l.1) d)
  | x, s => (·, s) <$> ask T J F n κ (.move x)
def forging (when : Party → ℕ) (msg : Bytes) : Adversary T J F n κ := fun (s, _, ct) => do
  let _ ← each N fun j => ask T J F n κ (.hand j z fun p => ct (p, z, j))
  Prod.fst <$> (ManyRounds.Control.embedded T (joint J (2 * n)) F (fun _ => .inl 0)
    (Rounds.Control.forging T (joint J (2 * n)) F when 21 msg) s).serve (lifted T J F n κ ct z) fun _ => none

/-- **A store is reached and the game is won**, with fewer than T falls from round 24 on and no test on loading. -/
def Won : Prop := ∀ T N (J : Rounds.Joint N) (E : Evaluator) (F : Primitives E) c n Q (K₀ : Type) (κ : Capsule K₀) (z : Fin n) when msg,
  2 ≤ T → T ≤ N → N ≤ 128 → z.val = 0 → 1 ≤ Q → (∀ j, when j ≠ 23 ∧ when j ≠ 30) → #(Wire.Control.falling N when) < T →
  0 < forge T J (fun _ => True) F c n Q κ (forging T J F n κ z when msg)
def Each (p : ∀ (_ : ℕ) N (_ : Rounds.Joint N) (E : Evaluator) (_ : Primitives E) n (K₀ : Type) (κ : Capsule K₀), Drawn n κ N →
    (Party → Fin 4 → Digest) → Seat N → Prop) : Prop := ∀ T N J E F n K₀ κ d own j, p T N J E F n K₀ κ d own j
/-- A served fall shows the decapsulation key, the secrets of the capsules, the keys of coins and one state for each session. -/
def Shows : Prop := Each fun T N J _ F n _ κ d own j => ∀ loads Q s b w (u : SessionsKeyed.Stage T J (2 * n) F), Many.Falls T N u.1.2.2.1 j.party →
  ∃ y b' u', (answer T J F n κ d own (.fall j) (b, w)).serve (fun
      | .inl x, v => RoundsKeyed.up J _ (SessionsKeyed.inner T J _ loads F n Q s x v) | .inr x, v => (·, v) <$> call (Sum.inr x)) u =
    pure ((some (y, own j.party, (d.1 j).2, fun i p => (d.2 (j, i, p)).2), b', w), u') ∧ y.length = u.1.2.2.2.length ∧ j.party ∈ b'.fallen
/-- A reply to a run that holds no capsules is refused. -/
def Waits : Prop := Each fun T _ J _ F n _ κ d own j => ∀ b (w : Made.Holding n _) i r x t a, w j i = none →
  answer T J F n κ d own (.move (.early (.reply j i r x t a))) (b, w) = pure (none, b, w)
/-- The result of a program that draws nothing, under the answers h. -/
def outcome {X α : Type} {R : X → Type} (h : (x : X) → R x) : Prog X R α → Option α
  | .ret a => some a | .draw _ _ => none | .ask x k => outcome h (k (h x))
/-- Two parties that get each other's capsules hold one key, if the capsules decapsulate to their secrets. -/
def Agree : Prop := ∀ T (J : Rounds.Joint 2) (E : Evaluator) (F : Primitives E) (K₀ : Type) (κ : Capsule K₀) (d : Drawn 1 κ 2) own H,
  (∀ s : Slot 2 1, κ.decaps (d.1 s.2.2).2 (d.2 s).1 = (d.2 s).2) →
  let key (j : Seat 2) (p : Party) := ((outcome H (answer T J F 1 κ d own (.hand j 0 fun p => (d.2 (p, 0, j)).1)
    (.start _, fun _ _ => none))).bind (·.2.2 j 0)).map (· p)
  (key 0 1).isSome ∧ key 0 1 = key 1 0
def Claims : Prop := Won ∧ Shows ∧ Waits ∧ Agree
end Graupel.Adaptive.Keygen.Entire.Control

import Graupel.Adaptive.Keygen.Statement.Keyed
import Graupel.Adaptive.Keygen.Witness.WireSpec
/-! # Rounds 23 to 32 under keys with falls: the game is won, and a fall shows the keys of the streams

The coordinator is that of WireSpec. It keeps the keys that the falls show, and it reads a stream of a fallen party by a call of
the oracle at such a key. It names no key of its own. The limits of WireSpec hold here, and no control cuts a part of this game. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Keyed.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names)
open Graupel.Keygen.Links (Tools Seat Peer Lines)
open Graupel.Keygen.Whole.Control (rate)
variable (Λ : Tools) (T N : ℕ) {E : Evaluator} (F : Primitives E) (when : Party → ℕ)

/-! ## The coordinator -/
abbrev Player := Prog (Call Λ T N F) (Call.Ans Λ T N F)
def ask (x : Call Λ T N F) : Player Λ T N F x.Ans := call x
/-- The keys that the falls have shown. -/
abbrev Known := Party → Option ((Party → Bool → Key) × (Fin 4 → Digest))
/-- A call of Wire, made under keys. -/
def keyed : (x : Wire.Call (tools Λ) T N F ⊕ Names) → Known →
    Player Λ T N F (Tamper.Named (Wire.Call.Ans (tools Λ) T N F) Names x × Known)
  | .inl (.move x), s => (·, s) <$> ask Λ T N F (.move x) | .inl (.stream z), s => (·, s) <$> ask Λ T N F (.stream z)
  | .inl (.hash x), s => (·, s) <$> ask Λ T N F (.hash x) | .inl (.order i o), s => (·, s) <$> ask Λ T N F (.order i o)
  | .inr σ, s => (·, s) <$> ask Λ T N F (.names σ) | .inl (.seat ..), s => pure ((), s)
  | .inl (.fall j), s => (fun r => (r.map (·.1), r.elim s fun y => update s j y.2)) <$> ask Λ T N F (.fall j)
  | .inl (.look (.inl ((n, a, b), x))), s => (((s a).map (·.1 b)).or ((s b).map (·.1 a))).elim (pure (none, s)) fun k =>
      (some ·, s) <$> ask Λ T N F (.pair (n.elim k id) x)
  | .inl (.look (.inr d)), s => (s (label d).2.1).elim (pure (none, s)) fun k => (some ·, s) <$> ask Λ T N F (.own (k.2 (label d).1) d)
/-- The forger of WireSpec under keys. -/
def forging (msg : Bytes) : Adversary Λ T N F :=
  Prod.fst <$> (Wire.Control.forging (tools Λ) T N F when msg ()).serve (keyed Λ T N F) fun _ => none
/-- The relay, and then calls of the oracle at the shown keys. Each fall after the store has shown stored keys that these calls give. -/
def matching : Player Λ T N F Prop := do
  let r ← (Wire.Control.relay (tools Λ) T N F when).serve (keyed Λ T N F) fun _ => none
  let x ← each 128 fun j => each 128 fun i => (r.2 j).elim (pure 0) fun k =>
    ask Λ T N F (.pair (k.1 i false) (min j i, max j i, .stored default))
  pure (∀ j : Party, j.val < N → when j = 32 → (r.2 j).isSome ∧ ∃ y ∈ r.1.2 j, ∀ i, Peer N j i → y.2.2.keys i = (x j i : Lines).2.2)

/-! ## Claims -/
/-- The chance that p ends with a true statement, in the game of Keyed.forge. -/
def chance (p : Player Λ T N F Prop) : ℝ := (Env.random Cell.law).Pr do
  let K ← sample (unif Keys)
  (Prod.fst <$> (Prod.fst <$> p.serve (fun x C => passing Λ T N F K C (fun x => call (Sum.inl x))
    (fun k x => call (Sum.inr (Sum.inl (k, Λ.hashed x)))) (fun k d => call (Sum.inr (Sum.inr (k, (label d).2)))) x) ∅).serve
      (beside Λ T N (fun _ => True) F) (false, Seat.blank, (⟨fun _ _ => Sum.inl false, 0, fun _ => none⟩, fun _ => ∅),
        ⟨⟨Keygen.Whole.View.start.table, []⟩, blank T N, ()⟩, [])).via (under Λ K)
/-- The forger with unbounded time wins under keys, at each count and for each hash. -/
def Won : Prop := Wire.Control.Each fun Λ T N _ F when => ∀ c msg,
  rate T N ∅ (·.bit = 1) ≤ forge Λ T N (fun _ => True) F c (forging Λ T N F when msg)
/-- The oracle at the shown keys gives the keys that the parties stored. -/
def Shows : Prop := Wire.Control.Each fun Λ T N _ F when => rate T N ∅ (·.bit = 1) ≤ chance Λ T N F (matching Λ T N F when)
def Claims : Prop := Won ∧ Shows
end Graupel.Adaptive.Keygen.Keyed.Control

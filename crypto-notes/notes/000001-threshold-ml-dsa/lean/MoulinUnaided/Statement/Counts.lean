import MoulinUnaided.Statement.Reduction
import Common.Hops.Statement.Boxes
/-! # The simulator is cheap

It passes each call of an oracle on as one call, and answers each other call with few calls of its own. So it runs around a
classical or a quantum caller with the same calls of the oracles, up to a term in the number of messages. -/
noncomputable section
namespace MoulinUnaided
open Common Common.Hop
variable {I Q Q' α α' σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- The host `h` passes a call that `o` marks on as one call that `o'` marks, and keeps its state. For any call it makes at
most `w` marked calls and `m` others. -/
structure Light (o : Q → Bool) (o' : Q' → Bool) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (w m : ℕ) : Prop where
  forward : ∀ x, o x → ∃ (y : Q') (e : R' y → R x), o' y ∧ ∀ s, h x s = (fun r => (e r, s)) <$> call y
  oracles : ∀ x s, (h x s).Calls o' w
  messages : ∀ x s, (h x s).Calls (!o' ·) m
/-- A host with a first input and state and a last step, as a layer with no oracle of its own. -/
def layerOf (first : I × σ) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (last : α × σ → α') : Layer I R α Unit R' α' :=
  ⟨σ, Empty, Nothing, fun _ => .pure (), fun _ => pure first, fun x s => (h x s).via fun y => call (R := Two R' Nothing) (.inl y),
    fun a s => pure (last (a, s))⟩
/-- What a light host gives: counts around a classical program, and the profile of a layer for quantum ones. -/
def LightHosts : Prop := ∀ (I Q Q' α α' σ : Type) (R : Q → Type) (R' : Q' → Type) o o'
  (h : (x : Q) → σ → Prog Q' R' (R x × σ)) w m (first : I × σ) (last : α × σ → α'), Light o o' h w m →
  let L := layerOf first h last
  (∀ A, L.run A () = last <$> (A first.1).serve h first.2) ∧
  (∀ A n M, (∀ i, Law.Calls o (A i) n) → Sends o A M → (∀ i, Law.Calls o' (L.run A i) (n + w * M)) ∧ Sends o' (L.run A) (m * M)) ∧
  (∃ ans, L.Reads o o' (fun _ => ()) ans id) ∧ L.Steps o (Sum.elim o' fun _ => true) (fun _ => True) w ∧
    L.Steps o (onBelow (!o' ·)) (fun _ => True) m
/-- **The simulator of the core** makes at most 35 calls of the oracles and 8 other calls to the ideal signer for a message. -/
def Core.Cheap : Prop := ∀ Q, Light Core.Call.isOracle Moulin.IdealSigner.Call.isOracle (Core.simulate Q) 35 8
/-- The host that the step from the scheme to the core puts around the adversary. -/
def coreHost (Q : Caps) (x : Threshold.Move (scheme Q)) (g : Threshold.Config (shadow Q)) : Cored (x.Reply × Threshold.Config (shadow Q)) :=
  (toShadow Q x).serve (capped (shadow Q) Q).answer g
/-- **The step to the core** makes at most 42 calls of the oracles and 12 other calls for a move. -/
def CheapToCore : Prop := ∀ Q, Light Threshold.Move.isOracle Core.Call.isOracle (coreHost Q) 42 12
/-- **The whole reduction** makes `n + 462 M` calls of the oracles and `96 M` other calls around an adversary with `n` and `M`. -/
def Counted : Prop := ∀ Q C (A : Threshold.Adversary (scheme Q) (Threshold.Forgery τ)) n M,
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
  let B := Core.simulator Q (toCore Q C A)
  (∀ i, Law.Calls Moulin.IdealSigner.Call.isOracle (B i) (n + 462 * M)) ∧ Sends Moulin.IdealSigner.Call.isOracle B (96 * M)
end MoulinUnaided

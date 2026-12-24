import Block.Statement.Scheme
import Common.Threshold.Abort
/-! # A signature that is built from the signers' rounds

The goal `Model.delivered` reads no online message, so a relay can meet it with values of its own. The condition below ties the
coordinator's last step to the honest signers: the public part of the nonce is the one that they hold, each reply is the sum of
their messages in the round before, and the signature is made from the sums of rounds 1 and 4. A run in which an honest signer
misses a round does not meet it. -/
noncomputable section
namespace Block.Witness
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {O : Type} {RO : O → Type}

/-- Each signature that the run of the session noted came from a step on the input `x`. -/
def NotedOn {τ : Types} {S : Scheme τ O RO} (w : Log S) (p : Session τ) (x : S.In) : Prop :=
  ∀ y out notes σ, .step p.i p.run y out notes ∈ w.events → .signature σ ∈ notes → y = .inr x
/-- Here `sum L x` says that all honest signers sent after the replies `L`, and that their messages sum to `x`. Each reply is the sum
of the round before, `W` is the sum of round 1, and `Z` is the sum of round 4. -/
def Chained (sum : List In → Val → Prop) (W : Fin 768 → Fp) (Z : Vec 5 Fp) : Prop := ∃ w v s z : Val,
  sum [] w ∧ W = w .W ∧ sum [.W W] v ∧ sum [.v (v .v), .W W] s ∧ sum [.sum (s .masked), .v (v .v), .W W] z ∧ Z = z .z
/-- **The signature is built from the four rounds** of the attempt that the request names. The machines are `m`, and `own` is the
part of the corrupt signers in the response. -/
def Built {S : Scheme τ O RO} (w : Log S) (into : In → S.In) (m : ℕ → Machine) (sum : ℕ → Slot → Loaded → List In → Val → Prop)
    (own : Vec 5 Fp) (p : Session τ) (r : Request τ) : Prop :=
  ∃ sid a pub W Z, r.aux = .attempt sid a ∧ NotedOn w p (into (.last pub W (Z + own))) ∧ ∀ i ∈ r.signers, ¬ w.Corrupt i →
    ∃ b ∈ (m i).loaded sid, b.hold = r.share ∧ b.task.S = r.signers ∧ ((m i).got sid false).pub a = pub ∧ Chained (sum sid a b) W Z
/-- Over the board, the sum is the one that the board shows at the place of that round. -/
def shown (B : Board rounds) (bad : ℕ → Prop) (msg : Bytes) (sid : ℕ) (a : Slot) (b : Loaded) (L : List In) (x : Val) : Prop :=
  (B.look bad (.sum (Place.at ⟨sid, b.task, (a, msg), L ++ [.loaded b.D b.dw]⟩))).1 = some x
end Block.Witness

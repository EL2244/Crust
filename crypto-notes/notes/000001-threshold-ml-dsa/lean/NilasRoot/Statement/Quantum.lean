import NilasRoot.Statement.Roots
import Common.Hops.Statement.Rules
import Common.Hops.Statement.Reduction
/-! # The composition against quantum adversaries

Each reduction answers an oracle call of the adversary by one call at the same point, reads no state for it and changes
none. So it can answer calls in superposition, and what the adversary gains from its oracle calls passes through it. The
other scheme's oracles become private random functions of the reduction. -/
noncomputable section
namespace NilasRoot
open Classical Function Common
variable {O : Oracles}

/-- The gains of the adversary bound those of both reductions, whose own calls are the other part's honest calls and the approvers' tests. -/
def Passes : Prop := ∀ (Y : Join) (β : Type) (out : β → Output Y) (pick : β → Desk Y × Y.root.σ → Y.leaf.Cert)
  (A : Y.game.Adversary β) w₀ w₁ w N, Y.Costs false w₀ w₁ w → Sends Sum.isLeft A N →
  (∀ v : Gains, v.Bounds Sum.isLeft A →
    (v.under (max · 1) ((w₁ + w) * (N + 2))).Bounds Sum.isLeft ((toRoot Y out).run A) ∧
    (v.under (max · 1) ((w₀ + w) * (N + 2))).Bounds Sum.isLeft ((toLeaf Y out pick).run A)) ∧
  ∀ v : Rules, v.Bounds Sum.isLeft A →
    (v.under (max · 1) ((w₁ + w) * (N + 2))).Bounds Sum.isLeft ((toRoot Y out).run A) ∧
    (v.under (max · 1) ((w₀ + w) * (N + 2))).Bounds Sum.isLeft ((toLeaf Y out pick).run A)
/-- Let all oracles be uniform on types of one list. Around a quantum adversary each reduction is a quantum algorithm with
the adversary's own quantum calls and layers. It answers a call by the one call that its host makes in any state, so it reads
no data in superposition. Its classical calls grow by the other part's honest calls and the approvers' tests, those of private oracles included. -/
def Reductions : Prop := ∀ (Y : Join) (β : Type) [Nonempty β] (out : β → Output Y)
  (pick : β → Desk Y × Y.root.σ → Y.leaf.Cert) w₀ w₁ w kinds, Hop.Uniform Y.all.ν kinds → Y.Costs false w₀ w₁ w true →
  (∀ s, Hop.Reduction (toRoot Y out) Sum.isLeft Sum.isLeft (toRoot Y out).run (fun _ => ()) (fun _ => True)
    (fun _ x => Prod.fst <$> (toRoot Y out).host x s) kinds 1 (w₁ + w) 1) ∧
  ∀ s, Hop.Reduction (toLeaf Y out pick) Sum.isLeft Sum.isLeft (toLeaf Y out pick).run (fun _ => ()) (fun _ => True)
    (fun _ x => Prod.fst <$> (toLeaf Y out pick).host x s) kinds 1 (w₀ + w) 1
/-- `x B v` bounds the advantage of each adversary `B` with gains `v`, as a theorem on the scheme gives it. -/
def Root.Bound (T : Root O) (x : T.logged.Adversary (T.Key × Bytes × T.Witness) → Rules → ℝ) : Prop :=
  ∀ B v, v.Bounds Sum.isLeft B → T.forge B ≤ x B v
def Leaf.Bound (L : Leaf O) (x : L.Adversary (L.Cert × L.Signed) → Rules → ℝ) : Prop :=
  ∀ B v, v.Bounds Sum.isLeft B → L.forge B ≤ x B v
/-- For an adversary with `q` quantum calls in `d` layers, `h` classical calls and `N` moves, the composition is broken with at
most the sum of the two bounds, each read with the other part's honest calls and the approvers' tests as further classical calls. -/
def Lifts : Prop := ∀ Y : Join, Y.Ok → ∀ w₀ w₁ w, Y.Costs false w₀ w₁ w → ∀ x₀ x₁, Y.root.Bound x₀ → Y.leaf.Bound x₁ →
  ∀ (A : Quantum.Attacker Y.game.I _ (Two Y.all.V Y.game.R) (Output Y × Y.leaf.Cert)) q d h N,
    A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow N →
    Y.broken A.shadow ≤
      x₀ ((toRoot Y Prod.fst).run A.shadow) ((Rules.quantum q d h).under (max · 1) ((w₁ + w) * (N + 2))) +
      x₁ ((toLeaf Y Prod.fst fun o _ => o.2).run A.shadow) ((Rules.quantum q d h).under (max · 1) ((w₀ + w) * (N + 2)))
/-- The gains of an adversary against a threshold root are those of the same adversary in the threshold game. -/
def ThresholdGains : Prop := ∀ (O : Oracles) (τ : Threshold.Types) (S : Threshold.Scheme τ O.Z O.V) (M : Threshold.Model S) C enc
  level (B : (Root.threshold M C enc level).logged.Adversary _),
  (∀ v : Gains, v.Bounds Sum.isLeft B → v.Bounds Threshold.Move.isOracle (asThreshold B)) ∧
  ∀ v : Rules, v.Bounds Sum.isLeft B → v.Bounds Threshold.Move.isOracle (asThreshold B)
end NilasRoot

import GyreHelped.Engine.Proof.Steps
import GyreHelped.Engine.Proof.Luck.Path
/-! # Armed coins

A coin of a batch is *armed* once the honest helpers have fixed its input. Every honest helper has made the echo before the coin's
opening, and from that echo on the inputs are forced: a list that every honest helper accepts is the one through their points,
and a sealed list likewise. A coin's input strikes out the coins before it, so the coin of the degree test, which follows the last
fold's coin, is armed with that coin. From then on the coin's bad set is fixed too. The bound on luck charges the armed coins of
a batch to that batch, and a call of the hash at a coin's input before the coin is armed to that call. -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Finset Function Common Polynomial

variable {p : Setup} {κ : ℕ}

/-- What the bound reads of one batch: each helper's plan at a view, if it has a process in the batch, and whether every honest
helper has made its echo on a view. -/
structure Batch (p : Setup) (κ : ℕ) where
  (plan : Fin p.M → Option (List (Input κ) → Plan κ Fq Unit))
  (echoed : List (Input κ) → Prop)

namespace Batch
variable (B : Batch p κ)

omit B in
/-- A list of polynomials of the listed degrees through an honest helper's values. -/
def Through (b : Fin p.M) (v : List (Fq × ℕ)) (ps : List Fq[X]) : Prop :=
  ps.length = v.length ∧ ∀ i < v.length,
    (ps.getD i 0).natDegree ≤ (v.getD i (0, 0)).2 ∧ (ps.getD i 0).eval (helperPt b) = (v.getD i (0, 0)).1

omit B in
/-- The input answers an honest helper's plan as the honest helpers fix it: an echo at an echo; at a list or a sealed list,
polynomials of the listed degrees through the helper's values; any coin at a coin. -/
def ForcedAt (b : Fin p.M) : Plan κ Fq Unit → Input κ → Prop
  | .echo _, .echoed => True
  | .list v _, .listed ps => Through b v ps
  | .sealed v _, .sealed ps => Through b v ps
  | .coin _ _, .coin _ => True
  | _, _ => False

/-- The input `e` after `V` answers every honest helper's plan as the honest helpers fix it. -/
def Forced (V : List (Input κ)) (e : Input κ) : Prop := ∀ b, b ∉ p.Ch → ∀ f ∈ B.plan b, ForcedAt b (f V) e

/-- The view `V` is armed for a coin of the tag `t`: it is a view on which every honest helper has made its echo, then the echo,
then forced inputs with no list or sealed list after a coin (whose values could depend on the coin); some honest helper has a
process; and every honest helper's plan stands at a coin of the tag there. -/
def Armed (V : List (Input κ)) (t : Tag) : Prop :=
  ∃ W U, V = W ++ [.echoed] ++ U ∧ B.echoed W ∧ (∀ U₀ e, U₀ ++ [e] <+: U → B.Forced (W ++ [.echoed] ++ U₀) e) ∧
    (∀ U₀ ps r, (U₀ ++ [.listed ps] <+: U ∨ U₀ ++ [.sealed ps] <+: U) → Input.coin r ∉ U₀) ∧
    (∃ b, b ∉ p.Ch ∧ (B.plan b).isSome) ∧ ∀ b, b ∉ p.Ch → ∀ f ∈ B.plan b, ∃ k, f V = .coin t k
end Batch
end GyreHelped.Engine.Luck

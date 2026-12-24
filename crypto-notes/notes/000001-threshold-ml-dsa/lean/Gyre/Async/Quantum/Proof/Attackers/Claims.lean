import Gyre.Async.Quantum.Proof.Attackers.Rules
import Gyre.Async.Quantum.Statement.Attackers
open Gyre.Async.Hashed Common Quantum
noncomputable section
namespace Gyre.Async.Quantum
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]
namespace Ideal
open Gyre.Async.Digests Gyre.Async.Rule
variable {A : Foe L} {𝒜 : Game.Adv L} {j q d h a : ℕ}
omit [Algebra Fq L] [Fintype L] in
theorem bounded (n : Counts A j q d h a) (c : A.Plays 𝒜) : Game.Bounded 𝒜 (d * (Fintype.card A.S.X * j) + h) a := fun u => by
  have := c.counts n (fun _ u => u.2) u
  refine ⟨this.1, ?_⟩
  have e : (fun x : Call₂ (V L) => !Rule.oracle x) = (· matches .old (.act _)) := funext fun x => Bool.not_not _
  exact e ▸ this.2
omit [Algebra Fq L] [Fintype L] in
theorem resists (r : HideOn) (n : Counts A j q d h a) (c : A.Plays 𝒜) : Rule.Resists 𝒜 (outer q d) (_root_.Quantum.inner h) := fun μ hμ =>
  ⟨outer_nonneg q d μ, inner_nonneg h hμ, fun u => (r.stems (n.1.weaken fun _ u => u.1) c u μ).1⟩
theorem unforgeable_of (r : HideOn) (b : Box.Unforgeable L) : Unforgeable L :=
  fun p H Ex _ 𝒜 _ _ _ _ a passes hp hB hL n c => b p H Ex 𝒜 _ a passes _ _ hp hB (bounded n c) hL (resists r n c)
end Ideal
namespace Real
open Gyre.Async.Hashed hiding Call Adv Inputs
variable {A : Foe L} {𝒜 : Hashed.Adv L} {j q d h a : ℕ}
omit [Algebra Fq L] [Fintype L] in
theorem bounded (n : Counts A j q d h a) (c : A.Plays 𝒜) :
    Hashed.Bounded 𝒜 (d * (Fintype.card A.S.X * j) + h) a := fun u => by
  have := c.counts n (fun _ u => u.1.2) u
  refine ⟨this.1, ?_⟩
  have e : (fun x : Hashed.Call (V L) => !oracle x) = (· matches .act ..) := funext fun x => Bool.not_not _
  exact e ▸ this.2
theorem unforgeable_of (r : HideOn) (l : HashChainLooks) (t : Hashed.Unforgeable L) : Unforgeable L :=
  fun p H Ex _ 𝒜 _ q d h a passes hp hL n c => by
    have hq : (0 : ℝ) < 6 * (Common.q : ℝ) ^ 16 := by
      have : (0 : ℝ) < Common.q := by norm_num [Common.q]
      positivity
    refine (t p H Ex 𝒜 _ a passes _ _ _ hp (bounded n c) hL ⟨outer_nonneg _ _ _, inner_nonneg _ (by positivity),
      le_min (link_nonneg ..) (link_nonneg ..), fun u => ⟨(r.stems (n.1.weaken fun _ u => u.1.1) c u _).1,
        l.at (n.1.weaken fun _ u => u.2) c u _ _ _ (by positivity) fun i _ => ?_⟩⟩).1
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hq.le
    split <;> norm_num
end Real
end Gyre.Async.Quantum

import Ml87.Nilas.Statement.BoundU
import Ml87.Nilas.Proof.Steps.Guesses
import Ml87.ShortLived.Proof.ManyPlan
-- A copy of `Nilas.Proof.UPlan` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The plan of Theorem B with `U` on MLWE-G alone

`Nilas.Steps`, with twins excluded, and `Groups` lead to the late box and a win of one group `g`. Let `G g s` be the chance of the layer's verdict
when the group's runs from number `s` on are ideal, and `P s` its sum over the groups.
A. `Starts`: the box's game for `g` is at most `G g U`, where no run is a target.
B. `Merges`: the games in which Offer `u` makes a run of their group add up to one game, which takes the group from that Offer;
   in the others run `u` is no target, so `P (u + 1)` and `P u` share that part.
C. `Defers`: run `u` draws its secrets when they are shown.
D. `Hands`: run `u` is played by the real signer `u`.
E. `Many.Plan.StepT`: signer `u` turns ideal.
F. `Closes`: with all runs of the group ideal, the verdict gives a win in `ShortLived.Many` or a clash, which
   `Many.Plan.EndsClash` bounds.
G. `Counts` and `Passes`: the calls of the layer. -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
variable (P : Params) (I : SigScheme Bytes fun _ => Out) (U : ℕ) (W : Widths)

/-- The chance of the layer's verdict when the signers before `s` are real and the others ideal. -/
def worth (n : ℕ) (J : Set (Handle P U)) (grp : Option (ℕ × ℕ)) (pick start s : ℕ) (𝒜 : Adversary P I) : ℝ :=
  Pr (Many.Plan.hybT (signer P) W U s ((layer P I U n J grp pick start).run 𝒜))
/-- The handles of run `u`. -/
abbrev ofRun (u : ℕ) : Set (Handle P U) := {h | h.1.val = u}

variable {P I} in
/-- The verdict for a win by a run of group `g`, with no twins. -/
def afterGroup (g : ℕ × ℕ) (y : (Output I × Held P I) × Prop × Vouch × List (Vec 8 (ZMod 16)) × Prop) : Prop :=
  y.2.1 ∧ y.1.1.sigs.Nodup ∧ y.2.2.2.2 ∧ y.2.2.2.1.Nodup ∧ y.1.2.2.next ≤ U ∧ ¬ Twins y.1.2.2 ∧
    Winner y.1.1 y.1.2.2 y.2.2.1 g.1 ∧ shown y.1.1 (some g) = y.1.1.sigs ∧ ∃ ℓ ∈ Finset.range U, ∃ r, y.1.2.2.runs ℓ = some r ∧ r.p = g.1 ∧ rank r.L r.i = g.2 ∧
      r.vouch y.1.2.1.1 = some y.2.2.1
/-- The box's caller whose verdict is such a win. -/
def groupCaller (n : ℕ) (g : ℕ × ℕ) (𝒜 : Adversary P I) : Caller (BoxReply P U) := fun _ =>
  (fun y => decide (afterGroup U g y)) <$> aside Point.law ((Plan.first P I n).via (routeOwn P I U) >>= fun y =>
    (𝒜 y.1).serve (boxHost P I U) y.2 >>= fun r => (before r.1 r.2).via (routeOwn P I U))

def Starts : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (U : ℕ) (W : Widths) (n : ℕ) (𝒜 : Adversary P I),
  ∀ g ∈ groups n, (lateBox P U ∅).chance (groupCaller P I U n g 𝒜) ≤ worth P I U W n ∅ (some g) U U U 𝒜
def Merges : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (U : ℕ) (W : Widths) (n : ℕ) (𝒜 : Adversary P I),
  ∀ u < U, ∃ rest : ℝ, 0 ≤ rest ∧
    ∑ g ∈ groups n, worth P I U W n ∅ (some g) (u + 1) (u + 1) (u + 1) 𝒜 ≤
      worth P I U W n ∅ none u (u + 1) (u + 1) 𝒜 + rest ∧
    worth P I U W n ∅ none u u u 𝒜 + rest ≤ ∑ g ∈ groups n, worth P I U W n ∅ (some g) u u u 𝒜
def Defers : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (U : ℕ) (W : Widths) (n : ℕ) (𝒜 : Adversary P I),
  ∀ u < U, worth P I U W n ∅ none u (u + 1) (u + 1) 𝒜 ≤ worth P I U W n (ofRun P U u) none u (u + 1) (u + 1) 𝒜
def Hands : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (U : ℕ) (W : Widths) (n : ℕ) (𝒜 : Adversary P I),
  ∀ u < U, worth P I U W n (ofRun P U u) none u (u + 1) (u + 1) 𝒜 ≤ worth P I U W n ∅ none u u (u + 1) 𝒜
def Closes : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (U : ℕ) (W : Widths) (n : ℕ) (𝒜 : Adversary P I) (g : ℕ × ℕ),
  worth P I U W n ∅ (some g) 0 0 0 𝒜 ≤ Pr (Many.Plan.endGame (signer P) W U (toCoreU P I U n (some g) 0 𝒜).out)
def Counts : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n q qS U w qI : ℕ) (𝒜 : Adversary P I),
  Bounded I qI → Counted P I 𝒜 q qS U w → ∀ grp u a,
  (toCoreU P I U n grp u 𝒜 a).Calls Many.Move.isHash (calls P n q qS w qI) ∧
  Leaves (fun r => r.2.2.2.length ≤ w) (toCoreU P I U n grp u 𝒜 a)
def Passes : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n qS U w qI : ℕ) (𝒜 : Adversary P I) (v : Rules),
  Given P I qS U w qI 𝒜 → v.Bounds Move.isOracle 𝒜 → ∀ grp u,
  (v.under (fun k => max k 2) (own P n qS w qI)).Bounds Many.Move.isHash (toCoreU P I U n grp u 𝒜) ∧
  (v.under (fun k => max k 2) (own P n qS w qI)).Bounds Many.Move.isHash (toCoreU P I U n grp u 𝒜).out
end Nilas.U

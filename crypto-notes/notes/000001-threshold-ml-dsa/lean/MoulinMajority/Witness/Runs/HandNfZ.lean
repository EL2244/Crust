import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.PostPut
import MoulinMajority.Witness.Runs.Pass
open Moulin.Engine
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G) (P : Plan)

theorem nth_zero' {α : Type} [Zero α] {n : ℕ} : (nth (0 : Fin n → α) : ℕ → α) = 0 := by
  funext i; simp [nth]

theorem curve_zeroK (i : Party G) (o : PartyState G) (ho : o.streams = fun _ => (0, 0)) (b : Bool) (x : ℕ) : o.curve t i b x = 0 := by
  simp [PartyState.curve, ho, through, nth_zero']

theorem entry_zeroK (i j : Party G) (o : PartyState G) (ho : o.streams = fun _ => (0, 0)) (b : Bool) : P.entry t i o b j = 0 := by
  unfold Plan.entry
  split_ifs
  · rw [curve_zeroK t i o ho]; funext n; simp [ho, nth_zero', cut]
  · rfl

theorem outputs_zero (b : Bool) (s : List (Party G)) : P.outputs t b s (fun _ => 0) = 0 := by
  funext n; simp [Plan.outputs, cut]

theorem points_zeroK (i : Party G) (o : PartyState G) (ho : o.streams = fun _ => (0, 0)) (hh : ∀ b j, o.received b j = 0) (b : Bool) :
    P.points t i o b = 0 := by
  unfold Plan.points
  split_ifs
  · have : (fun j => if j = i then o.curve t i b (G.point i) else if t.Unseeded b j i then o.received b j - nth ((o.streams j).2 (.deal b))
        else nth ((o.streams j).2 (.point b))) = fun _ => (0 : Vals) := by
      funext j; split_ifs <;> simp [curve_zeroK t i o ho, hh, ho, nth_zero']
    rw [this]; exact outputs_zero t P b _
  · rfl

theorem padOver_zeroK (i : Party G) (s : Finset (Party G)) (u : Use) : padOver i s (fun _ => ((0 : PairStreams), (0 : PairStreams))) u = 0 := by
  simp [padOver, nth_zero']

theorem own'_keys_zero (δ : Row → ℕ → Pair) (j : Party G) : (own' t (fun _ _ => 0) δ j).streams = fun _ => (0, 0) := rfl

theorem own'_handed_zero (δ : Row → ℕ → Pair) (j : Party G) (b : Bool) (i : Party G) :
    (own' t (fun _ _ => 0) δ j).received b i = 0 :=
  entry_zeroK t t.plan i j _ rfl b
end MoulinMajority.Witness

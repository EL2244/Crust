import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.CircuitPure
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable [X : MoulinMajority.Rust.Ext]

def halved (ls : List ℕ) : List ℕ := ls.map fun l => (l + 1) / 2
def roundsSize : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | j + 1, ls => (ls.map joinCount).sum + roundsSize j (halved ls)
def roundsRoom : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | j + 1, ls => 4 * (ls.map joinCount).sum + (ls.map (· / 2)).sum + roundsRoom j (halved ls)

omit X in
theorem clog_halve (l : ℕ) : Nat.clog 2 ((l + 1) / 2) = Nat.clog 2 l - 1 := by
  rcases Nat.lt_or_ge 1 l with h | h
  · rw [Nat.clog_of_two_le (by norm_num) h]; simp
  · rw [Nat.clog_of_right_le_one h, Nat.clog_of_right_le_one (by omega)]

omit X in
theorem foldl_max_pred : ∀ (l : List ℕ) (acc : ℕ), (l.map (· - 1)).foldl max (acc - 1) = l.foldl max acc - 1
  | [], _ => rfl
  | b :: l, acc => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, show max (acc - 1) (b - 1) = max acc b - 1 by omega]
    exact foldl_max_pred l _

omit X in
theorem roundsLeft_halved {L L' : List (List (ℕ × ℕ))} (h : L'.map (·.length) = halved (L.map (·.length))) :
    roundsLeft L' = roundsLeft L - 1 := by
  have e (M : List (List (ℕ × ℕ))) : roundsLeft M = ((M.map (·.length)).map (Nat.clog 2)).foldl max 0 := by
    simp [roundsLeft, List.map_map, Function.comp_def]
  rw [e, e, h, halved, List.map_map]
  have : (Nat.clog 2 ∘ fun l => (l + 1) / 2) = fun l => Nat.clog 2 l - 1 := funext clog_halve
  rw [this]
  have h2 := foldl_max_pred ((L.map (·.length)).map (Nat.clog 2)) 0
  rw [Nat.zero_sub] at h2
  rw [← h2]
  simp only [List.map_map]
  rfl

end Refine.MoulinMajorityFull.Key

import Graupel.Keygen.Links.Witness.CorruptSpec
import Graupel.Keygen.Links.Proof.Tidy
import Graupel.Keygen.Whole.Witness.RelayRates
/-! # The calls of the relay that plays the corrupt parties -/
noncomputable section
namespace Graupel.Keygen.Links.Corrupt
open Classical Finset Function Common Common.Threshold Whole Counts
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_ite costs_sum costs_via costs_serve costs_of_calls)
open Whole.Relay.Rates (cost take_calls)
open _root_.Graupel.Keygen.Links.Control
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {E : Evaluator} {F : Primitives E} {a b m n : ℕ} {β : Type}

/-- The weights a for oracles and b for G, below the key store and above it. -/
def paying (a b : ℕ) : Public ⊕ Λ.Secret Λ.Name Λ.Hist → ℕ | .inl (.inl _) => a | .inl (.inr _) => b | .inr _ => 0
def owed (a b : ℕ) : Rates := ⟨a, 0, 0, 0, 0, 0, 0, b, 0, b⟩
theorem weighs_store (x) (w : Ring Λ) : Weighs (paying a b) (below Λ N C x w) ((owed a b).weight x) := by
  have stream (i j y) : Weighs (paying a b) (w.stream C i j y) 0 := costs_ite (fun _ => trivial) ⟨le_rfl, fun _ => trivial⟩
  have zero (i ι h) : Weighs (paying a b) (w.zeroShare N C i ι h) 0 := costs_map (weighs_among (n := 0) fun _ _ => costs_map (stream ..))
  rcases x with z | x
  · exact ⟨le_rfl, fun _ => trivial⟩
  cases x with
  | link | reveal => trivial
  | pad => exact costs_map (zero ..)
  | masks | errors | coinKey | G => exact ⟨le_rfl, fun _ => trivial⟩
  | vow =>
    simp only [below, Ring.answer]; split
    · trivial
    · exact costs_le (m := b) (zero ..) (fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) (zero_add b).le
  | _ => exact costs_map (stream ..)
variable (C) in
/-- An order to a corrupt party costs one step of its code. -/
def outer (a b m : ℕ) : Call Λ T N F ⊕ Names → ℕ
  | .inl (.inr (.inr (.inr (i, _)))) => if i ∈ C then 3 * a + 129 * b else m
  | x => rate a b m x
theorem weighs_playing (x u) : Weighs (rate a b m) (playing Λ T N C F x u) (outer C a b m x) := by
  rcases x with (x | z | x | ⟨i, o⟩) | σ
  case inl.inr.inr.inr =>
    rw [playing, outer]
    split_ifs
    · refine costs_map (costs_via (w := paying a b) (fun z => ?_)
        (costs_serve weighs_store (((owed a b).rated ..).step (k := b) (by simp [Rates.Fits, owed]; omega) o) _))
      rcases z with ((z | z) | z) | z | z <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial
    · exact ⟨le_rfl, fun _ => trivial⟩
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem weighs_joining {p : Player Λ T N F β} (h : Weighs (outer C a b m) p n) : Weighs (rate a b m) (joining Λ T N C F p) n :=
  costs_map (costs_serve weighs_playing h _)
theorem weighs_relay : Weighs (outer C a b m) (Control.relay Λ T N F) (#C * (30 * a + 1290 * b) + 1281 * m) := by
  have round (f : Party → Order Λ) : Weighs (outer C a b m) (each 128 fun i => order Λ T N F i (f i)) (#C * (3 * a + 129 * b) + 128 * m) := by
    refine (costs_sum (b := fun i => (if i ∈ C then 3 * a + 129 * b else 0) + m) fun i => ?_).mono (le_of_eq ?_)
    · refine ⟨?_, fun _ => trivial⟩
      rw [outer]; split_ifs <;> omega
    · simp [sum_add_distrib]
  have rounds (l : List ℕ) (y) : Weighs (outer C a b m) (l.foldlM (fun y ι => common Λ T N F (sums ι) y) y)
      (l.length * (#C * (3 * a + 129 * b) + 128 * m)) := by
    induction l generalizing y with
    | nil => trivial
    | cons ι l ih => exact costs_le (costs_map (round _)) ih (by rw [List.length_cons, add_mul, one_mul, add_comm])
  exact costs_le (n := m) ⟨le_rfl, fun _ => trivial⟩ (fun _ => costs_add (round _) fun _ => rounds _ _) (by rw [List.length_range']; nlinarith)
/-- The calls of oracles that the replies from round 23 + k on need. -/
def left (k : ℕ) : ℕ := if k < 1 then 6 else if k ≤ 2 then 3 else if k ≤ 4 then 2 else if k ≤ 6 then 1 else 0
theorem weighs_view (l : List Part) : Weighs (outer C a b m) (viewOf Λ T N F l) (a * left 0) := by
  unfold viewOf
  generalize View.start = v, 0 = k
  induction l generalizing v k with
  | nil => trivial
  | cons p l ih =>
    refine costs_le (costs_via (w := fun _ => a) (fun z => ?_) (costs_of_calls (take_calls ..).law fun _ => (mul_one a).ge)) (fun v => ih v (k + 1)) ?_
    · rcases z with z | z <;> exact ⟨le_rfl, fun _ => trivial⟩
    · rw [← mul_add]
      refine Nat.mul_le_mul_left a ?_
      unfold cost left
      dsimp only
      split_ifs <;> omega
theorem weighs_forging (msg) : Weighs (outer C a b m) (Control.forging Λ T N F msg ()) (#C * (30 * a + 1290 * b) + 1281 * m + (a * left 0 + a * 4)) := by
  refine costs_add weighs_relay fun _ => costs_add (weighs_view _) fun _ => ?_
  have ask (z) : Weighs (outer C a b m) (call (.inl (.inl (.oracle z))) : Player Λ T N F _) a := ⟨le_rfl, fun _ => trivial⟩
  exact costs_le (ask _) (fun _ => costs_add (ask _) fun _ => costs_add (ask _) fun _ => costs_add (m := 0) (ask _) fun _ => trivial) (by omega)
theorem counted {A : Adversary Λ T N C (fun _ => True) F} {k : ℕ}
    (h : ∀ a b m, Weighs (rate a b m) (A ()) (#C * (30 * a + 1290 * b) + 1281 * m + a * k)) : Counted A (30 * #C + k) (1290 * #C) 1281 := by
  refine ⟨((h 1 0 0).mono (by omega)).calls fun x => ?_, ((h 0 1 0).mono (by omega)).calls fun x => ?_, ((h 0 0 1).mono (by omega)).calls fun x => ?_⟩
  all_goals rcases x with (x | z | x | x) | σ <;> (try cases x) <;> exact le_rfl
end Graupel.Keygen.Links.Corrupt

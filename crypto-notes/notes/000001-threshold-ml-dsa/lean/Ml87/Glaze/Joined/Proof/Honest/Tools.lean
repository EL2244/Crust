import Ml87.Glaze.Centred.Game.Proof.Honest.Tools
import Ml87.Glaze.Centred.Game.Proof.Honest.Trim
import Ml87.Glaze.Joined.Statement.Honest
-- A copy of `Glaze.Joined.Proof.Honest.Tools` at the constants of ML-DSA-87.
/-! # The honest run of the joined form: picks, trees and loops over members for a fixed table -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Glaze.Game.Run
open Finset hiding image
variable {β δ : Type} (H : Bytes → Out)

/-- The pick, for a fixed hash. -/
def pickAt (R : Rules) (k : Public) (mu : Bytes) (x : Pad 11) : Option Pick :=
  let y j := H (mu ++ w1Encode (R.high k x j)); let c j := sampleInBall (H (List.ofFn (seedOf (y j))))
  (R.pick k x c).map fun j => ⟨R.offset k x, R.high k x j, seedOf (y j), c j, R.cost k x j (c j)⟩
variable {H}
/-- A pick is admissible, and its challenge is that of its seed. -/
theorem fit_of_pick {R k mu x p} (h : pickAt H R k mu x = some p) : Fit p.c ∧ p.c = sampleInBall (H (List.ofFn p.seed)) := by
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  dsimp only
  refine ⟨?_, Eq.refl _⟩
  simp only [Rules.pick] at hj
  split_ifs at hj
  exacts [of_decide_eq_true (List.mem_filter.1 (List.mem_of_mem_head? hj)).2, of_decide_eq_true (List.mem_filter.1 (List.argmin_mem hj)).2]
/-- The tree over `x`, for a fixed function on pairs. -/
def grown (E : δ → δ → δ) : ℕ → (ℕ → δ) → HashTree δ
  | 0, x => .leaf (x 0)
  | d + 1, x => .fork (E (grown E d x).top (grown E d fun p => x (2 ^ d + p)).top) (grown E d x) (grown E d fun p => x (2 ^ d + p))
variable {M : Type → Type 1} [Monad M] {D : ∀ {α : Type}, M α → α → Prop} (r : Reads M D)
include r
theorem reads_members {Γ : Setting} {S : Finset (Party Γ.ρ)} {d : β} {f : Party Γ.ρ → M β} {v : Party Γ.ρ → β} (h : ∀ i ∈ S, D (f i) (v i)) :
    D (forMembers S d f) fun i => if i ∈ S then v i else d := r.each fun i => by
  split_ifs with e; exacts [h i e, r.pure _]
theorem reads_steered {hash : Bytes → M Out} (h : ∀ x, D (hash x) (H x)) (R : Rules) (k : Public) (mu : Bytes) (x : Pad 11) :
    D (steered R hash k mu x) (pickAt H R k mu x) :=
  r.bind (r.each fun _ => h _) (r.bind (r.each fun _ => r.map _ (h _)) (r.pure _))
variable {node : δ → δ → M δ} {E : δ → δ → δ} (h : ∀ l r, D (node l r) (E l r))
include h
theorem reads_grow (d : ℕ) (x : ℕ → δ) : D (HashTree.grow node d x) (grown E d x) := by
  induction d generalizing x with
  | zero => exact r.pure _
  | succ d ih => exact r.bind (ih _) (r.bind (ih _) (r.bind (h ..) (r.pure _)))
/-- The path of a leaf leads to the top. -/
theorem reads_climb (d : ℕ) (x : ℕ → δ) {p : ℕ} (hp : p < 2 ^ d) :
    D (HashTree.climb node d p (x p) ((grown E d x).path d p)) (some (grown E d x).top) := by
  induction d generalizing x p with
  | zero => obtain rfl : p = 0 := by omega
            exact r.pure _
  | succ d ih =>
    rw [grown, HashTree.path]
    by_cases lt : p < 2 ^ d
    · rw [if_pos lt, HashTree.climb, if_pos lt]
      exact r.bind (ih x lt) (r.map _ (by rw [if_pos lt]; exact h ..))
    · have := ih (fun i => x (2 ^ d + i)) (p := p - 2 ^ d) (by omega)
      rw [show 2 ^ d + (p - 2 ^ d) = p by omega] at this
      rw [if_neg lt, HashTree.climb, if_neg lt]
      refine r.bind this ?_
      rw [Option.elim_some, if_neg lt]
      exact r.map _ (h ..)

end Glaze.Game.Joined.Run

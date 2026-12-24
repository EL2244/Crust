import GyreHelped.Engine.Statement.Claims
import GyreHelped.Engine.Proof.Bare.Path
import GyreHelped.Engine.Proof.Bare.Core
import GyreHelped.Proof.Layer.Closed
/-! # The engine's bound, joined

The engine's claim `Realizes` bounds its game by the bare layer under the simulator, summed over the runs that count, plus luck;
`Bare.Reduces` takes each bare game to the signing layer against `toLayer` at a cost of `Q_G/|F|`; and the signing layer's own
bound finishes each run at another `Q_G/|F|`. The corrupt holders `Cs` lie in `Cs'`, which has at most `T - 1` members. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common

/-- The first `n` members outside a set are at most `n`. -/
theorem card_firstOut_le {m : ℕ} (X : Finset (Fin m)) (n : ℕ) : #(firstOut X n) ≤ n := by
  let rank (j : Fin m) : ℕ := #{i | i ∉ X ∧ i < j}
  have hmono : ∀ j ∈ firstOut X n, ∀ j' ∈ firstOut X n, j < j' → rank j < rank j' := by
    intro j hj j' _ hjj'
    have hjX : j ∉ X := (Finset.mem_filter.1 hj).2.1
    refine Finset.card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi.1, hi.2.trans hjj'⟩
    · have : j ∈ ({i | i ∉ X ∧ i < j'} : Finset (Fin m)) := by simp [hjX, hjj']
      have := hsub this
      simp at this
  have hinj : Set.InjOn rank (firstOut X n) := by
    intro j hj j' hj' e
    rcases lt_trichotomy j j' with h | h | h
    · exact absurd e (hmono j hj j' hj' h).ne
    · exact h
    · exact absurd e.symm (hmono j' hj' j hj h).ne
  calc #(firstOut X n) ≤ #(range n) := Finset.card_le_card_of_injOn rank (fun j hj => by
        simp only [coe_range, Set.mem_Iio]; exact (Finset.mem_filter.1 hj).2.2) hinj
    _ = n := card_range n

/-- `Cs'` holds `Cs` and has fewer than `T` members. -/
theorem Cs'_spec (p : Setup) (hp : p.Ok) : p.Cs ⊆ p.Cs' ∧ #p.Cs' < p.T := by
  obtain ⟨-, hT, -, -, -, hCs, -⟩ := hp
  refine ⟨subset_union_left, ?_⟩
  have := card_union_le p.Cs (firstOut p.Cs (p.T - 1 - #p.Cs))
  have := card_firstOut_le p.Cs (p.T - 1 - #p.Cs)
  unfold Setup.Cs'
  omega

/-- **Unforgeability of the engine**, joined from `Realizes`, `Bare.Reduces` and the signing layer's bound. -/
theorem unforgeable_of (h7 : Realizes) (h6 : Bare.Reduces) : Unforgeable := by
  intro p lock sl H expandA 𝒜 R n Qc QG Qb Rk L hp hsl hB hL6
  obtain ⟨hr, hbnd⟩ := h7 p lock sl H expandA 𝒜 R n Qc QG Qb Rk hp hsl hB
  obtain ⟨hsub, hcard⟩ := Cs'_spec p hp
  have hN : p.N < q := by obtain ⟨-, -, -, h, -⟩ := hp; simp only [q]; omega
  refine hr.trans (add_le_add (Finset.sum_le_sum fun g _ => ?_) le_rfl)
  have h6g := h6 H expandA (Name p) lock p.N p.T n QG p.Cs p.Cs' (toBare H expandA sl g n 𝒜) (hbnd g) hN hsub hcard
  have hLg := Layer.unforgeable H expandA lock p.N p.T n QG L (Bare.toLayer H expandA lock p.Cs (toBare H expandA sl g n 𝒜))
    (Bare.bounded H expandA (Name p) lock p.N n QG p.Cs _ (hbnd g)) hN hL6
  refine h6g.trans ((add_le_add hLg le_rfl).trans (le_of_eq ?_))
  ring

/-- **The same onto ML-DSA-65's own MLWE** (rung 2). -/
theorem unforgeable65_of (h7 : Realizes) (h6 : Bare.Reduces) : Unforgeable65 := by
  intro p lock sl H expandA 𝒜 R n Qc QG Qb Rk L hp hsl hB hL6
  obtain ⟨hr, hbnd⟩ := h7 p lock sl H expandA 𝒜 R n Qc QG Qb Rk hp hsl hB
  obtain ⟨hsub, hcard⟩ := Cs'_spec p hp
  have hN : p.N < q := by obtain ⟨-, -, -, h, -⟩ := hp; simp only [q]; omega
  refine hr.trans (add_le_add (Finset.sum_le_sum fun g _ => ?_) le_rfl)
  have h6g := h6 H expandA (Name p) lock p.N p.T n QG p.Cs p.Cs' (toBare H expandA sl g n 𝒜) (hbnd g) hN hsub hcard
  have hLg := Layer.unforgeable65 H expandA lock p.N p.T n QG L
    (Bare.toLayer H expandA lock p.Cs (toBare H expandA sl g n 𝒜))
    (Bare.bounded H expandA (Name p) lock p.N n QG p.Cs _ (hbnd g)) hN hL6
  refine h6g.trans ((add_le_add hLg le_rfl).trans (le_of_eq ?_))
  ring

/-- **Unforgeability of the engine** from `Realizes` alone, with `Bare.Reduces` proved. -/
theorem unforgeable_of_realizes (h7 : Realizes) : Unforgeable := unforgeable_of h7 Bare.reduces
/-- **The same onto ML-DSA-65's own MLWE**, from `Realizes` alone. -/
theorem unforgeable65_of_realizes (h7 : Realizes) : Unforgeable65 := unforgeable65_of h7 Bare.reduces
end GyreHelped.Engine

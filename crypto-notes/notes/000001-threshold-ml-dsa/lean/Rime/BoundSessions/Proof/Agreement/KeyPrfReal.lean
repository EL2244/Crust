import Rime.BoundSessions.Proof.Agreement.KeyPrfNine
import Rime.BoundSessions.Proof.KeyGeneration.PrfReal
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box' HiddenKey)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Caller Low W)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Kem
export Rime.Keygen.Kem (Cpl Cpl.same comp_closed fixed_via on_mix)
end Rime.BoundSessions.Agreement.Keygen.Kem
namespace Rime.BoundSessions.Agreement.Keygen.Kem
export Rime.BoundSessions.Keygen.Kem (Whole byTable count_below fixed_table)
end Rime.BoundSessions.Agreement.Keygen.Kem
namespace Rime.BoundSessions.Agreement.Keygen.Prf
export Rime.Keygen.Prf (Valid keyLaw prfs_true tries_valid)
end Rime.BoundSessions.Agreement.Keygen.Prf
namespace Rime.BoundSessions.Agreement.Keygen.Prf
export Rime.BoundSessions.Keygen.Prf (keyMix keys_mix real_step serve_keyed side_keyed valid_steps withKeys withTries_ne)
end Rime.BoundSessions.Agreement.Keygen.Prf
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Prf
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Agreement.Keygen.Kem
variable {G : Setting} {T : Signer G} {α β Z : Type} (C' : PieceSet G) (ld : Party G)
variable (g : Whole T) (K : HiddenKey G → Key)
attribute [local irreducible] gaussianSample
theorem spare_le [Fintype (HiddenKey G)] (n : ∀ x, Countable (T.A x)) (c : Event) (B : Caller T) :
    (spare C' ld c).chance B ≤ (prfs (HiddenKey G) G.W.prf true).chance ((toPrf T c C' ld).run B) := by
  have := count_below n
  rw [prfs_true, comp_closed, spare, on_mix _ _ (keys_mix ld)]
  have fx {α : Type} (g : Whole T) (K) (p : Low T α) : fixed g (p.via fun z => keyMix ld K z <$> call z) = fixed (withKeys ld g K) p :=
    fixed_via g _ (fun _ => rfl) p
  refine on_le _ (fun _ s t => s = t ∧ Valid s.1) (fun g F F' u => ?_) (fun g x s t F F' r u => ?_) (fun g a s t r => ?_) B
  · refine Cpl.same (keyLaw (HiddenKey G)) (fun K => Cpl.same (unif (Key × Dig × Mat)) fun x =>
      .pure (Rel := fun a b : Unit × Box' T × (HiddenKey G → Key) => a = b ∧ Valid a.2.1) ⟨by rfl, fun _ _ e => by cases e⟩) F F' ?_
    rintro a _ ⟨rfl, e⟩; exact u _ _ _ ⟨rfl, e⟩
  · obtain ⟨rfl, v⟩ := r
    simp only [Law.nest, toPrf, serve_keyed, fixed_map, fx, avg_map]
    erw [fixed_map, fixed_map]
    rw [← real_step C' ld g s.2 v, avg_map, avg_map]
    refine avg_le_avg fun a e => u _ _ _ ⟨rfl, ?_⟩
    refine Lifted.leaves_fixed _ (P := fun r => Valid r.2) ?_ a e
    by_cases n : x = .tries
    · subst n; exact tries_valid ld v _
    · rw [withTries_ne _ _ _ n]; exact valid_steps C' ld 9 v x
  · obtain ⟨rfl, -⟩ := r
    simp only [toPrf, serve_keyed, side_keyed, fx]
    erw [bind_map_left]
    change _ ≤ fixed g (boxLast c a s.1 >>= pure) true
    rw [bind_pure, ← fixed_table, ← fixed_table g, last_via (ρ := byTable (withKeys ld g s.2)) (ρ' := byTable g) fun _ => rfl]
end Rime.BoundSessions.Agreement.Keygen.Prf

import Graupel.Moves.Quantum.Witness.All
import Graupel.Moves.Quantum.Witness.Sealed
/-! # With a call in superposition: the limit of the raider after one move -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control
open Common Graupel.Reshare.Moves.Control
set_option exponentiation.threshold 300 in
attribute [local irreducible] Steady.limit raider probing advSlots advCollision Adaptive.After.Dealt.table Adaptive.After.Ideal.table in
theorem below' : Below := by
  constructor <;> intro E L kem σ F c d P₀ r P msg j rel hash none' later line spread even
  · exact calm_le ((mute.1 ..).2 ..).2 (collision_probing ..) hash none' later line le_rfl le_rfl le_rfl le_rfl le_rfl fun back =>
      (sealed _ _ _ _ _ _ _ _ _ _ _ _ j _ back (by positivity) spread even).2.trans (by norm_num)
  · exact calm_le ((mute.2 ..).2 ..).2 (collision_probing ..) hash none' later line le_rfl le_rfl le_rfl le_rfl le_rfl fun back =>
      (sealed _ _ _ _ _ _ _ _ _ _ _ _ j _ back (by positivity) spread even).2.trans (by norm_num)
theorem rated : Rated := by
  let kem : Kem := ⟨Bool, Unit, Key, unif _, fun _ c => (c, c), fun _ c => c, fun _ => []⟩
  have spread : kem.Spread (1 / 2 ^ 256) := fun _ _ c => by
    refine (@Paths.odds_sample _ (unif Key) (· = c) fun _ => Classical.propDecidable _).trans_le ?_
    rw [mean_ind_eq, Paths.unif_key]; simp
  refine ⟨kem, { Sd := Bool × Unit, gen := id, law := (PMF.map_id _).symm }, fun _ _ _ => rfl, ?_, spread,
    evenly kem id _ (fun _ _ => rfl) Function.bijective_id spread, fun _ _ => ⟨⟨kinds, fun _ _ => Classical.arbitrary _⟩, rfl⟩⟩
  refine (congrArg ENNReal.toReal (Adaptive.Control.fixed_false _ ?_)).le
  exact fun _ _ => decide_eq_false (· rfl)
theorem after_move : Moved := ⟨sealed, evenly, below', rated⟩
end Graupel.Reshare.Moves.Steady.Control

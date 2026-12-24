import Graupel.Adaptive.Keys.Proof.BoxGate
import Graupel.Adaptive.Keys.Proof.Clear
import Graupel.Adaptive.Keys.Proof.Counts
import Graupel.Adaptive.Keys.Proof.Gates
import Graupel.Adaptive.Keys.Proof.HopKeys
import Graupel.Adaptive.Keys.Proof.HopPads
import Graupel.Adaptive.Keys.Proof.HopSeals
import Graupel.Adaptive.Keys.Proof.Imitated
import Graupel.Adaptive.Keys.Proof.JoinTop
import Graupel.Adaptive.Keys.Proof.Lift
import Graupel.Adaptive.Keys.Proof.MirrorStepTop
import Graupel.Adaptive.Keys.Proof.Outer
import Graupel.Adaptive.Keys.Proof.Ranged
import Graupel.Adaptive.Keys.Proof.RowsDealt
import Graupel.Adaptive.Keys.Proof.RowsIdeal
import Graupel.Adaptive.Keys.Proof.SignChain
import Graupel.Adaptive.Keys.Proof.SignEnds
import Graupel.Adaptive.Keys.Proof.SignLate
import Graupel.Adaptive.Keys.Proof.SignLock
import Graupel.Adaptive.Keys.Proof.Standard
import Graupel.Adaptive.Keys.Proof.SumAll
import Graupel.Adaptive.Keys.Proof.Waits
/-! # After influenced keys: all hops, joined -/
namespace Graupel.Adaptive.After
open Common
attribute [local irreducible] Mirrors Gates Chain Rows Ends Hop12 Hop8 Hop9 Hop10 Right Bounded limit forge forgeBy Dealt.table Ideal.table
  Mirror.Outer Mirror.Simulated Gate.Bound Law.Calls Leaves Proof.Whole.Costs
theorem hops : Hops := ⟨Mirror.mirrors_of Mirror.outer Mirror.simulated Mirror.lifted, answered_le, cleared, fronted, imitated, paid, hinted,
  keyed_le, gates_of Gate.bound, seals_le, waits_le, tosses_le, padding, joins_le, ranged, smudged⟩
theorem bounds {S : Source} {D : Drift S} {table Correct} (pos : ∀ rel B, 0 ≤ table rel B) (rows : Rows D table) (ends : Ends D)
    (right : ∀ E ε, Correct E ε → Right S E ε) : Bounds D table Correct :=
  have h := joined hops S D table pos (chained hop12 hop8 hop9 hop10 S D table rows ends)
  fun E F T N A ε q M t l l' e ok => h E F T N A ε q M t l l' e (right E ε ok)
theorem altered : Altered := by unfold Altered; exact bounds dealt_nonneg rows_dealt ends_dealt premises.1
theorem afterIdeal : AfterIdeal := by unfold AfterIdeal; exact bounds ideal_nonneg rows_drawn ends_drawn premises.2
theorem costs : Costs := fun _ _ _ _ rel => ⟨asks_dealt rel, asks_ideal rel, fun _ D _ _ _ t l l' b =>
  ⟨asks_blocks rel D _, asks_lock D rel _, fun x =>
    Law.calls_mono (asks_forger D rel _ (central_costs fronted imitated paid t l l' b 1 0 35) x) (by rw [Nat.max_zero]; omega)⟩⟩
end Graupel.Adaptive.After

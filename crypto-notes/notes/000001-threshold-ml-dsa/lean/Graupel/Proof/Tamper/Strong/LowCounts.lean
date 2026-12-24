import Graupel.Proof.Strong.Release.Solvers
import Graupel.Proof.Tamper.SignCounts
import Graupel.Proof.Tamper.Strong.Plan
open Common.Hop Graupel.Proof
/-! # Graupel after a steered key generation: the calls of the layers below the table, for the strong form -/
noncomputable section
namespace Graupel.Tamper.Strong
open Classical Function Common
open Common (Layer Gains Sends)
open Graupel.Proof.Two
open Graupel.Proof.Solver (messages)
open Graupel.Solver (shaped_profile)
variable {D : Type} (law : D → Pair → Gamma → PMF Gamma) (shift : D → Fin 128 → ℝ)
theorem inner_stepped (D : Type) :
    Stepped (inner D) ora ora (max · 1) 0 ∧ (inner D).Steps ora (messages ora) (fun _ => True) 1 :=
  stepped_passing Sign.inner_shaped
theorem through_inner {B} {v : Gains} (b : v.Bounds ora B) : (v.under (max · 1) 0).Bounds ora ((inner D).run B) :=
  (Tamper.Strong.inner_stepped D).1.gains (none, fun _ => none) b
theorem blocks_stepped : Stepped (Tamper.Strong.toBlocks law) ora (fun _ => false) (fun _ => 1) 35 :=
  let h := Graupel.Release.Marks.blocks_shaped caps engine
  ⟨profile_late (shaped_profile h), _, steps_late h.2 fun _ _ i _ _ => i⟩
theorem lock_stepped : Stepped (Tamper.Strong.toLock law) ora Lock.Call.isOracle id 6 ∧
    (Tamper.Strong.toLock law).Steps ora (messages Lock.Call.isOracle) (fun _ => True) 1 :=
  let ⟨a, b⟩ := Graupel.Release.Marks.lock_shaped caps engine
  ⟨⟨profile_late (shaped_profile a), _, steps_late a.2 fun _ _ i _ _ => i⟩, steps_late b fun _ _ i _ _ => i⟩
theorem forger_stepped : Stepped (Tamper.Strong.toForger shift) ora (fun _ => true) (max · 1) 66 :=
  stepped_late (Graupel.Release.Marks.forger_shaped caps engine) fun _ _ i => i

/-! ## Calls to the generator -/
section
open Common.Law (Calls)
variable (C : Sign.Caps) (E : Two.Sign.Engine)
theorem blocks_sends {no} (B) : Sends (fun _ => false) ((late (Graupel.Release.Marks.toBlocks C E) Sign.Call.isOra no false
    fun (d : D) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (turned law d s.1.1.1)).run B) C.blocks := by
  let make : GeneratorSeed → Prog Unit (fun _ => Streams × E.Block) (Streams × E.Block) := fun _ => call ()
  have few (K) : Calls (fun _ => true) (make K) 1 := calls_one _
  refine Pass.sends_layer (profile_late (shaped_profile (Graupel.Release.Marks.blocks_shaped C E))) ?_
  exact own_late (L := Graupel.Release.Marks.toBlocks C E)
    (move := fun (d : D) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (turned law d s.1.1.1))
    (fun s => C.blocks - s.1.2.1.blocks.length) (fun _ => Law.spends_map.2 fun _ _ _ _ => le_rfl)
    (fun x s k hx l => Law.spends_map.2 (Two.Sign.marking_step C E make _ 0 (1 * 1) k (fun _ => le_rfl)
      (fun K => calls_via (few K) fun _ => calls_one _) x hx s.1 (fun s j => C.blocks - s.2.1.blocks.length ≤ j)
      ⟨Nat.zero_le _, fun s' _ a _ i => by rw [a]; omega⟩ fun n room => ⟨by omega, fun s' _ a _ i => by rw [a]; omega⟩))
    (fun _ _ _ l _ _ => l)
    (fun o s => Law.calls_mono (Graupel.Release.Marks.calls_beaten s.2 _
      ((Sign.marking_use C E make _ 0 (fun _ => le_rfl) s.1.1).hash s.1.2.2) o) (Nat.zero_le _)) B
end
theorem blocks_asks (B) : Asks ((Tamper.Strong.toBlocks law).run B ()) (2 ^ 64) := blocks_sends law caps engine B ()
end Graupel.Tamper.Strong

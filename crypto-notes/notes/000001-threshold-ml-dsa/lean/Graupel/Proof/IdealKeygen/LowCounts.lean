import Graupel.Proof.IdealKeygen.Plan
import Graupel.Proof.Tamper.Release.SignCounts
open Common.Hop Graupel.Proof
/-! # Graupel after the ideal key generation: the calls of the layers below the table -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Function Common
open Common (Layer Gains Sends)
open Graupel.Proof.Two
open Graupel.Proof.Solver (messages)
open Graupel.Solver (shaped_profile)
open Graupel.Release (noted noted_shaped)
open Graupel.Tamper (Stepped ora stepped_late stepped_passing steps_late profile_late own_late leaves_passing)
theorem inner_stepped : Stepped toInner ora ora (max · 1) 0 ∧ toInner.Steps ora (messages ora) (fun _ => True) 1 :=
  stepped_passing Sign.inner_shaped
theorem through_inner {B} {v : Gains} (b : v.Bounds ora B) : (v.under (max · 1) 0).Bounds ora (toInner.run B) :=
  inner_stepped.1.gains (none, fun _ => none) b
theorem blocks_stepped : Stepped toBlocks ora (fun _ => false) (fun _ => 1) 35 :=
  let h := Graupel.Release.blocks_shaped caps engine
  ⟨profile_late (shaped_profile h), _, steps_late h.2 fun _ _ i _ _ => i⟩
theorem lock_stepped : Stepped toLock ora Lock.Call.isOracle id 6 ∧ toLock.Steps ora (messages Lock.Call.isOracle) (fun _ => True) 1 :=
  let ⟨a, b⟩ := Graupel.Release.lock_shaped caps engine
  ⟨⟨profile_late (shaped_profile a), _, steps_late a.2 fun _ _ i _ _ => i⟩, steps_late b fun _ _ i _ _ => i⟩
theorem forger_stepped : Stepped toForger ora (fun _ => true) (max · 1) 34 :=
  stepped_late (LastMessage.forger_shaped caps engine) fun _ _ i => i
/-- The layer lets no signature with more than 55 hints through. -/
theorem hinted_inner {B} (h : ∀ i, Leaves Key.Hinted (B i)) (i) : Leaves Key.Hinted (toInner.run B i) :=
  leaves_passing (fun _ _ w => w) nofun h i

/-! ## Calls to the problems -/
section
open Common.Law (Calls)
variable {Q : Type} {R : Q → Type} (C : Sign.Caps) (E : Two.Sign.Engine)
theorem labelled_sends (make : GeneratorSeed → Prog Q R (Streams × E.Block)) (few : ∀ K, Calls (fun _ => true) (make K) 1) {no} (B) :
    Sends (fun _ => false) ((Tamper.late (noted (Reductions.labelled C E make) id id) Sign.Call.isOra no false
      fun (d : Drift) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (d.move s.1.1.1)).run B) C.blocks := by
  refine Pass.sends_layer (profile_late (shaped_profile (noted_shaped (Two.Sign.labelled_shaped C E make few).1 fun _ _ i => i))) ?_
  exact own_late (L := noted (Reductions.labelled C E make) id id)
    (move := fun (d : Drift) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (d.move s.1.1.1))
    (fun s => C.blocks - s.1.2.1.blocks.length) (fun _ => Law.spends_map.2 fun _ _ _ _ => le_rfl)
    (fun x s k hx l => Law.spends_map.2 (Two.Sign.marking_step C E make _ 0 (1 * 1) k (fun _ => le_rfl)
      (fun K => calls_via (few K) fun _ => calls_one _) x hx s.1 (fun s j => C.blocks - s.2.1.blocks.length ≤ j)
      ⟨Nat.zero_le _, fun s' _ a _ i => by rw [a]; omega⟩ fun n room => ⟨by omega, fun s' _ a _ i => by rw [a]; omega⟩))
    (fun _ _ _ l _ _ => l)
    (fun o s => Law.calls_mono ((Sign.marking_use C E make _ 0 (fun _ => le_rfl) s.1.1).forges s.1.1.1.pk o _) (Nat.zero_le _)) B
end
theorem blocks_asks (B) : Asks (toBlocks.run B ()) (2 ^ 64) := labelled_sends caps engine _ (fun _ => calls_one _) B ()
end Graupel.IdealKeygen

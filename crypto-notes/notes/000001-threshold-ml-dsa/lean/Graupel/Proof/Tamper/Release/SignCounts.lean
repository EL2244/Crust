import Graupel.Proof.Release.Counts
import Graupel.Proof.Tamper.Release.Plan
import Graupel.Proof.Tamper.SignCounts
open Common.Hop Graupel.Proof
/-! # Graupel after a tampered key generation, at a true release: the calls of the layers below the ideal signer -/
noncomputable section
namespace Graupel.Tamper.Release
open Classical Function Common
open Common (Layer Gains Sends)
open Graupel.Proof.Two
open Graupel.Proof.Solver (messages)
open Graupel.Solver (shaped_profile)
open Graupel.Release (noted noted_shaped)
theorem opening_stepped : Stepped toOpening ora (fun _ => false) (fun _ => 1) 35 :=
  stepped_late Graupel.Release.opening_shaped fun _ _ i => i
theorem circular_stepped : Stepped toCircular ora (fun _ => false) (fun _ => 1) 35 :=
  stepped_late Graupel.Release.circular_shaped fun _ _ i => i
theorem blocks_stepped : Stepped toBlocks ora (fun _ => false) (fun _ => 1) 35 :=
  stepped_late (Graupel.Release.blocks_shaped caps engine) fun _ _ i => i
theorem lock_stepped : Stepped toLock ora Lock.Call.isOracle id 6 ∧ toLock.Steps ora (messages Lock.Call.isOracle) (fun _ => True) 1 :=
  let ⟨a, b⟩ := Graupel.Release.lock_shaped caps engine
  ⟨stepped_late a fun _ _ i => i, steps_late b fun _ _ i => i⟩
theorem forger_stepped : Stepped toForger ora (fun _ => true) (max · 1) 34 :=
  stepped_late (LastMessage.forger_shaped caps engine) fun _ _ i => i

/-! ## Calls to the problems -/
section
open Common.Law (Calls)
variable {Q D : Type} {R : Q → Type} (C : Sign.Caps) (E : Two.Sign.Engine)
theorem tabled_sends (rows : Sign.Holder → Prog Q R (Sign.Rowed E)) (one : ∀ k, Calls (fun _ => true) (rows k) 1) {no}
    (move : D → (noted (Reductions.tabled C E rows) id id).σ → Bool × (noted (Reductions.tabled C E rows) id id).σ) (B) :
    Sends (fun _ => false) ((late (noted (Reductions.tabled C E rows) id id) Sign.Call.isOra no false
      fun d s => pure (move d s)).run B) 1 := by
  have b := Sign.planted_counts (R := R) C E (onBelow fun _ => !false) 0 fun _ => le_rfl
  refine Pass.sends_layer (profile_late (shaped_profile (noted_shaped (Two.Sign.tabled_shaped C E rows one).1 fun _ _ i => i))) ?_
  exact own_late (L := noted (Reductions.tabled C E rows) id id) (move := fun d s => pure (move d s)) (fun _ => 0)
    (fun i => Law.spends_map.2 (Law.spends_of_calls (Two.Sign.tabled_first C E rows _ (1 * 1)
      (fun k => calls_via (one k) fun _ => calls_one _) i) le_rfl fun _ _ _ => Nat.zero_le _))
    (fun x s k hx _ => Law.spends_map.2 (Law.spends_of_calls (Law.calls_map.2 ((b s.1.1).serve s.1.1.2.1.pk x hx s.1.2))
      (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)) (fun _ _ j _ => j.zero_le) (fun o s => (b s.1.1).forges s.1.1.2.1.pk o _) B
theorem labelled_sends (make : GeneratorSeed → Prog Q R (Streams × E.Block)) (few : ∀ K, Calls (fun _ => true) (make K) 1) {no}
    (move : D → Sign.Holder × GeneratorSeed → Sign.Holder × GeneratorSeed) (B) : Sends (fun _ => false)
      ((late (noted (Reductions.labelled C E make) id id) Sign.Call.isOra no false
        fun d s => pure (true, (move d s.1.1, s.1.2), s.2)).run B) C.blocks := by
  refine Pass.sends_layer (profile_late (shaped_profile (noted_shaped (Two.Sign.labelled_shaped C E make few).1 fun _ _ i => i))) ?_
  exact own_late (L := noted (Reductions.labelled C E make) id id) (move := fun d s => pure (true, (move d s.1.1, s.1.2), s.2))
    (fun s => C.blocks - s.1.2.1.blocks.length) (fun _ => Law.spends_map.2 fun _ _ _ _ => le_rfl)
    (fun x s k hx l => Law.spends_map.2 (Two.Sign.marking_step C E make _ 0 (1 * 1) k (fun _ => le_rfl)
      (fun K => calls_via (few K) fun _ => calls_one _) x hx s.1 (fun s j => C.blocks - s.2.1.blocks.length ≤ j)
      ⟨Nat.zero_le _, fun s' _ a _ i => by rw [a]; omega⟩ fun n room => ⟨by omega, fun s' _ a _ i => by rw [a]; omega⟩))
    (fun _ _ _ l => l)
    (fun o s => Law.calls_mono ((Sign.marking_use C E make _ 0 (fun _ => le_rfl) s.1.1).forges s.1.1.1.pk o _) (Nat.zero_le _)) B
end
theorem opening_asks (B) : Asks (toOpening.run B ()) 1 := by
  refine tabled_sends caps engine _ ?_ _ B ()
  exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem circular_asks (B) : Asks (toCircular.run B ()) 1 := by
  refine tabled_sends caps engine _ ?_ _ B ()
  exact fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
theorem blocks_asks (B) : Asks (toBlocks.run B ()) (2 ^ 64) :=
  labelled_sends caps engine _ (fun _ => calls_one _) (fun (d : Near) k => (d.move k.1, k.2)) B ()
end Graupel.Tamper.Release

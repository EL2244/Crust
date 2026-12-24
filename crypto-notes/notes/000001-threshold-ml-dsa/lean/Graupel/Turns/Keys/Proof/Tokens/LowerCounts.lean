import Graupel.Turns.Keys.Proof.Tokens.RowCounts
import Graupel.Turns.Keys.Proof.Tokens.Through
open Common.Hop Graupel.Proof
/-! # After key generation, Graupel with tokens: the calls of the layers below the ideal signer -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Classical Function Common
open Common (Layer Gains Sends)
open Common.Law (Calls)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two
open Graupel.Proof.Solver (oracles messages)
open Graupel.Proof.Sign.Tokens.Listed (labelled calls_wins)
open Graupel.Solver (shaped_profile)
open Graupel.Release (noted noted_shaped)
open Graupel.Tamper (Named Near Stepped ora stepped_late stepped_passing steps_late profile_late own_late leaves_passing spends_late leaves_late)
open Graupel.IdealKeygen (profile_drawn steps_drawn)

variable (o : Origin)
theorem inner_stepped : Stepped (toInner o) ora ora (max · 1) 0 ∧ (toInner o).Steps ora (messages ora) (fun _ => True) 1 :=
  stepped_passing Sign.inner_shaped
theorem through_inner {B} {v : Gains} (b : v.Bounds ora B) : (v.under (max · 1) 0).Bounds ora ((toInner o).run B) :=
  (inner_stepped o).1.gains (none, fun _ => none) b
theorem hinted_inner {B} (h : ∀ i, Leaves Key.Hinted (B i)) (i) : Leaves Key.Hinted ((toInner o).run B i) :=
  leaves_passing (fun _ _ w => w) nofun h i
theorem blocks_stepped : Stepped (toBlocks o) ora (fun _ => false) (fun _ => 1) 35 :=
  let h := Whole.Pass.blocks_shaped caps engine
  ⟨profile_late (shaped_profile h), _, steps_late h.2 fun _ _ i _ _ => i⟩
theorem lock_stepped : Stepped (toLock o) ora Lock.Call.isOracle id 6 ∧
    (toLock o).Steps ora (messages Lock.Call.isOracle) (fun _ => True) 1 :=
  let ⟨a, b⟩ := Whole.Pass.lock_shaped caps engine
  ⟨⟨profile_late (shaped_profile a), _, steps_late a.2 fun _ _ i _ _ => i⟩, steps_late b fun _ _ i _ _ => i⟩
theorem forger_stepped : Stepped (toForger o) ora (fun _ => true) (max · 1) 34 := by
  cases o
  exacts [Tamper.Release.forger_stepped, IdealKeygen.forger_stepped]
theorem labelled_sends {Q : Type} {R : Q → Type} (C : Sign.Caps) (E : Two.Sign.Engine) (make : GeneratorSeed → Prog Q R (Streams × E.Block))
    (few : ∀ K, Calls (fun _ => true) (make K) 1) {no} (B) :
    Sends (fun _ => false) ((Tamper.late (noted (labelled C E make) id id) Sign.Call.isOra no false
      fun (d : Moved o) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (move o d s.1.1.1)).run B) C.blocks := by
  refine Pass.sends_layer (profile_late (shaped_profile (noted_shaped (Sign.Tokens.Listed.labelled_shaped C E make few).1 fun _ _ i => i))) ?_
  exact own_late (L := noted (labelled C E make) id id)
    (move := fun (d : Moved o) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (move o d s.1.1.1))
    (fun s => C.blocks - s.1.2.1.blocks.length) (fun _ => Law.spends_map.2 fun _ _ _ _ => le_rfl)
    (fun x s k hx l => Law.spends_map.2 (Two.Sign.marking_step C E make _ 0 (1 * 1) k (fun _ => le_rfl)
      (fun K => calls_via (few K) fun _ => calls_one _) x hx s.1 (fun s j => C.blocks - s.2.1.blocks.length ≤ j)
      ⟨Nat.zero_le _, fun s' _ a _ i => by rw [a]; omega⟩ fun n room => ⟨by omega, fun s' _ a _ i => by rw [a]; omega⟩))
    (fun _ _ _ l _ _ => l)
    (fun a s => calls_wins (Law.calls_mono ((Sign.marking_use C E make _ 0 (fun _ => le_rfl) s.1.1).forges s.1.1.1.pk a _)
      (Nat.zero_le _))) B
theorem blocks_asks (B) : Asks ((toBlocks o).run B ()) (2 ^ 64) := labelled_sends o caps engine _ (fun _ => calls_one _) B ()
end Graupel.Turns.Keys.WithTokens

import Graupel.Proof.Release.Counts
import Graupel.Turns.Whole.Proof.Opening.RowHop
import Graupel.Turns.Whole.Proof.Pass.Plan
open Common.Hop Graupel.Proof Graupel.Proof.Sign
/-! # Graupel with tokens, the count at a pass: the calls of the solvers below the ideal signer -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Function Common
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Sign.Tokens.Listed (tabled labelled calls_wins)
open Graupel.Release (noted_reads noted_steps noted_shaped recorded_own)
open Common.Law (Calls)
section
variable {Q : Type} {R : Q → Type} (C : Caps) (E : Two.Sign.Engine)
theorem tabled_sends (rows : Holder → Prog Q R (Rowed E)) (one : ∀ k, Calls (fun _ => true) (rows k) 1) (B) :
    Sends (fun _ => false) ((Release.noted (tabled C E rows) id id).run B) 1 := by
  have b := planted_counts (R := R) C E (onBelow fun _ => !false) 0 fun _ => le_rfl
  obtain ⟨ans, r⟩ := Tokens.Listed.tabled_reads C E rows
  refine (Hops.tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (Hops.tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (noted_reads r)).1).2.1 B _ ?_
  exact recorded_own (L := tabled C E rows) (fun _ => 0) (fun i => Law.spends_of_calls (Two.Sign.tabled_first C E rows _ (1 * 1)
      (fun k => calls_via (one k) fun _ => calls_one _) i) le_rfl fun _ _ _ => Nat.zero_le _)
    (fun x s k hx _ => Law.spends_of_calls (Law.calls_map.2 ((b s.1).serve s.1.2.1.pk x hx s.2)) (Nat.zero_le _)
      fun _ _ _ => Nat.zero_le _) (fun o s n => calls_wins ((b s.1).forges s.1.2.1.pk o _)) B
theorem labelled_sends (make : GeneratorSeed → Prog Q R (Streams × E.Block)) (few : ∀ K, Calls (fun _ => true) (make K) 1) (B) :
    Sends (fun _ => false) ((Release.noted (labelled C E make) id id).run B) C.blocks := by
  obtain ⟨ans, r⟩ := Tokens.Listed.labelled_reads C E make
  refine (Hops.tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (Hops.tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (noted_reads r)).1).2.1 B _ ?_
  exact recorded_own (L := labelled C E make) (fun s => C.blocks - s.2.1.blocks.length) (fun _ _ _ _ _ => le_rfl)
    (fun x s k hx l => Two.Sign.marking_step C E make _ 0 (1 * 1) k (fun _ => le_rfl)
      (fun K => calls_via (few K) fun _ => calls_one _)
      x hx s (fun s j => C.blocks - s.2.1.blocks.length ≤ j) ⟨Nat.zero_le _, fun s' _ a _ i => by rw [a]; omega⟩
      fun n room => ⟨by omega, fun s' _ a _ i => by rw [a]; omega⟩)
    (fun o s n => calls_wins (Law.calls_mono ((marking_use C E make _ 0 (fun _ => le_rfl) s.1).forges s.1.1.pk o _)
      (Nat.zero_le _))) B
theorem blocks_shaped : Shaped (toBlocks C E) Sign.Call.isOra (fun _ => false) (·.1.2.2) (fun _ => 1) (fun s => Few C s.1) 35 :=
  noted_shaped (Tokens.Listed.blocks_shaped C E).1 fun _ _ i => i
theorem blocks_sends (B) : Sends (fun _ => false) ((toBlocks C E).run B) C.blocks :=
  labelled_sends C E _ (fun _ => calls_one _) B
theorem lock_shaped : Shaped (toLock C E) Sign.Call.isOra Lock.Call.isOracle (·.1.2.2) id (fun s => Small C s.1) 6 ∧
    (toLock C E).Steps Sign.Call.isOra (onBelow (!Lock.Call.isOracle ·)) (fun _ => True) 1 :=
  let ⟨a, b⟩ := Tokens.Listed.lock_shaped C E
  ⟨noted_shaped a fun _ _ i => i, noted_steps b fun _ _ i => i⟩
end
theorem opening_shaped : Shaped toOpening Sign.Call.isOra (fun _ => false) (·.1.1.1) (fun _ => 1) (fun _ => True) 35 :=
  noted_shaped Tokens.Listed.opening_shaped.1 fun _ _ i => i
theorem circular_shaped : Shaped toCircular Sign.Call.isOra (fun _ => false) (·.1.1.1) (fun _ => 1) (fun _ => True) 35 :=
  noted_shaped Tokens.Listed.circular_shaped.1 fun _ _ i => i
theorem opening_asks (B) : Asks (toOpening.run B ()) 1 := by
  refine tabled_sends caps engine _ ?_ B ()
  exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem circular_asks (B) : Asks (toCircular.run B ()) 1 := by
  refine tabled_sends caps engine _ ?_ B ()
  exact fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
attribute [local irreducible] Law.Calls in
theorem capped_holds : Capped := ⟨opening_asks, circular_asks, fun B => blocks_sends caps engine B ()⟩
end Graupel.Turns.Whole.Pass

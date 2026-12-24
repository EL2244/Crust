import Graupel.Proof.Strong.Release.Counts
import Graupel.Proof.Tamper.SignCounts
import Graupel.Proof.Tamper.Strong.Plan
open Common.Hop Graupel.Proof
/-! # Graupel after a tampered key generation: the calls of the two solvers on the table, for the strong form by points -/
noncomputable section
namespace Graupel.Tamper.Strong
open Classical Function Common
open Common (Layer Gains Sends)
open Graupel.Proof.Two
open Graupel.Solver (shaped_profile)
open Graupel.Release.Marks (tabling tabling_shaped calls_beaten)
theorem opening_stepped : Stepped toOpening ora (fun _ => false) (fun _ => 1) 35 :=
  stepped_late Graupel.Release.Marks.opening_shaped fun _ _ i => i
theorem circular_stepped : Stepped toCircular ora (fun _ => false) (fun _ => 1) 35 :=
  stepped_late Graupel.Release.Marks.circular_shaped fun _ _ i => i

section
open Common.Law (Calls)
variable {Q D : Type} {R : Q → Type} (C : Sign.Caps) (E : Two.Sign.Engine)
theorem RowCounts.tabled_sends (rows : Sign.Holder → Prog Q R (Sign.Rowed E)) (one : ∀ k, Calls (fun _ => true) (rows k) 1) {no}
    (move : D → (tabling C E rows).σ → Bool × (tabling C E rows).σ) (B) :
    Sends (fun _ => false) ((late (tabling C E rows) Sign.Call.isOra no false fun d s => pure (move d s)).run B) 1 := by
  have b := Sign.planted_counts (R := R) C E (onBelow fun _ => !false) 0 fun _ => le_rfl
  refine Pass.sends_layer (profile_late (shaped_profile (tabling_shaped C E rows one))) ?_
  exact own_late (L := tabling C E rows) (move := fun d s => pure (move d s)) (fun _ => 0)
    (fun i => Law.spends_map.2 (Law.spends_of_calls (Two.Sign.tabled_first C E rows _ (1 * 1)
      (fun k => calls_via (one k) fun _ => calls_one _) i) le_rfl fun _ _ _ => Nat.zero_le _))
    (fun x s k hx _ => Law.spends_map.2 (Law.spends_of_calls (Law.calls_map.2 ((b s.1.1).serve s.1.1.2.1.pk x hx s.1.2))
      (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)) (fun _ _ j _ => j.zero_le)
    (fun o s => calls_beaten (d := 0) s.2 _ ((b s.1.1).hash _) o) B
end
theorem opening_asks (B) : Asks (toOpening.run B ()) 1 := by
  refine RowCounts.tabled_sends caps engine _ ?_ _ B ()
  exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem circular_asks (B) : Asks (toCircular.run B ()) 1 := by
  refine RowCounts.tabled_sends caps engine _ ?_ _ B ()
  exact fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
end Graupel.Tamper.Strong

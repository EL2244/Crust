import Graupel.Proof.IdealKeygen.Drawn
import Graupel.Proof.IdealKeygen.Strong.Plan
import Graupel.Proof.Strong.Release.Counts
import Graupel.Proof.Tamper.SignCounts
open Common.Hop Graupel.Proof
/-! # Graupel after the ideal key generation: the calls of the solvers on the table, with the record of picked points -/
noncomputable section
namespace Graupel.IdealKeygen.Strong
open Classical Function Common
open Common (Layer Gains Sends)
open Common.Law (Calls)
open Graupel.Proof.Two
open Graupel.Solver (shaped_profile)
open Graupel.Release.Marks (tabling tabling_shaped calls_beaten)
open Graupel.Tamper (Stepped ora profile_late steps_late spends_late)
namespace OnTable
variable {Q τ : Type} {R : Q → Type} {start : Sign.Holder → Prog Q R (Bodies × τ)} {finish : Choice → Sign.Holder → τ → PMF (GeneratorSeed × Bodies)}
theorem planted_shaped : Sign.Shaped (tabling caps engine (R := R) fun _ => pure (0, 0, 0)) Sign.Call.isOra
    (fun _ => false) (·.1.1.1) (fun _ => 1) (fun _ => True) 35 := tabling_shaped caps engine _ fun _ => trivial
theorem tabled_profile : (Strong.tabled start finish).Profile (onBelow ora) (fun _ => false) fun _ => 1 :=
  profile_drawn (profile_late (shaped_profile planted_shaped))
theorem tabled_stepped : Stepped (Strong.tabled start finish) (onBelow ora) (fun _ => false) (fun _ => 1) 35 := by
  refine ⟨tabled_profile, fun _ => True, ?_⟩
  unfold Strong.tabled
  refine steps_drawn (Inv := fun _ => True) (steps_late (Inv := fun _ => True) planted_shaped.2 ?_) ?_ ?_
  · exact fun _ _ i => i
  · intro _ _ _ k _
    change Law.Spends _ (Prog.via (R' := Two R _) (fun x => call (Sum.inl x)) (start k) >>= _) _ _
    refine Law.spends_of_calls (calls_le (m := 0) (Lock.calls_none (r := fun x => call (Sum.inl x))
      (fun _ => calls_call _ le_rfl) _) ?_ le_rfl) (Nat.zero_le _) fun _ _ _ => trivial
    exact fun _ => trivial
  · exact fun _ _ _ _ _ _ _ _ => trivial
theorem tabled_sends (one : ∀ k, Calls (fun _ => true) (start k) 1) (B) :
    Sends (fun _ => false) ((Strong.tabled start finish).run B) 1 := by
  have b := Sign.planted_counts (R := R) caps engine (onBelow fun _ => !false) 0 fun _ => le_rfl
  refine Pass.sends_layer tabled_profile (Sign.SetAt.own_of (Strong.tabled start finish) _ _ (fun _ => 0) 1
    (fun _ => Law.spends_map.2 fun _ _ k _ => ?_) (fun x s j hx _ => ?_) (fun o s => ?_) B)
  · change Law.Spends _ (Prog.via (R' := Two R _) (fun x => call (Sum.inl x)) (start k) >>= _) _ _
    refine Law.spends_of_calls (calls_le (m := 0) (calls_via (one k) fun _ => calls_one _) ?_ (show 1 * 1 + 0 ≤ 1 from le_rfl)) le_rfl
      fun _ _ _ => Nat.zero_le _
    exact fun _ => trivial
  swap
  · obtain ⟨_, _ | _, s⟩ := s
    exacts [trivial, Law.calls_map.2 (calls_beaten (d := 0) s.2 _ ((b s.1.1).hash _) o)]
  rcases x with x | c
  · simp only [Strong.tabled, drawn]; split_ifs
    swap; · exact j.zero_le
    refine Law.spends_map.2 (spends_late (P := fun _ i => 0 ≤ i) x s.2 j.zero_le (fun x hx => ?_) (fun _ => ?_) hx)
    swap; · exact j.zero_le
    exact Law.spends_map.2 (Law.spends_of_calls (Law.calls_map.2 ((b s.2.2.1.1).serve s.2.2.1.1.2.1.pk x hx s.2.2.1.2))
      (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)
  · obtain ⟨_ | t, s⟩ := s
    exacts [j.zero_le, fun _ _ _ _ => j.zero_le]
end OnTable
theorem opening_asks (B) : Asks (Strong.toOpening.run B ()) 1 := by
  refine OnTable.tabled_sends ?_ B (); exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem circular_asks (B) : Asks (Strong.toCircular.run B ()) 1 := by
  refine OnTable.tabled_sends ?_ B (); exact fun _ => ⟨le_rfl, fun _ _ _ => trivial⟩
theorem opening_stepped : Stepped Strong.toOpening (onBelow ora) (fun _ => false) (fun _ => 1) 35 := OnTable.tabled_stepped
theorem circular_stepped : Stepped Strong.toCircular (onBelow ora) (fun _ => false) (fun _ => 1) 35 := OnTable.tabled_stepped
end Graupel.IdealKeygen.Strong

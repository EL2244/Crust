import Graupel.Proof.IdealKeygen.Opened.Plan
import Graupel.Proof.IdealKeygen.RowCounts
open Common.Hop Graupel.Proof
/-! # Graupel after the ideal key generation, first online round: the calls of the solvers on the table -/
noncomputable section
namespace Graupel.IdealKeygen.Opened
open Classical Function Common
open Common (Layer Gains Sends)
open Common.Law (Calls)
open Graupel.Proof.Two
open Graupel.Proof.Solver (oracles)
open Graupel.Tamper (Stepped ora steps_late spends_late)
section
variable {Q τ : Type} {R : Q → Type} (start : Sign.Holder → Prog Q R (Bodies × τ)) (finish : Choice → Sign.Holder → τ → PMF (GeneratorSeed × Bodies))
/-- The solver on the table, whose last step reads the list of all opened messages. -/
def listed := reading (tabled start finish) fun s => (s.1, s.2.1, s.2.2.1, { s.2.2.2 with freed := s.2.2.1.2.1.mus })
variable {start finish}
theorem tabled_steps : (tabled start finish).Steps (onBelow ora) (oracles fun _ => false) (fun _ => True) 35 := by
  unfold tabled
  refine steps_drawn (Inv := fun _ => True) (steps_late (Inv := fun _ => True) planted_shaped.2 ?_) ?_ ?_
  · exact fun _ _ i => i
  · intro _ _ _ k _
    change Law.Spends _ (Prog.via (R' := Two R _) (fun x => call (Sum.inl x)) (start k) >>= _) _ _
    refine Law.spends_of_calls (calls_le (m := 0) (Lock.calls_none (r := fun x => call (Sum.inl x))
      (fun _ => calls_call _ le_rfl) _) ?_ le_rfl) (Nat.zero_le _) fun _ _ _ => trivial
    exact fun _ => trivial
  · exact fun _ _ _ _ _ _ _ _ => trivial
theorem listed_stepped : Stepped (listed start finish) (onBelow ora) (fun _ => false) (fun _ => 1) 35 :=
  have h := tabled_steps (start := start) (finish := finish)
  ⟨tabled_profile (start := start) (finish := finish), fun _ => True, h.first, h.host, fun a _ _ => h.last a _ trivial⟩
theorem listed_sends (one : ∀ k, Calls (fun _ => true) (start k) 1) (B) : Sends (fun _ => false) ((listed start finish).run B) 1 := by
  have b := Sign.planted_counts (R := R) caps engine (onBelow fun _ => !false) 0 fun _ => le_rfl
  refine Pass.sends_layer listed_stepped.1 (Sign.SetAt.own_of (listed start finish) _ _ (fun _ => 0) 1
    (fun _ => Law.spends_map.2 fun _ _ k _ => ?_) (fun x s j hx _ => ?_) (fun o s => ?_) B)
  · change Law.Spends _ (Prog.via (R' := Two R _) (fun x => call (Sum.inl x)) (start k) >>= _) _ _
    refine Law.spends_of_calls (calls_le (m := 0) (calls_via (one k) fun _ => calls_one _) ?_ (show 1 * 1 + 0 ≤ 1 from le_rfl)) le_rfl
      fun _ _ _ => Nat.zero_le _
    exact fun _ => trivial
  swap
  · obtain ⟨_, _ | _, s⟩ := s
    exacts [trivial, Law.calls_map.2 ((b s.1.1).forges s.1.1.2.1.pk o _)]
  rcases x with x | c
  · simp only [listed, reading, tabled, drawn]; split_ifs
    swap; · exact j.zero_le
    refine Law.spends_map.2 (spends_late (P := fun _ i => 0 ≤ i) x s.2 j.zero_le (fun x hx => ?_) (fun _ => ?_) hx)
    swap; · exact j.zero_le
    exact Law.spends_map.2 (Law.spends_of_calls (Law.calls_map.2 ((b s.2.2.1.1).serve s.2.2.1.1.2.1.pk x hx s.2.2.1.2))
      (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)
  · obtain ⟨_ | t, s⟩ := s
    exacts [j.zero_le, fun _ _ _ _ => j.zero_le]
end
theorem opening_stepped : Stepped toOpening (onBelow ora) (fun _ => false) (fun _ => 1) 35 := listed_stepped
theorem circular_stepped : Stepped toCircular (onBelow ora) (fun _ => false) (fun _ => 1) 35 := listed_stepped
theorem opening_asks (B) : Asks (toOpening.run B ()) 1 := by
  refine listed_sends ?_ B (); exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem circular_asks (B) : Asks (toCircular.run B ()) 1 := by
  refine listed_sends ?_ B (); exact fun _ => ⟨le_rfl, fun _ _ _ => trivial⟩
end Graupel.IdealKeygen.Opened

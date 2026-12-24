import Graupel.Proof.IdealKeygen.Drawn
import Graupel.Proof.IdealKeygen.Plan
import Graupel.Proof.Release.Counts
import Graupel.Proof.Tamper.SignCounts
open Common.Hop Graupel.Proof
/-! # Graupel after the ideal key generation: the calls of the layers on the table -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Function Common
open Common (Layer Gains Sends)
open Common.Law (Calls)
open Graupel.Proof.Two
open Graupel.Solver (shaped_profile)
open Graupel.Release (noted noted_shaped recorded_profile recorded_steps)
open Graupel.Tamper (Stepped ora profile_late steps_late calls_lastLate spends_late leaves_late)
section
variable {Q τ : Type} {R : Q → Type} {start : Sign.Holder → Prog Q R (Bodies × τ)} {finish : Choice → Sign.Holder → τ → PMF (GeneratorSeed × Bodies)}
theorem planted_shaped : Sign.Shaped (noted (Reductions.tabled caps engine (R := R) fun _ => pure (0, 0, 0)) id id) Sign.Call.isOra
    (fun _ => false) (·.1.1.1) (fun _ => 1) (fun _ => True) 35 :=
  noted_shaped (Two.Sign.tabled_shaped caps engine (R := R) (fun _ => pure (0, 0, 0)) fun _ => trivial).1 fun _ _ i => i
theorem tabled_profile : (tabled start finish).Profile (onBelow ora) (fun _ => false) fun _ => 1 :=
  profile_drawn (profile_late (shaped_profile planted_shaped))
theorem tabled_stepped : Stepped (tabled start finish) (onBelow ora) (fun _ => false) (fun _ => 1) 35 := by
  refine ⟨tabled_profile, fun _ => True, ?_⟩
  unfold tabled
  refine steps_drawn (Inv := fun _ => True) (steps_late (Inv := fun _ => True) planted_shaped.2 ?_) ?_ ?_
  · exact fun _ _ i => i
  · intro _ _ _ k _
    change Law.Spends _ (Prog.via (R' := Two R _) (fun x => call (Sum.inl x)) (start k) >>= _) _ _
    refine Law.spends_of_calls (calls_le (m := 0) (Lock.calls_none (r := fun x => call (Sum.inl x))
      (fun _ => calls_call _ le_rfl) _) ?_ le_rfl) (Nat.zero_le _) fun _ _ _ => trivial
    exact fun _ => trivial
  · exact fun _ _ _ _ _ _ _ _ => trivial
theorem tabled_sends (one : ∀ k, Calls (fun _ => true) (start k) 1) (B) : Sends (fun _ => false) ((tabled start finish).run B) 1 := by
  have b := Sign.planted_counts (R := R) caps engine (onBelow fun _ => !false) 0 fun _ => le_rfl
  refine Pass.sends_layer tabled_profile (Sign.SetAt.own_of (tabled start finish) _ _ (fun _ => 0) 1
    (fun _ => Law.spends_map.2 fun _ _ k _ => ?_) (fun x s j hx _ => ?_) (fun o s => ?_) B)
  · change Law.Spends _ (Prog.via (R' := Two R _) (fun x => call (Sum.inl x)) (start k) >>= _) _ _
    refine Law.spends_of_calls (calls_le (m := 0) (calls_via (one k) fun _ => calls_one _) ?_ (show 1 * 1 + 0 ≤ 1 from le_rfl)) le_rfl fun _ _ _ => Nat.zero_le _
    exact fun _ => trivial
  swap
  · obtain ⟨_, _ | _, s⟩ := s
    exacts [trivial, Law.calls_map.2 ((b s.1.1).forges s.1.1.2.1.pk o _)]
  rcases x with x | c
  · simp only [tabled, drawn]; split_ifs
    swap; · exact j.zero_le
    refine Law.spends_map.2 (spends_late (P := fun _ i => 0 ≤ i) x s.2 j.zero_le (fun x hx => ?_) (fun _ => ?_) hx)
    swap; · exact j.zero_le
    exact Law.spends_map.2 (Law.spends_of_calls (Law.calls_map.2 ((b s.2.2.1.1).serve s.2.2.1.1.2.1.pk x hx s.2.2.1.2))
      (Nat.zero_le _) fun _ _ _ => Nat.zero_le _)
  · obtain ⟨_ | t, s⟩ := s
    exacts [j.zero_le, fun _ _ _ _ => j.zero_le]
end
theorem opening_asks (B) : Asks (toOpening.run B ()) 1 := by
  refine tabled_sends ?_ B (); exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem circular_asks (B) : Asks (toCircular.run B ()) 1 := by
  refine tabled_sends ?_ B (); exact fun _ => ⟨le_rfl, fun _ _ _ => trivial⟩
theorem core_stepped : Stepped toCore (onBelow ora) ora (max · 1) 0 := by
  have ⟨a, _⟩ := Sign.core_shaped engine.toEngine
  have p := recorded_profile (start := (⟨0, by simp⟩ : Coset)) (next := fun _ _ _ c => c)
    (last := fun a s _ => (Reductions.toCore engine.toEngine).last a s) (shaped_profile a) fun _ _ _ _ _ => rfl
  have s := recorded_steps (start := (⟨0, by simp⟩ : Coset)) (next := fun _ _ _ c => c)
    (last := fun a s _ => (Reductions.toCore engine.toEngine).last a s) a.2 fun _ _ _ _ => trivial
  unfold toCore
  refine ⟨profile_drawn (profile_late fun x s hx => ?_), fun _ => True, steps_drawn (Inv := fun _ => True)
    (steps_late (Inv := fun _ => True) ⟨fun i => ?_, fun x t hx i => ?_, ?_⟩ ?_) ?_ ?_⟩
  · obtain ⟨f, e, u⟩ := p x s hx
    exact ⟨f.via Tamper.widen, (congrArg (Prog.via Tamper.widen) e).trans (Common.via_map ..), fun j => Tamper.weigh_widen (u j)⟩
  exacts [fun _ _ => trivial, Tamper.spends_widen (c' := fun _ => false) (s.host x t hx i), fun _ _ _ => trivial,
    fun _ _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ _ => trivial, fun _ _ _ _ => trivial]
theorem through_core {B} {v : Gains} (b : v.Bounds (onBelow ora) B) : (v.under (max · 1) 0).Bounds ora (toCore.run B) :=
  core_stepped.gains (none, none, ⟨0, 0, 0, 0, 0⟩, ⟨0, by simp⟩) b
/-- The layer toCore lets no signature with more than 55 hints through. -/
theorem core_hinted {B} (h : ∀ i, Leaves Key.Hinted (B i)) (i) : Leaves Key.Hinted (toCore.run B i) := by
  refine Key.leaves_run toCore h (fun a s w => leaves_late (P := Key.Hinted) ?_ ?_ a s.2 w) i
  exacts [fun _ _ w => w, nofun]
end Graupel.IdealKeygen

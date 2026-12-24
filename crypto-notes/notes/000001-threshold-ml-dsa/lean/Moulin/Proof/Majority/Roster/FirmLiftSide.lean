import Moulin.Proof.Majority.Roster.FirmAfter
import Moulin.Proof.Majority.Roster.LoneFullAny
import Moulin.Proof.Majority.Roster.LoneFullLaw
open MoulinUnaided.Whole.CheckKeys
noncomputable section
namespace Moulin.Proof.Taken.Firm.Lifting
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open Moulin.Engine.Maj.Full
open Moulin.Engine.Maj.Dig (ridOf)
open Moulin.Proof.Real.Full (leaves_to leaves_imp)
open Moulin.Proof.Strung.Lone.Full (Good view)
open Moulin.Proof.FirmUp (Book)
open Moulin.Proof.Real.Firm (adds)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type} {last : α → State G → Book → X Bool}

variable (pk : Shared.Gauss.Key → Vec 6 Fq → Bytes)
theorem side_lawful :
    Strung.Lone.Sound (booked true last) (side pk) (fun z => Strung.Lone.Full.Good z.1) (fun z => view z.1) (·.1 matches .coin ..) := by
  have h := Strung.Lone.Full.side_lawful (G := G) (fun (_ : α) _ => pure false) pk
  refine ⟨leaves_to h.init, h.outer, fun z => ?_, fun y z hy => leaves_to (leaves_imp (h.free y z.1 hy) ?_), h.box,
    fun y z hy hz => leaves_to (h.quiet y z.1 hy hz), fun v e z hz => leaves_to (h.enter v e z.1 hz), fun v e z π₀ => ?_,
    fun y z hz => leaves_to (leaves_imp (h.step y z.1 hz) fun r hr => ⟨hr.1, ?_⟩), fun y z t => ?_,
    fun z g L j π => h.refits z.1 g L j π, fun z g L j π => h.views z.1 g L j π⟩
  · obtain ⟨r, e, e'⟩ := h.look z.1
    exact ⟨r, congrArg ((fun r : _ × Post G => (r.1, r.2, z.2)) <$> ·) e, e'⟩
  · intro r hr
    refine Prod.ext hr ?_
    rcases y with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ | _ | _ <;> first | rfl | cases hy
  · refine (h.gate v e z.1 π₀).map (fun r => (r.1, r.2, z.2)) fun r => ?_
    dsimp only
    split_ifs
    · exact Eq.symm ((PMF.map_comp _ _ _).trans rfl)
    · exact Eq.symm ((PMF.pure_map _ _).trans rfl)
  · have := hr.2
    unfold Side.Stepped at this ⊢
    dsimp only at this ⊢
    split at this
    · next e => erw [e]; exact this
    · next j g L e =>
      erw [e]
      obtain ⟨a, ⟨π, h1, h2, o, h3, h4⟩, b⟩ := this
      exact ⟨a, ⟨π, h1, h2, o, h3, congrArg (fun y => (y.1, y.2, adds _ z.1.2.2.2.w.1 z.2)) h4⟩, b⟩
  · let l := adds (Real.Full.call y) z.1.2.2.2.w.1 z.2
    have := (h.fresh y z.1 t).map (κ' := (side pk).again z (fun z => view z.1) t y) (fun r => (r.1, r.2, l)) fun r => by
      unfold Side.again
      dsimp only
      split
      · next e => erw [e]; exact Eq.symm (PMF.pure_map (fun r : _ × Post G => (r.1, r.2, l)) r)
      · next j g L e => erw [e]; dsimp only; exact Eq.symm ((PMF.map_comp _ _ _).trans rfl)
    rw [Functor.map_map] at this
    show Redraws _ (_ <$> _ <$> (bound true fun (_ : α) _ => pure false).answer (Real.Full.call y, none) z.1)
    erw [Functor.map_map]
    exact this
theorem lone_stack (D ρ) : let B := Firm.stack D last ρ pk
    (∃ Good view Has, B.Lawful
      (MoulinUnaided.Whole.KeyStore.entire D ridOf (fun no => (recOf no).run) (booked true last) ρ true) Good view Has) ∧
    (∀ y, (B.act y).Calls B.free 0 ∧ (B.act y).Calls (!B.free ·) 2) ∧ B.look.Calls B.free 0 ∧ B.look.Calls (!B.free ·) 2 :=
  ⟨⟨_, _, _, Strung.Lone.lawful (side_lawful pk)⟩, fun y => by
    cases y with
    | other e => exact e.elim
    | _ => exact ⟨⟨le_rfl, fun _ => trivial⟩, one_le_two, fun _ => trivial⟩,
  ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
end Moulin.Proof.Taken.Firm.Lifting

import Refine.GraupelReshare.Marked.WitnessSpec
import Refine.GraupelReshare.Proof.GameSeat
import Refine.GraupelReshare.Proof.GameHost
import Graupel.Proof.Resharing.Main
import Refine.Graupel.Proof.GameStep
/-! # The witnesses for the game with the last call -/
noncomputable section
namespace Refine.GraupelReshare.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Finset Function
open Refine.Graupel.Deployment (vector)

theorem serve_lifted (D : Deployment) (W : Tables) {α : Type} (p : Prog D.Moves Move.Reply α) (g u) :
    (fun r => (r.1, r.2.1)) <$> (p.via fun x => call (Sum.inl x) : Prog D.Acts (Deployment.Acts.Reply D) α).serve (D.respond W) (g, u) =
      (p.via (D.pass (D.step W))).serve (D.modelWith (D.step W)).answer g := by
  induction p generalizing g u with
  | ret => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b g u)
  | ask x k ih =>
    refine (_root_.map_bind ..).trans (Eq.trans ?_ (Proof.Text.serve_then ..).symm)
    cases x <;> exact (Proof.Text.map_then ..).trans (bind_congr fun r => ih r.1 r.2 _)
theorem extending : ExtendsMarked := fun D C A W => by
  simp only [Deployment.forgeMarked, Deployment.forgeAt, Model.adv, Model.game, Model.play, LawfulMonad.bind_assoc,
    ← serve_lifted D W _ _ fun _ => none, bind_map_left]
theorem takesLast (hR : Participants) : TakesLast := fun D W g s x k hx hk sizes h1 h2 h3 y => by
  simp only [Deployment.respond, hx, hk]
  cases hv : vector y with
  | none =>
    rw [if_neg]
    rintro ⟨rfl, -⟩
    have := usize_big; have := sizes.2.2
    simp only [vector, dite_eq_right_iff, reduceCtorEq, imp_false, bytes_length] at hv
    exact hv (by have : x.expected.val.val.length = _ := h3; omega)
  | some v =>
    obtain ⟨v', e₁, rfl⟩ := Refine.Graupel.GameStepW1.vector_bytes y (Refine.Graupel.GameStepW1.vector_le hv)
    obtain rfl : v' = v := Option.some.inj (e₁.symm.trans hv)
    obtain ⟨out, eo, ho⟩ := spec_imp_exists (hR.2.2.1.2.2.2 x k v'.deref sizes)
    obtain ⟨z, e, ez⟩ := Deployment.some'_eq (P := fun z => graupel_reshare.NewStored.finish x k v'.deref = .ok z) ⟨out, eo⟩
    have stay : ({ g.1 with state := update g.1.state s { g.1.state s with sign := { (g.1.state s).sign with share := some k } } }, g.2) = g := by
      rw [← hk, update_eq_self]
    simp only [e, Option.elim, Result.ok_injective (ez.symm.trans eo), ho, bytes_inj]
    rw [if_neg (by simp [h1, h2, h3]), Rust.deref_val]
    split_ifs with a b c d d
    · exact (a.elim (· (congrArg List.length ((Rust.deref_val v').trans b.1))) b.2).elim
    · exact congrArg (fun z => pure (false, z)) stay
    · exact (c d.1).elim
    · exact congrArg (fun z => pure (false, z)) stay
    · rw [decide_eq_true rfl]
    · exact (d ⟨not_not.1 c, fun z => a (.inr z)⟩).elim
end Refine.GraupelReshare.Witness

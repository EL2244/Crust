import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceFall
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceFirst
import MoulinHelped.Adaptive.OnBytes.Proof.FastLinkPlaceOwed
import MoulinHelped.Adaptive.OnBytes.Proof.FastLinkPlaceShort
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceReply
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceShow
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceWide
open MoulinMajority
/-! # The streams of standing pairs may come from tables that are drawn apart -/
namespace MoulinHelped.Adaptive.OnBytes.Linking
open MoulinHelped.Adaptive.OnBytes.Linking.Place
theorem placing : Placing := placing_of fun G k ok g x => by
  have al (W : Watch G) : Alike W W := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases x with
  | ora z => exact goal_after (y := .ora z) trivial id (fun _ => (id_map _).symm) fun W _ _ _ => ⟨al W, rfl⟩
  | count => exact goal_bare (y := .move .look) nofun (·.2) (fun _ => rfl) move_look fun W _ _ _ => ⟨al W, rfl⟩
  | look => exact goal_after (y := .look) trivial (·.2) (fun _ => rfl) fun W _ _ _ => ⟨al W, rfl⟩
  | start j t => exact goal_bare (y := .move (.start j t)) nofun id (fun _ => (id_map _).symm) (move_start j t) fun W _ _ _ => ⟨al W, rfl⟩
  | sign c ts msg => exact goal_after (y := .sign c ts msg) trivial id (fun _ => (id_map _).symm) fun W _ _ _ => ⟨al W, rfl⟩
  | peek c r => exact goal_after (y := .peek c r) trivial id (fun _ => (id_map _).symm) fun W _ _ _ => ⟨al W, rfl⟩
  | step l r p =>
    cases h : l.runBelow with
    | inr e =>
      cases sh : l.fast
      exacts [goal_next h sh, Fast.Link.goal_onward (fit_ok ok.1) h sh]
    | inl e =>
      by_cases n1 : l.n = 1
      · exact goal_first (fit_ok ok.1) h n1
      by_cases n2 : l.n = 2
      · exact goal_second h n2
      cases w : l.wide with
      | none => exact goal_later h n1 n2 w
      | some c => exact goal_wide h w
  | fastSign l c ts msg => exact Fast.Link.goal_brief (fit_ok ok.1) l c ts msg
  | owed l => exact Fast.Link.goal_owed (fit_ok ok.1) l
  | abort l => exact goal_stop l
  | audit l b => exact goal_audit l b
  | sec y free => exact goal_sec y free
  | fall h P F links rounds => exact goal_fall (fit_ok ok.1) h P F links rounds
end MoulinHelped.Adaptive.OnBytes.Linking

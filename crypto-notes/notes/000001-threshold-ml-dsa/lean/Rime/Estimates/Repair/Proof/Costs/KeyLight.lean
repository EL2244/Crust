import Rime.Estimates.Repair.Proof.Costs.KeyBase
open Common.Hop Rime.Estimates.Repair.Still.Keygen.Shape
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
open Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shape
variable {G : Setting} {T : Signer G} {α ι : Type}
def heavy : Ora T → Bool | .h (.draw ..) | .h (.dealDraw ..) => true | _ => false
def costly : Still.Keygen.Op T → Bool | .pub _ | .own .. | .request .. | .name .. | .quit => false | _ => true
theorem light_H {x : Point G} (h : heavy (T := T) (.h x) = false) : Shape.Few (heavy (T := T)) 0 (H x) := few_lift (calls_call _ (by simp [h]))
theorem light_expand (x : Key) : Shape.Few (heavy (T := T)) 0 (expandA x) := few_lift (calls_call _ le_rfl)
theorem light_test (p : Prop) : Shape.Few (heavy (T := T)) 0 (test p) := few_ite (fun _ => few_pure _) fun _ => few_fail
theorem light_need (o : Option α) : Shape.Few (heavy (T := T)) 0 (need o) := trivial
theorem light_all {l : List ι} {f : ι → Y T Unit} (h : ∀ i, Shape.Few heavy 0 (f i)) : Shape.Few heavy 0 (all l f) := few_forM h
theorem light_tries (key sid) (C : PieceSet G) (l) : Shape.Few (heavy (T := T)) 0 (pieceTries key sid C l) := by
  induction l with
  | nil => exact few_fail
  | cons r l ih =>
    unfold pieceTries
    refine few_then (light_H rfl) fun _ => ?_
    with_reducible refine few_then (light_need _) fun _ => ?_
    exact few_ite (fun _ => few_pure _) fun _ => ih
theorem light_piece (seed sid) (C : PieceSet G) : Shape.Few (heavy (T := T)) 0 (piece seed sid C) := few_then (light_H rfl) fun _ => light_tries ..
theorem light_seedId (seed sid) (C : PieceSet G) : Shape.Few (heavy (T := T)) 0 (seedId seed sid C) := few_map (light_H rfl)
theorem light_noise (sid i) (a : Held G) :
    Shape.Few (heavy (T := T)) 0 (OptionT.lift ((noise (T.tag sid) (T.label sid) i).via a.answer)) :=
  few_lift (by rw [noise_answer]; exact Law.calls_map.2 (calls_call _ le_rfl))
theorem light_load (P : Public G) (i x) : Shape.Few (heavy (T := T)) 0 (load P i x) := by
  unfold load
  repeat' first
    | with_reducible first | exact few_pure _ | exact few_fail | exact light_expand _ | exact light_test _ | exact light_need _ | exact light_piece .. | exact light_seedId .. | exact light_noise ..
    | exact light_H rfl
    | with_reducible first
      | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
      | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | refine light_all fun _ => ?_
    | split | dsimp only
theorem light_check (p : Description G) (r) : Shape.Few (heavy (T := T)) 0 (check p r) := by
  unfold check
  repeat' first
    | with_reducible first | exact few_pure _ | exact few_fail | exact light_expand _ | exact light_test _ | exact light_need _
    | exact light_H rfl
    | with_reducible first
      | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
      | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | refine light_all fun _ => ?_
    | split | dsimp only
theorem light_unbox (seed gid i b) : Shape.Few (heavy (T := T)) 0 (unbox (G := G) seed gid i b) := by
  unfold unbox
  repeat' first
    | with_reducible first | exact few_pure _ | exact few_fail | exact light_expand _ | exact light_test _ | exact light_need _
    | exact light_H rfl
    | with_reducible first
      | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
      | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | refine light_all fun _ => ?_
    | split | dsimp only
theorem light_recover (p : Description G) (seed i r) : Shape.Few (heavy (T := T)) 0 (recover p seed i r) := by
  unfold recover
  repeat' first
    | with_reducible first | exact few_pure _ | exact few_fail | exact light_expand _ | exact light_test _ | exact light_need _ | exact light_check .. | exact light_unbox .. | exact light_load ..
    | exact light_H rfl
    | with_reducible first
      | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
      | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | refine light_all fun _ => ?_
    | split | dsimp only
theorem light_unboxed (p : Description G) (seed i r) : Shape.Few (heavy (T := T)) 0 (unboxed (T := T) p seed i r) := by
  unfold unboxed
  repeat' first
    | with_reducible first | exact few_pure _ | exact few_fail | exact light_expand _ | exact light_test _ | exact light_need _ | exact light_check .. | exact light_unbox ..
    | exact light_H rfl
    | with_reducible first
      | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
      | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | refine light_all fun _ => ?_
    | split | dsimp only
theorem light_hostSign (seed c m rnd) : Shape.Few (heavy (T := T)) 0 (identitySign (G := G) seed c m rnd) := by
  unfold identitySign
  repeat' first
    | with_reducible first | exact few_pure _ | exact few_fail | exact light_expand _ | exact light_test _ | exact light_need _
    | exact light_H rfl
    | with_reducible first
      | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
      | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | refine light_all fun _ => ?_
    | split | dsimp only
theorem light_root (z : Root G) : Shape.Few (heavy (T := T)) 0 z.value := by cases z <;> exact light_H rfl
theorem light_trail (z : Trail G) : Shape.Few (heavy (T := T)) 0 z.value := by
  cases z; exacts [light_root _, few_then (light_root _) fun _ => light_H rfl, few_then (light_H rfl) fun _ => light_H rfl]
theorem light_away (seed) (x : Away G) : Shape.Few (heavy (T := T)) 0 (x.answer seed) := by
  cases x <;> simp only [Away.answer] <;>
  repeat' first
    | with_reducible first | exact few_pure _ | exact few_fail | exact light_expand _ | exact light_test _ | exact light_need _ | exact light_root _ | exact light_trail _ | exact light_hostSign ..
    | exact light_H rfl
    | with_reducible first
      | refine few_then ?_ fun _ => ?_ | refine few_ite (fun _ => ?_) fun _ => ?_ | refine few_mapM fun _ => ?_
      | refine few_forM fun _ => ?_ | refine few_discard ?_ | refine few_map ?_ | refine light_all fun _ => ?_
    | split | dsimp only
theorem light_tested (P : Public G) (l : List (PieceSet G × Key)) : Shape.Few (heavy (T := T)) 0 (tested P l) := by
  unfold tested; exact few_mapM fun _ => few_then (light_seedId ..) fun _ => few_pure _
theorem light_install (q : Party G) (P : Public G) (l : List (PieceSet G × Key)) : Law.Calls (heavy (T := T)) (Still.install q P l) 0 := by
  unfold Still.install
  refine calls_add (m := 0) (light_tested P l) fun o => ?_
  dsimp only
  split
  · exact Law.calls_map.2 (light_load ..)
  · exact calls_pure _
theorem light_text {i : Party G} {m : ℕ} {p : Y T α} (h : Shape.Few heavy 0 p) : Shape.Few costly 0 (text i m p) := by
  refine Law.calls_mono (calls_via (k := 1) (c' := costly) h fun z => ?_) (by omega)
  rcases z with x | _ | _ | _
  · cases x
    case draw a V n => cases n <;> first | exact Law.calls_map.2 (calls_one _) | exact calls_one _
    case dealDraw a n => cases n <;> exact Law.calls_map.2 (calls_one _)
    all_goals first | exact calls_call _ le_rfl | exact Law.calls_map.2 (calls_call _ le_rfl)
  all_goals exact calls_call _ le_rfl
theorem few_keep' {b : Prop} : Shape.Few (costly (T := T)) 0 (keep (T := T) b) := by
  unfold keep; split_ifs; exacts [few_pure _, few_mk (Law.calls_map.2 (calls_call _ le_rfl))]
theorem light_claim (s : Up T) (r g) : Shape.Few (costly (T := T)) 0 (claim s r g) := by
  unfold claim; split
  · exact few_then few_keep' fun _ => few_ite (fun _ => few_then (few_mk (calls_call _ le_rfl)) fun _ => few_pure _) fun _ => trivial
  · exact few_pure _
theorem light_upRecover (p : Description G) (i) (s : Up T) (r) : Still.Keygen.Shape.Few costly 0 (Still.Keygen.recover p i s r) := by
  unfold Still.Keygen.recover
  refine few_then (light_text (light_check ..)) fun g => few_then (light_claim ..) fun o => ?_
  cases o; exacts [few_then few_keep' fun _ => few_map (light_text (light_recover ..)), few_pure _]
theorem route_costly (i : Party G) (m : ℕ) (z : Ora T) : Law.Calls costly (route i m z) (1 * (heavy z).toNat) := by
  rcases z with x | _ | _ | _
  · cases x
    case draw a V n => cases n <;> first | exact Law.calls_map.2 (calls_one _) | exact calls_one _
    case dealDraw a n => cases n <;> exact Law.calls_map.2 (calls_one _)
    all_goals first | exact calls_call _ le_rfl | exact Law.calls_map.2 (calls_call _ le_rfl)
  all_goals exact calls_call _ le_rfl
theorem light_meets {i : Party G} (s : Up T) (P : Public G) (x : Still.Offer G) : Still.Keygen.Shape.Few costly 0 (meets i s P x) := by
  unfold meets
  have plain (y : Key) : Still.Keygen.Shape.Few (costly (T := T)) 0
      (text i 0 (do pure (some (decide (P.id x.1 = some (← seedId y P.sid x.1)))))) :=
    light_text (few_then (light_seedId ..) fun _ => few_pure _)
  split
  · exact plain _
  · split
    · split
      · exact plain _
      · exact few_pure _
    · exact few_pure _
theorem light_upAdopt (p : Description G) (i : Party G) (s : Up T) (r : RecoveryData G) (l : List (Still.Offer G)) :
    Still.Keygen.Shape.Few costly 0 (Still.Keygen.adopt p i s r l) := by
  unfold Still.Keygen.adopt
  refine few_then (light_text (light_check ..)) fun g => few_then (light_claim ..) fun o => ?_
  cases o
  · refine few_then few_keep' fun _ => few_map (few_lift ?_)
    exact Law.calls_mono (calls_via (k := 1) (c' := costly) (light_install ..) fun z => route_costly i 0 z) (by omega)
  · exact few_then (few_mapM fun x => light_meets ..) fun _ => few_pure _
theorem weighs_light {k : ℕ} (one : 1 ≤ k) {α : Type} {p : Mid T α} {n : ℕ} (h : Cost p n) (u : Law.Calls costly p 0) :
    Weighs (weight k) p (n * k) := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb) (u b hb)
  | ask x f ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from h.1)
    have c : costly x = false := by simpa using u.1
    have w : weight k x ≤ k := by
      cases x <;> first | cases c | skip
      case pub z => cases z <;> simp only [weight] <;> omega
      all_goals simp only [weight]; omega
    exact ⟨by rw [Nat.add_mul]; omega, fun r => (ih r (h.2 r) (by simpa using u.2 r)).mono
      (by simp only [Bool.toNat_true, Nat.add_sub_cancel, Nat.add_mul]; omega)⟩
end Rime.Estimates.Repair.Costs

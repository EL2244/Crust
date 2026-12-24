import Rime.Mldsa87.Proof.Costs.KeyBase
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Mldsa87.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Keygen.Shape
variable {G : Setting} {T : Signer G} {α ι : Type}
def heavy : Ora T → Bool | .h (.draw ..) | .h (.dealDraw ..) => true | _ => false
def costly : Keygen.Op T → Bool | .pub _ | .own .. | .request .. | .name .. | .quit => false | _ => true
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
theorem light_keyId (K sid) (i j : Party G) : Shape.Few (heavy (T := T)) 0 (keyId K sid i j) := few_then (light_H rfl) fun _ => few_pure _
theorem light_load (P : Public G) (i x) : Shape.Few (heavy (T := T)) 0 (Mldsa87.load P i x) := by
  unfold Mldsa87.load
  repeat' first
    | with_reducible first | exact few_pure _ | exact few_fail | exact light_expand _ | exact light_test _ | exact light_need _ | exact light_piece .. | exact light_keyId ..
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
theorem light_text {i : Party G} {m : ℕ} {p : Y T α} (h : Shape.Few heavy 0 p) : Shape.Few costly 0 (text i m p) := by
  refine Law.calls_mono (calls_via (k := 1) (c' := costly) h fun z => ?_) (by omega)
  rcases z with x | _ | _ | _
  · cases x
    case draw a V n => cases n <;> first | exact Law.calls_map.2 (calls_one _) | exact calls_one _
    case dealDraw a n => cases n <;> exact Law.calls_map.2 (calls_one _)
    all_goals first | exact calls_call _ le_rfl | exact Law.calls_map.2 (calls_call _ le_rfl)
  all_goals exact calls_call _ le_rfl
theorem light_upRecover (p : Description G) (i) (s : Up T) (r) : Shape.Few costly 0 (Keygen.recover p i s r) := by
  have q {β : Type} : Shape.Few costly 0 (quit : W T β) := few_mk (Law.calls_map.2 (calls_call _ le_rfl))
  unfold Keygen.recover
  refine few_then (light_text (light_check ..)) fun g => few_then ?_ fun o => ?_
  · unfold claim; split
    · exact few_then (by unfold keep; split_ifs; exacts [few_pure _, q]) fun _ =>
        few_ite (fun _ => few_then (few_mk (calls_call _ le_rfl)) fun _ => few_pure _) fun _ => trivial
    · exact few_pure _
  · cases o; exacts [few_then (by unfold keep; split_ifs; exacts [few_pure _, q]) fun _ => few_map (light_text (light_recover ..)), few_pure _]
theorem weighs_light {p : Mid T α} {n : ℕ} (h : Cost p n) (u : Law.Calls costly p 0) : Weighs weight p (n * width G) := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb) (u b hb)
  | ask x f ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from h.1)
    have c : costly x = false := by simpa using u.1
    have w : weight x ≤ width G := by
      have := width_small (G := G)
      cases x <;> first | cases c | skip
      case pub z => cases z <;> simp only [weight] <;> omega
      all_goals simp only [weight]; omega
    exact ⟨by rw [Nat.add_mul]; omega, fun r => (ih r (h.2 r) (by simpa using u.2 r)).mono
      (by simp only [Bool.toNat_true, Nat.add_sub_cancel, Nat.add_mul]; omega)⟩
end Rime.Mldsa87.Costs

import Rime.Estimates.Repair.Proof.Forgery.MoveKey
noncomputable section
namespace Rime.Estimates.Repair.Model.Shift
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} (h : Fin ρ.n)

theorem second_eq {a b : SecondEntry (setting ρ W) × W.identity.Sig} : ((mvSecond h a.1, a.2) = (mvSecond h b.1, b.2)) = (a = b) := by
  obtain ⟨⟨_, _⟩, _⟩ := a; obtain ⟨⟨_, _⟩, _⟩ := b; simp [mvSecond]
theorem third_eq {a b : ThirdEntry (setting ρ W)} : (moveThird h a = moveThird h b) = (a = b) := by
  cases a; cases b; simp [moveThird]
def mvStep (y : Message (setting ρ W) × Option (Run (setting ρ W))) : Message (setting ρ (counting W h)) × Option (Run (setting ρ (counting W h))) :=
  (mvMessage h y.1, y.2.map (mvInst h))
variable (p : Description (setting ρ W)) (s : Key) (i : Party (setting ρ W))
theorem step_one (a b m e) : Plain.step (T := signer ρ (counting W h)) (mvParams h p) s i (.one a b m) (.one e) =
    mvStep h <$> up h (Plain.step p s i (.one a b m) (.one e)) := by
  simp only [Plain.step, up_bind, up_pure, up_test, up_all, view_up, sign_up, fm_bind, fm_pure]
  rfl
theorem step_two (a b c d m e) : Plain.step (T := signer ρ (counting W h)) (mvParams h p) s i (.two a b c d (mvSecond h m.1, m.2))
      (.two fun j => (mvSecond h (e j).1, (e j).2)) =
    mvStep h <$> up h (Plain.step p s i (.two a b c d m) (.two e)) := by
  simp only [Plain.step, up_bind, up_pure, up_test, up_ite, up_all, up_mapM, up_expand, view_up, piece_up, payload_up, seedId_up,
    fm_bind, fm_pure, fm_ite, second_eq]
  rfl
theorem step_three (a b c d e₁ r t u m e l) :
    Plain.step (T := signer ρ (counting W h)) (mvParams h p) s i (.three a b c d e₁ r t u (moveThird h m))
      (.three (fun j => moveThird h (e j)) l) =
    mvStep h <$> up h (Plain.step p s i (.three a b c d e₁ r t u m) (.three e l)) := by
  simp only [Plain.step, Run.step, up_bind, up_pure, up_test, up_ite, up_map, up_all, up_mapM, view_up, fm_bind, fm_pure, fm_ite,
    third_eq, mvEntry_three]
  rfl
theorem step_four (a b c d r t e₃ u g m e) :
    Plain.step (T := signer ρ (counting W h)) (mvParams h p) s i (.four a b c d r t (fun j => moveThird h (e₃ j)) u g m) (.four e) =
    mvStep h <$> up h (Plain.step p s i (.four a b c d r t e₃ u g m) (.four e)) := by
  simp only [Plain.step, up_bind, up_pure, up_test, up_elim, discard_load, up_mapM, view_up, unbox_up, sign_up, fm_bind, fm_pure]
  iterate 7 refine bind_eq rfl fun _ => ?_
  refine bind_eq (congrArg (List.mapM · _) (funext fun C => ?_)) fun _ => rfl
  rw [show dealer (G := setting ρ (counting W h)) C = dealer (G := setting ρ W) C from rfl]
  cases dealer (G := setting ρ W) C
  · rfl
  · simp only [up_ite]; rfl
theorem step_up (a : Run (setting ρ W)) (r : Reply (setting ρ W)) :
    Plain.step (T := signer ρ (counting W h)) (mvParams h p) s i (mvInst h a) (moveReply h r) = mvStep h <$> up h (Plain.step p s i a r) := by
  cases a <;> cases r <;> first
    | exact step_one .. | exact step_two .. | exact step_three .. | exact step_four .. | rfl
end Rime.Estimates.Repair.Model.Shift

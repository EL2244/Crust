import Rime.Mldsa87.Proof.Adaptive.MoveKey
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} (cs : Finset (Fin ρ.n) × Fin ρ.n)

theorem second_eq {a b : SecondEntry (setting ρ W) × W.identity.Sig} : ((mvSecond cs a.1, a.2) = (mvSecond cs b.1, b.2)) = (a = b) := by
  obtain ⟨⟨_, _⟩, _⟩ := a; obtain ⟨⟨_, _⟩, _⟩ := b; simp [mvSecond]
theorem third_eq {a b : ThirdEntry (setting ρ W)} : (moveThird cs a = moveThird cs b) = (a = b) := by
  cases a; cases b; simp [moveThird]
def mvStep (y : Message ρ W × Option (Run (setting ρ W))) : Message ρ (recast W cs) × Option (Run (setting ρ (recast W cs))) :=
  (mvSent cs y.1, y.2.map (mvInst cs))
variable (x : Tests) (p : Description (setting ρ W)) (s : Key) (i : Party (setting ρ W))
theorem round_one (a b m e) : round x (mvParams cs p) s i (.one a b m) (.one e) =
    mvStep cs <$> up cs (round x p s i (.one a b m) (.one e)) := by
  simp only [round, up_bind, up_pure, up_test, up_ite, up_all, view_up, sign_up, fm_bind, fm_pure, fm_ite]
  rfl
theorem round_two (a b c d m e) : round x (mvParams cs p) s i (.two a b c d (mvSecond cs m.1, m.2))
      (.two fun j => (mvSecond cs (e j).1, (e j).2)) =
    mvStep cs <$> up cs (round x p s i (.two a b c d m) (.two e)) := by
  simp only [round, up_bind, up_pure, up_test, up_ite, up_all, up_mapM, up_expand, view_up, piece_up, payload_up, keyId_up,
    fm_bind, fm_pure, fm_ite, second_eq]
  rfl
theorem round_three (a b c d e₁ r t u m e l) : round x (mvParams cs p) s i (.three a b c d e₁ r t u (moveThird cs m))
      (.three (fun j => moveThird cs (e j)) l) =
    mvStep cs <$> up cs (round x p s i (.three a b c d e₁ r t u m) (.three e l)) := by
  simp only [round, up_bind, up_pure, up_test, up_ite, up_map, up_mapM, view_up, fm_bind, fm_pure, fm_ite, third_eq]
  rfl
theorem bind_eq {G : Setting} {T : Signer G} {α β : Type} {p p' : Y T α} {f f' : α → Y T β} (e : p = p') (e' : ∀ a, f a = f' a) :
    p >>= f = p' >>= f' := by rw [e, funext e']
theorem discard_load (P : Public (setting ρ W)) (k : List Key) :
    up cs (discard (load P i k)) = discard (load (T := signer ρ (recast W cs)) (mvPublic cs P) i k) := by
  rw [load_up, up_discard]; simp only [discard, map_const, Function.comp, Functor.map_map]
theorem round_four (a b c d r t e₃ u g m e) :
    round x (mvParams cs p) s i (.four a b c d r t (fun j => moveThird cs (e₃ j)) u g m) (.four e) =
    mvStep cs <$> up cs (round x p s i (.four a b c d r t e₃ u g m) (.four e)) := by
  simp only [round, up_bind, up_pure, up_test, up_elim, discard_load, up_mapM, view_up, unbox_up, sign_up, fm_bind, fm_pure]
  iterate 8 refine bind_eq rfl fun _ => ?_
  refine bind_eq (congrArg (List.mapM · _) (funext fun C => ?_)) fun _ => rfl
  rw [show dealer (G := setting ρ (recast W cs)) C = dealer (G := setting ρ W) C from rfl]
  cases dealer (G := setting ρ W) C
  · rfl
  · simp only [up_ite]; rfl
theorem round_up (a : Run (setting ρ W)) (r : Reply (setting ρ W)) :
    round x (mvParams cs p) s i (mvInst cs a) (moveReply cs r) = mvStep cs <$> up cs (round x p s i a r) := by
  cases a <;> cases r <;> first
    | exact round_one .. | exact round_two .. | exact round_three .. | exact round_four .. | rfl
end Rime.Mldsa87.MaskedForm.Model.Adaptive.Moves

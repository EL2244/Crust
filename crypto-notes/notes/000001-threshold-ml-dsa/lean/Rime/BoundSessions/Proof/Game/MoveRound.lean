import Rime.BoundSessions.Proof.Game.MoveKey
import Rime.BoundSessions.Proof.Game.Sessions.MoveRound
namespace Rime.BoundSessions.Model
export Rime.Model (Tests setting moveThird counting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Moves

end Rime.BoundSessions.Model.Moves
noncomputable section
namespace Rime.BoundSessions.Model.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} (h : Fin ρ.n)

def mvStep (y : _root_.Rime.BoundSessions.Model.Message ρ W × Option (Run (setting ρ W))) : _root_.Rime.BoundSessions.Model.Message ρ (counting W h) × Option (Run (setting ρ (counting W h))) :=
  (mvSent h y.1, y.2.map (mvInst h))
variable (x : Tests) (p : Description (setting ρ W)) (s : Key) (i : Party (setting ρ W))
theorem round_one (a b m e) : round x (mvParams h p) s i (.one a b m) (.one e) =
    mvStep h <$> up h (round x p s i (.one a b m) (.one e)) := by
  simp only [round, up_bind, up_pure, up_test, up_ite, up_all, view_up, sign_up, fm_bind, fm_pure, fm_ite]
  rfl
theorem round_two (a b c d m e) : round x (mvParams h p) s i (.two a b c d (mvSecond h m.1, m.2))
      (.two fun j => (mvSecond h (e j).1, (e j).2)) =
    mvStep h <$> up h (round x p s i (.two a b c d m) (.two e)) := by
  simp only [round, up_bind, up_pure, up_test, up_ite, up_all, up_mapM, up_expand, view_up, piece_up, payload_up, keyId_up,
    fm_bind, fm_pure, fm_ite, second_eq]
  rfl
theorem round_three (a b c d e₁ r t u m e l) : round x (mvParams h p) s i (.three a b c d e₁ r t u (moveThird h m))
      (.three (fun j => moveThird h (e j)) l) =
    mvStep h <$> up h (round x p s i (.three a b c d e₁ r t u m) (.three e l)) := by
  simp only [round, up_bind, up_pure, up_test, up_ite, up_map, up_mapM, view_up, fm_bind, fm_pure, fm_ite, third_eq]
  rfl
theorem bind_eq {G : Setting} {T : Signer G} {α β : Type} {p p' : Y T α} {f f' : α → Y T β} (e : p = p') (e' : ∀ a, f a = f' a) :
    p >>= f = p' >>= f' := by rw [e, funext e']
theorem discard_load (P : Public (setting ρ W)) (k : List Key) :
    up h (discard (load P i k)) = discard (load (T := signer ρ (counting W h)) (mvPublic h P) i k) := by
  rw [load_up, up_discard]; simp only [discard, map_const, Function.comp, Functor.map_map]
theorem mv_ofFour (l : List Seed) : mvEntry (W := W) h (Entry.ofFour l) = Entry.ofFour l := by
  simp only [Entry.ofFour]
  split_ifs <;> rfl
theorem round_four (a b c d r t e₃ u g m e) :
    round x (mvParams h p) s i (.four a b c d r t (fun j => moveThird h (e₃ j)) u g m) (.four e) =
    mvStep h <$> up h (round x p s i (.four a b c d r t e₃ u g m) (.four e)) := by
  simp only [round, up_bind, up_pure, up_test, up_elim, discard_load, up_mapM, view_up, unbox_up, sign_up, fm_bind, fm_pure,
    mv_ofFour]
  iterate 8 refine bind_eq rfl fun _ => ?_
  refine bind_eq (congrArg (List.mapM · _) (funext fun C => ?_)) fun _ => rfl
  rw [show dealer (G := setting ρ (counting W h)) C = dealer (G := setting ρ W) C from rfl]
  cases dealer (G := setting ρ W) C
  · rfl
  · simp only [up_ite]; rfl
theorem round_up (a : Run (setting ρ W)) (r : Reply (setting ρ W)) :
    round x (mvParams h p) s i (mvInst h a) (_root_.Rime.BoundSessions.Model.moveReply h r) = mvStep h <$> up h (round x p s i a r) := by
  cases a <;> cases r <;> first
    | exact round_one .. | exact round_two .. | exact round_three .. | exact round_four .. | rfl
end Rime.BoundSessions.Model.Moves

import Rime.Model.Game
import Rime.Proof.Shake.TurnCode
open Rime.Model
noncomputable section
namespace Rime.Shake
open Classical Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {Z : Type} {V : Z → Type} {r r' : (z : Ora (signer ρ W)) → Prog Z V z.Ans}
theorem Agree.sign (h : Agree r r') (seed c m rnd) : Tw r r' (Model.identitySign seed c m rnd) (Model.identitySign seed c m rnd) :=
  (h.H _ trivial).bind fun _ => .need _
namespace Twins
variable {p q : Description (setting ρ W)} (h : Twins r r' p q) (x : Tests) (seed : Key) (i : Party (setting ρ W))
include h
theorem round1 : Tw r r' (Model.round1 p seed i) (Model.round1 q seed i) := by
  unfold Model.round1
  repeat' first
    | with_reducible first
      | exact .pure _ | exact .fail | exact h.pid | exact h.H _ trivial | exact h.expand _ | exact .test _ | exact .need _ | exact .sample _
      | exact h.piece .. | exact h.keyId .. | exact h.payload .. | exact h.view .. | exact h.load .. | exact h.unbox .. | exact h.sign ..
      | apply Tw.bind | apply Tw.ite | apply Tw.mapM | apply Tw.all | apply Tw.discard | apply Tw.map | apply Tw.elim | intro _
    | split | dsimp only
theorem one (a b c e) : Tw r r' (Model.round x p seed i (.one a b c) (.one e)) (Model.round x q seed i (.one a b c) (.one e)) := by
  simp only [Model.round]
  repeat' first
    | with_reducible first
      | exact .pure _ | exact .fail | exact h.pid | exact h.H _ trivial | exact h.expand _ | exact .test _ | exact .need _ | exact .sample _
      | exact h.piece .. | exact h.keyId .. | exact h.payload .. | exact h.view .. | exact h.load .. | exact h.unbox .. | exact h.sign ..
      | apply Tw.bind | apply Tw.ite | apply Tw.mapM | apply Tw.all | apply Tw.discard | apply Tw.map | apply Tw.elim | intro _
    | split | dsimp only
theorem two (a b c d f e) :
    Tw r r' (Model.round x p seed i (.two a b c d f) (.two e)) (Model.round x q seed i (.two a b c d f) (.two e)) := by
  have v (j) : W.identity.verify (p.keys j) = W.identity.verify (q.keys j) := h.verify j
  simp only [Model.round, v]
  repeat' first
    | with_reducible first
      | exact .pure _ | exact .fail | exact h.pid | exact h.H _ trivial | exact h.expand _ | exact .test _ | exact .need _ | exact .sample _
      | exact h.piece .. | exact h.keyId .. | exact h.payload .. | exact h.view .. | exact h.load .. | exact h.unbox .. | exact h.sign ..
      | apply Tw.bind | apply Tw.ite | apply Tw.mapM | apply Tw.all | apply Tw.discard | apply Tw.map | apply Tw.elim | intro _
    | split | dsimp only
theorem three (a b c d f g k l m e u) : Tw r r' (Model.round x p seed i (.three a b c d f g k l m) (.three e u))
    (Model.round x q seed i (.three a b c d f g k l m) (.three e u)) := by
  simp only [Model.round]
  repeat' first
    | with_reducible first
      | exact .pure _ | exact .fail | exact h.pid | exact h.H _ trivial | exact h.expand _ | exact .test _ | exact .need _ | exact .sample _
      | exact h.piece .. | exact h.keyId .. | exact h.payload .. | exact h.view .. | exact h.load .. | exact h.unbox .. | exact h.sign ..
      | apply Tw.bind | apply Tw.ite | apply Tw.mapM | apply Tw.all | apply Tw.discard | apply Tw.map | apply Tw.elim | intro _
    | split | dsimp only
theorem four (a b c d f g k l m n e) : Tw r r' (Model.round x p seed i (.four a b c d f g k l m n) (.four e))
    (Model.round x q seed i (.four a b c d f g k l m n) (.four e)) := by
  simp only [Model.round]
  repeat' first
    | with_reducible first
      | exact .pure _ | exact .fail | exact h.pid | exact h.H _ trivial | exact h.expand _ | exact .test _ | exact .need _ | exact .sample _
      | exact h.piece .. | exact h.keyId .. | exact h.payload .. | exact h.view .. | exact h.load .. | exact h.unbox .. | exact h.sign ..
      | apply Tw.bind | apply Tw.ite | apply Tw.mapM | apply Tw.all | apply Tw.discard | apply Tw.map | apply Tw.elim | intro _
    | split | dsimp only
theorem round (a e) : Tw r r' (Model.round x p seed i a e) (Model.round x q seed i a e) := by
  cases a <;> cases e <;> first | exact .fail | exact h.one .. | exact h.two .. | exact h.three .. | exact h.four ..
end Twins
end Rime.Shake

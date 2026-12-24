import Rime.Proof.KeyGeneration.ShellSpec
import Rime.Proof.Shake.TurnCode
noncomputable section
namespace Rime.Shake
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
variable {G : Setting} {T : Signer G} {Z : Type} {V : Z → Type} {r r' : (z : Ora T) → Prog Z V z.Ans}
theorem Agree.hostSign (h : Agree r r') (seed c m rnd) : Tw r r' (identitySign seed c m rnd) (identitySign seed c m rnd) :=
  (h.H _ trivial).bind fun _ => .bind (.need _) fun _ => .bind (.test _) fun _ => .pure _
theorem Agree.spill (h : Agree r r') (i : Party G) (a : Run G) (e) : Tw r r' (a.spill i e) (a.spill i e) := by
  cases a <;> cases e <;> simp only [Run.spill] <;>
  repeat' first
    | with_reducible first
      | exact .pure _ | exact .fail | exact h.H _ trivial | exact h.expand _ | exact .test _ | exact .need _ | exact .sample _
      | exact h.piece .. | exact h.keyId .. | exact h.payload .. | exact h.view .. | exact h.load .. | exact h.unbox ..
      | apply Tw.bind | apply Tw.ite | apply Tw.mapM | apply Tw.all | apply Tw.discard | apply Tw.map | apply Tw.elim | intro _
    | split | dsimp only
namespace Twins
variable {p q : Description G} (h : Twins r r' p q) (seed : Key) (i : Party G)
include h
theorem start : Tw r r' (Rime.start p seed i) (Rime.start q seed i) := by
  unfold Rime.start
  repeat' first
    | with_reducible first
      | exact .pure _ | exact .fail | exact h.pid | exact h.H _ trivial | exact h.expand _ | exact .test _ | exact .need _ | exact .sample _
      | exact h.piece .. | exact h.keyId .. | exact h.payload .. | exact h.view .. | exact h.load .. | exact h.unbox .. | exact h.hostSign ..
      | apply Tw.bind | apply Tw.ite | apply Tw.mapM | apply Tw.all | apply Tw.discard | apply Tw.map | apply Tw.elim | intro _
    | split | dsimp only
theorem step (a : Run G) (e) : Tw r r' (a.step p seed i e) (a.step q seed i e) := by
  cases a <;> cases e <;> simp only [Run.step, h.verify] <;>
  repeat' first
    | with_reducible first
      | exact .pure _ | exact .fail | exact h.pid | exact h.H _ trivial | exact h.expand _ | exact .test _ | exact .need _ | exact .sample _
      | exact h.piece .. | exact h.keyId .. | exact h.payload .. | exact h.view .. | exact h.load .. | exact h.unbox .. | exact h.hostSign ..
      | apply Tw.bind | apply Tw.ite | apply Tw.mapM | apply Tw.all | apply Tw.discard | apply Tw.map | apply Tw.elim | intro _
    | split | dsimp only
theorem reach (a b c d f g k l m e) : Tw r r' (Shell.reach p i a b c d f g k l m e) (Shell.reach q i a b c d f g k l m e) := by
  unfold Shell.reach
  repeat' first
    | with_reducible first
      | exact .pure _ | exact .fail | exact h.pid | exact h.H _ trivial | exact h.expand _ | exact .test _ | exact .need _ | exact .sample _
      | exact h.piece .. | exact h.keyId .. | exact h.payload .. | exact h.view .. | exact h.load .. | exact h.unbox .. | exact h.hostSign ..
      | apply Tw.bind | apply Tw.ite | apply Tw.mapM | apply Tw.all | apply Tw.discard | apply Tw.map | apply Tw.elim | intro _
    | split | dsimp only
theorem plan (a : Run G) (e) : Tw r r' (Shell.plan p i a e) (Shell.plan q i a e) := by
  cases a <;> cases e <;> simp only [Shell.plan] <;>
  repeat' first
    | with_reducible first
      | exact .pure _ | exact .fail | exact h.pid | exact h.H _ trivial | exact h.expand _ | exact .test _ | exact .need _ | exact .sample _
      | exact h.piece .. | exact h.keyId .. | exact h.payload .. | exact h.view .. | exact h.load .. | exact h.unbox .. | exact h.hostSign .. | exact h.reach .. | exact h.step ..
      | apply Tw.bind | apply Tw.ite | apply Tw.mapM | apply Tw.all | apply Tw.discard | apply Tw.map | apply Tw.elim | intro _
    | split | dsimp only
theorem seals (x) : Tw r r' (Shell.seals p x) (Shell.seals q x) := by
  unfold Shell.seals
  repeat' first
    | with_reducible first
      | exact .pure _ | exact .fail | exact h.pid | exact h.H _ trivial | exact h.expand _ | exact .test _ | exact .need _ | exact .sample _
      | exact h.piece .. | exact h.keyId .. | exact h.payload .. | exact h.view .. | exact h.load .. | exact h.unbox .. | exact h.hostSign ..
      | apply Tw.bind | apply Tw.ite | apply Tw.mapM | apply Tw.all | apply Tw.discard | apply Tw.map | apply Tw.elim | intro _
    | split | dsimp only
end Twins
end Rime.Shake

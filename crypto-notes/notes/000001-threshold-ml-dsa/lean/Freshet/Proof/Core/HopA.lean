import Freshet.Proof.Core.HopD
import Freshet.Proof.Tools.RC
import Freshet.Proof.Core.Events
/-! # The core game with the reductions' draws at each showing

The core game draws a nonce when a slot is shown. The game here also draws what the reductions draw then, 64 random bytes
and a private answer, and reads `H` at the key, and uses none of it. That changes no probability. -/
noncomputable section
namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Classical Finset Function
variable (S : Signer)

/-- The core signer's steps, with the reductions' draws at each showing. -/
def step' (a : Rho × Mat) : (x : Move S.X S.Off) → State S → Prg (x.Reply × State S)
  | .show k g, st => match st.t, st.slots k with
    | some t, none => if k < S.cap then showPre S a t >>= fun c =>
        pure (some (S.form (image a.2 (rotP g c.2.1))), { st with slots := update st.slots k (some ⟨c.2.1, g, none, false⟩) })
      else pure (none, st)
    | _, _ => pure (none, st)
  | x, st => step S a x st

/-- The core game with these steps, and the end predicate `E`. -/
def game' (E : (ℕ → Option Slot) → Bytes × Salt × Sig → Prop) (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample S.share
  let r ← (𝒜 a).serve (step' S a) ⟨s, none, 0, fun _ => none⟩
  winsE E a r.1 r.2
variable {S}

/-- **Hop A.** The draws that nothing reads change no probability. -/
theorem pr_game_eq' (E : (ℕ → Option Slot) → Bytes × Salt × Sig → Prop) (𝒜 : Adversary S) :
    Pr (gameE S E 𝒜) = Pr (game' S E 𝒜) := by
  rw [pr_eq, pr_eq]
  refine congrArg ENNReal.toReal ?_
  unfold gameE game'
  rw [oddsAt_sample, oddsAt_sample]
  refine congrArg _ (funext fun a => ?_)
  rw [oddsAt_sample, oddsAt_sample]
  refine congrArg _ (funext fun s => ?_)
  refine oddsAt_serve_congr (fun x st G T => ?_) (𝒜 a) _ (fun r => winsE E a r.1 r.2) _
  cases x with
  | «show» k g =>
    simp only [step, step']
    rcases ht : st.t with _ | t
    · rfl
    rcases hs : st.slots k with _ | e
    · by_cases hk : k < S.cap
      · simp only [if_pos hk, showPre, LawfulMonad.bind_assoc, pure_bind]
        rw [oddsAt_of_same (Prog.Same.sample_const _ _)]
        rw [oddsAt_sample, oddsAt_sample]
        refine congrArg _ (funext fun y => ?_)
        rw [oddsAt_unread]
        exact (oddsAt_of_same (Prog.Same.sample_const _ _) _).symm
      · simp [hk]
    · rfl
  | hash y => rfl
  | key r o => rfl
  | bind k msg w1 => rfl
  | answer k => rfl
end Freshet.Core.Games

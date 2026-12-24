import Ml87.ShortLived.Statement.Many
import Ml87.Common.Tools.Prog
-- A copy of `ShortLived.Witness.Many` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A witness for the game of many signers

An adversary of the one-signer game, played at the first signer, wins the game of many signers exactly as often. So that
game can be played and won as the one-signer game can. -/
noncomputable section
namespace ShortLived.Witness
open Common Classical Function
variable (S : Signer)

/-- It makes one signer and plays the adversary there. -/
def atFirst (𝒜 : Adversary S) : Many.Adversary S := fun a => do
  let _ ← call (R := Many.Move.Reply) .new
  (0, ·) <$> (𝒜 a).via fun m => call (R := Many.Move.Reply) (.signer 0 m)
def OneAmongMany : Prop := ∀ (S : Signer) (U : ℕ) (𝒜 : Adversary S), Many.chance S (U + 1) (atFirst S 𝒜) = chance S 𝒜

def only (st : State S) : Many.Signers S := ⟨update (fun _ => none) 0 (some st), 1⟩
theorem serve_first {α : Type} (U : ℕ) (a : Rho × Mat) (p : Prog (Move S.X S.Off) Move.Reply α) (st : State S) :
    (p.via fun m => call (R := Many.Move.Reply) (.signer 0 m)).serve (Many.step S U a) (only S st) =
      (fun r => (r.1, only S r.2)) <$> p.serve (step S a) st := by
  induction p generalizing st with
  | ret x => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b st)
  | ask x f ih =>
    have e : Many.step S U a (.signer 0 x) (only S st) = (fun r => (r.1, only S r.2)) <$> step S a x st := by
      simp only [Many.step, only, update_self, update_idem]
    show Many.step S U a (.signer 0 x) (only S st) >>= (fun r => Prog.serve _ (Prog.via _ (f r.1)) r.2) =
      _ <$> (step S a x st >>= fun r => Prog.serve _ (f r.1) r.2)
    rw [e, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem oneAmongMany : OneAmongMany := fun S U 𝒜 => by
  unfold Many.chance chance Many.game game
  refine congrArg Pr (congrArg _ (funext fun a => ?_))
  have e : Many.step S (U + 1) a .new ⟨fun _ => none, 0⟩ =
      sample S.share >>= fun s => pure (some 0, only S ⟨s, none, 0, fun _ => none⟩) := by
    simp only [Many.step, only, Nat.zero_lt_succ, if_true]
  simp only [atFirst, serve_seq, serve_call, e, LawfulMonad.bind_assoc, pure_bind, map_eq_pure_bind, serve_first, serve_pure]
  refine congrArg _ (funext fun s => congrArg _ (funext fun r => ?_))
  simp only [Many.wins, only, update_self, Option.bind_some]
end ShortLived.Witness

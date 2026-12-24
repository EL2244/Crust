import Rime.BoundSessions.Proof.Agreement.KeyCountGame
import Rime.BoundSessions.Proof.KeyGeneration.Seed
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (calls leaves_mono leaves_via via_each via_ite via_via)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Cell Cell.law W answer base priv partyOf)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Seed
export Rime.Keygen.Seed (serve_rel via_self)
end Rime.BoundSessions.Agreement.Keygen.Seed
namespace Rime.BoundSessions.Agreement.Keygen.Seed
export Rime.BoundSessions.Keygen.Seed (answer_keeps answer_put put party)
end Rime.BoundSessions.Agreement.Keygen.Seed
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Agreement.Keygen.Seed
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G}

def played {Z : Type} {V : Z → Type} (c : Event) (att : (z : Ora T) → Prog Z V z.Ans) (hon : Party G → (z : Ora T) → Prog Z V z.Ans)
    (A : Attacker T) : Prog Z V Bool :=
  play (do let xi ← each G.n fun i => if Honest i then some <$> hon i (.h (.identity 0)) else pure none
           let vk := fun i => (xi i).map fun x : Key => (G.W.identity.gen x).1
           pure (vk, (⟨0, vk, none, [], [], [], fun _ => T.empty, []⟩ : State T)))
    (fun x s => (BoundSessions.answer x s).via (if x.isOra then att else hon (partyOf s x))) (fun f s => (ending T c f s).via att) A
theorem played_via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (r : (z : Z) → Prog Z' V' (V z)) (c : Event) att hon (A : Attacker T) :
    (played c att hon A).via r = played c (fun z => (att z).via r) (fun i z => (hon i z).via r) A := by
  unfold played; rw [via_play]; congr 1
  · simp only [Hop.via_bind, via_each, via_ite, Hop.via_map, Hop.via_pure]
  · funext x s; rw [via_via]; split_ifs <;> rfl
  · funext f s; rw [via_via]
theorem seeded_played (c : Event) (A : Attacker T) :
    (seeded T c).chance A = (lazy (laws Ora.law Cell.law) (played c base priv A) (fun _ => none) true).toReal := by
  rw [seeded, chance_on]
  exact congrArg (fun l => (lazy _ (play _ _ l A) _ true).toReal) (funext₂ fun f s => congrArg (Prog.via base) (raise_lower _))
theorem game_played (c : Event) (A : Attacker T) : (game T c).play A =
    sample (unif (Party G → Key)) >>= fun g => played c call (fun i => put (g i)) A := by
  unfold Game.play game
  simp only [raise_lower]
  refine congrArg (Prog.draw _) (funext fun g => ?_)
  show (each G.n _ >>= _) >>= _ = played c call _ A
  unfold played play
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine congrArg₂ _ rfl (funext fun xi => ?_)
  refine serve_rel (party g) (fun s => s.seed = 0) (fun x s z => ⟨?_, leaves_via _ ?_⟩) (fun a s => (via_self _).symm) _
    ⟨0, _, none, [], [], [], _, []⟩ rfl
  · by_cases o : x.isOra
    · cases x <;> first | rfl | cases o
    · rw [if_neg o]; exact answer_put g x s z o
  · exact leaves_mono (answer_keeps x s) fun _ h => h.trans z
end Rime.BoundSessions.Agreement.Keygen.Seed

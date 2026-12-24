import Rime.BoundSessions.Proof.Agreement.Join
import Rime.BoundSessions.Proof.Agreement.Sessions.Top
import Rime.BoundSessions.Proof.Bound.Bound
import Rime.BoundSessions.Proof.KeyGeneration.Top
import Rime.BoundSessions.Proof.Sessions.Fit
import Rime.BoundSessions.Statement.Agreement
noncomputable section
namespace Rime.BoundSessions.Agreement
open Classical Shared.Games Shared.GamesRime Common
theorem dealt_eq {G : Setting} (T : Signer G) (C' : PieceSet G) :
    dealt T .apart C' = Sessions.ending T (Sessions.Apart G) C' := by
  unfold dealt Sessions.ending dealtGame
  congr 1; funext o s
  rcases s with ⟨_, _, _, _, _, _, _ | _, _ | g, _, _⟩ <;> simp [verdict] <;> rfl
theorem agrees : Agrees := fun ρ hρ W C' ld f A v N p b n => by
  have fit := BoundSessions.fit hρ f
  refine (Keygen.bound.1 _ _ .apart C' ld _ A v N fit p b n).trans (Keygen.bound.2 _ _ .apart C' ld _ A v N _ _ p fun r _ => ?_)
  obtain ⟨reads, Inv, -, -, s, s'⟩ := Keygen.claims.2.2.1 _ (Masked.signer ρ W) C' ld _ r fit
  obtain ⟨-, n'⟩ := Bound.pass tools ⟨(⟨fun _ => none, none, [], [], [], none, none, [], fun _ => (Masked.signer ρ W).empty, []⟩,
    Rime.Keygen.Data.box (Masked.signer ρ W) ⟨0, 0, 0, none, none, [], none, none⟩, fun _ => (W.identity.gen 0).1)⟩ reads s s' b n
  rw [one_mul] at n'
  rw [dealt_eq]
  exact Sessions.agrees ρ W C' _ _ n'
theorem claims : Sessions.Claims ∧ Agrees := ⟨Sessions.claims, agrees⟩
end Rime.BoundSessions.Agreement

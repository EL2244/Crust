import Rime.BoundSessions.Witness.All
import Rime.Proof.IdentityClaims
/-! # Bound sessions: the caps and the premise on the identity signer hold together with a win -/
noncomputable section
namespace Rime.BoundSessions.Model.Wit
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Live
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff path_map_iff chance_pos)
open Rime.Live.Sign.M (F)
/-- The caps of the bound with numbers hold, the identity signer never gives up, and an adversary that makes no oracle
call wins with a probability above 0. -/
def CappedWins : Prop := InToyWorlds fun ρ W Φ x => (Model.Closed.Capped W ∧ Model.Identity.Rarely W.identity 0) ∧ ∀ least weak,
  ∃ (A : Player Φ (Output ρ W)) (N : ℕ), (∀ i, Law.Calls Sum.isLeft (A i) 0) ∧ Sends Sum.isLeft A N ∧
    0 < chance x Φ (counts ρ) least weak A
theorem cappedWins : CappedWins := by
  refine each_of fun ρ hρ C h few hh Φ g fo x => ⟨⟨⟨(by norm_num : 99 ≤ 2 ^ 64), (by norm_num : 99 ≤ 2 ^ 94), (by norm_num : 99 ≤ 2 ^ 68),
    (by norm_num : 99 ≤ 2 ^ 64)⟩, le_rfl, fun _ _ _ _ => by simp [Rime.Live.toyScheme]⟩, fun least weak => ?_⟩
  obtain ⟨y, d⟩ := encoded false zero_small (η := fun _ => false) (by simp)
  let l := keyPlay C h (F ρ) ++ []; let p := player Φ l (out C h false y) (vk0 C h _)
  have z : p.Calls Sum.isLeft 0 := sender_calls _ _
  have law {Q α : Type} {R : Q → Type} {m : Q → Bool} {q : Prog Q R α} {n} (k : q.Calls m n) : Law.Calls m q n := by
    induction q generalizing n with
    | ret a => trivial
    | draw q f ih => exact fun b _ => ih b (k b)
    | ask x f ih => exact ⟨k.1, fun r => ih r (k.2 r)⟩
  have sends : Law.Calls (!Sum.isLeft ·) p (sent Φ l).length := by
    have back {Q α β γ : Type} {R : Q → Type} {m : Q → Bool} (f : α → β) (f' : α → γ) (q : Prog Q R α) (n) :
        Law.Calls m (f <$> q) n → Law.Calls m (f' <$> q) n := by
      induction q generalizing n with
      | ret a => exact id
      | draw q f ih => exact fun k b m => ih b _ (k b m)
      | ask x f ih => exact fun k => ⟨k.1, fun r => ih r _ (k.2 r)⟩
    exact back _ _ _ _ (Bound.script_calls (!Sum.isLeft ·) () (sent Φ l))
  obtain ⟨go, t⟩ := face_goes (x := x) (K := fun _ => empty) (L := []) hρ fo (.nil _)
  refine ⟨fun _ => p, (sent Φ l).length, fun _ => law z, fun _ => sends, chance_pos fo.support ⟨_, (_, _), fo.first _ first_path, ?_,
    (?_ : Lifted.OneH.Live.Path g ((final (counts ρ) least weak (out C h false y, 0) (now (fun _ => empty) [])).via Φ.text) true)⟩⟩
  · rw [serve_map]; exact path_map_iff.2 ⟨_, sender_path _ _ (vk0 C h _) (goes_host go), rfl⟩
  · rw [final_eq]
    refine t _ _ _ _ _ _root_.Rime.BoundSessions.Model.Wit.plain_zero (tested_path d zero_small ?_ (within hh least (by simp) (by simp) (by simp)) (Nat.zero_le _))
    cases weak
    · rintro ⟨_, _, _, ⟨_, _, m⟩, -⟩; cases m
    · intro _ _ _ m; cases m
end Rime.BoundSessions.Model.Wit

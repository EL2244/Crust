import Rime.Statement
import Rime.Witness.Game
/-! # Rime: the premises of the statement can be met

At each of the 30 rows, with its own K or fewer attempts, and for each corrupt set of fewer than T parties, a world with toy primitives meets Premises, Capped and GivesUp at δ = 0, with an adversary that wins with a
probability above 0. It wins by luck on the oracles. The witness shows no rate, no right side under 1 and nothing on the
real primitives. Witness.Met adds the free choices and a quantum adversary. -/
open Rime.Bound Rime.Model Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff path_map_iff chance_pos tally_in tally_out)
open Rime.Live.Sign (chal byte msgOf)
open Rime.Live.Sign.M (F)
/-- Premises, Capped and GivesUp hold together with a win of positive probability. -/
def PremisesMet : Prop := ∀ ρ ∈ liveRows, ∀ (C : Finset (Fin ρ.n)) (h : Fin ρ.n), #C < ρ.t → h ∉ C →
  ∃ (W : World ρ.n) (U : _) (i : _) (w : _) (k : _), W.C = C ∧ Premises (W := W) U i w k ∧ Capped W ∧ GivesUp W 0 ∧
    ∀ fewest weak,
    ∃ (A : Adversary w) (qM : ℕ), Rime.Calls A 0 ∧ Rime.Moves A qM ∧ 0 < forgeChance w k fewest weak A
theorem capped_wins : InToyWorlds fun ρ W Φ x => (Capped W ∧ GivesUp W 0) ∧ ∀ least weak, ∃ (A : Model.Player Φ (Model.Output ρ W)) (N : ℕ),
    (∀ i, Law.Calls Sum.isLeft (A i) 0) ∧ Sends Sum.isLeft A N ∧ 0 < Model.chance x Φ (counts ρ) least weak A := by
  refine each_of fun ρ hρ C h few hh Φ g fo x => ⟨⟨⟨(by norm_num : 99 ≤ 2 ^ 64), (by norm_num : 99 ≤ 2 ^ 68), (by norm_num : 99 ≤ 2 ^ 94),
    (by norm_num : 99 ≤ 2 ^ 64)⟩, le_rfl, fun _ _ _ _ => by simp [toyScheme]⟩, fun least weak => ?_⟩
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
    exact back _ _ _ _ (script_calls (!Sum.isLeft ·) () (sent Φ l))
  obtain ⟨go, t⟩ := face_goes (x := x) (K := fun _ => empty) (L := []) hρ fo (.nil _)
  refine ⟨fun _ => p, (sent Φ l).length, fun _ => law z, fun _ => sends, chance_pos fo.support ⟨_, (_, _), fo.first _ first_path, ?_,
    (?_ : Lifted.OneH.Live.Path g ((final (counts ρ) least weak (out C h false y, 0) (now (fun _ => empty) [])).via Φ.text) true)⟩⟩
  · rw [serve_map]; exact path_map_iff.2 ⟨_, sender_path _ _ (vk0 C h _) (goes_host go), rfl⟩
  · rw [final_eq]
    refine t _ _ _ _ _ plain_zero (tested_path d zero_small ?_ (within hh least (by simp) (by simp) (by simp)) (Nat.zero_le _))
    cases weak
    · rintro ⟨_, _, _, ⟨_, _, m⟩, -⟩; cases m
    · intro _ _ _ m; cases m
theorem premisesMet : PremisesMet := fun ρ hρ C h few hh => by
  obtain ⟨W, e, -, -, -, ⟨U, i, f⟩, u, ⟨w, hw⟩, -, faces⟩ := capped_wins ρ hρ C h few hh
  obtain ⟨c, wins⟩ := (faces w hw).2 checks
  exact ⟨W, U, i, w, counts ρ, e, ⟨f.honest, f.sub, f.3, f.sound, ⟨⟨hw.1.vk, hw.1.ek, hw.1.ct⟩, hw.1.vkLen, hw.1.ekLen, hw.2.1⟩,
    hw.2.2, u, f.small⟩, c.1, c.2, wins⟩
end Rime.Witness

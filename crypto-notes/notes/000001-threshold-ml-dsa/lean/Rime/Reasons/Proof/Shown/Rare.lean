import Rime.Proof.Game.MassMark
import Rime.Proof.Game.RareOf
import Rime.Reasons.Proof.Base
import Rime.Reasons.Proof.Shown.Cut
open Rime.Model
noncomputable section
namespace Rime.Reasons
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Seeds Rime.Keygen Rime.Bound Rime.Model.Rarely
variable {ρ : Row} {W : World ρ.n} {D : Type}

theorem alike_told (τ : Tell ρ W D) (e y s) : Until Model.Zero (answer τ ⟨false, e⟩ y s) (answer τ ⟨true, e⟩ y s) :=
  Until.bind (alike ρ W e y s) fun _ => Until.refl _
theorem rare_on (τ : Tell ρ W D) (Φ : Face (signer ρ W)) {watch rare w} (m : Φ.Marks watch rare) (count : ∀ z, Countable (Φ.V z))
    (e k least weak) (one : ∀ o, ∃ (z : Φ.Z) (u : Φ.V z → Φ.Rep o), ∀ s, (game τ ⟨false, e⟩ Φ k least weak).host (.inl o) s =
      .ask (.inr z) fun r => .ret (u r, s))
    (first : Law.Calls (fun _ => true) (setup (W := W)) w) (step : ∀ x y s, Law.Calls (fun _ => true) (answer τ x y s) w)
    (last : ∀ k least weak f s, Law.Calls (fun _ => true) (final (W := W) k least weak f s) w)
    (A) (v : Gains) (N) (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    chance τ ⟨false, e⟩ Φ k least weak A ≤ chance τ ⟨true, e⟩ Φ k least weak A + max 0 (v.search 1 (w * (N + 2)) (1 / 2 ^ 256)) := by
  unfold chance game
  rw [chance_map, chance_map]
  refine (until_le watch rare (o := Sum.isLeft) _ (fun x s h => ?_) (fun x s h => ?_) _ _ A).trans (add_le_add le_rfl
    (seldom (by positivity) m.mass (fun x h => ?_) (read_few m first) (fun x s h => ?_) (fun a s => read_few m (last ..)) b n))
  all_goals rcases x with o | y
  · rfl
  · exact nomatch h
  · exact (h rfl).elim
  · exact Until.via (fun z => (m.link z).imp_right fun ⟨y, u, a, c, d⟩ => ⟨y, u, a, fun r z => ⟨c, d r z⟩⟩) (alike_told τ e y s)
  · exact one o
  · exact nomatch h
  · exact (h rfl).elim
  · exact read_few m (step _ y s)
theorem rare_told (hρ : ρ ∈ allowed) (τ : Tell ρ W D) (c : ∀ y s, Law.Calls (fun _ => true) (τ.tell y s) (half ρ W)) :
    Faces fun Φ : Face (signer ρ W) => ∀ e k least weak A (v : Gains) N, v.Bounds Sum.isLeft A → Sends Sum.isLeft A N →
      chance τ ⟨false, e⟩ Φ k least weak A ≤ chance τ ⟨true, e⟩ Φ k least weak A + zero W v N := by
  obtain ⟨a, -, l⟩ := work_holds ρ hρ W
  have b := cost_told τ c
  obtain ⟨⟨_, _, m⟩, m'⟩ := marked ρ hρ W
  obtain ⟨h, h'⟩ := hosts ρ W
  obtain ⟨s, s'⟩ := steadies ρ W
  refine ⟨fun e k least weak => rare_on τ _ m s.1 e k least weak (h _ τ _ k least weak) a b l, fun w hw => ⟨fun whole => ?_, ?_⟩⟩
  · obtain ⟨_, _, m⟩ := (m' w hw).1 whole
    exact fun e k least weak => rare_on τ _ m ((s' w hw).1 whole).1 e k least weak ((h' w hw).1 whole _ τ _ k least weak) a b l
  · obtain ⟨_, _, m⟩ := (m' w hw).2
    exact fun e k least weak => rare_on τ _ m (s' w hw).2.1 e k least weak ((h' w hw).2.1 _ τ _ k least weak) a b l
theorem Shown.rare : Shown.Rare := fun _ hρ W => rare_told hρ (secrets W) cost_secrets
end Rime.Reasons

import Rime.BoundSessions.Proof.Game.Face
import Rime.BoundSessions.Proof.Game.RareAgree
import Rime.BoundSessions.Proof.Game.Sessions.RareOf
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (calls work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (Until Until.via)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Rarely
export Rime.Model.Rarely (chance_map until_le)
end Rime.BoundSessions.Model.Rarely
namespace Rime.BoundSessions.Model.Rarely

end Rime.BoundSessions.Model.Rarely
noncomputable section
namespace Rime.BoundSessions.Model.Rarely
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Seeds Rime.BoundSessions.Keygen Rime.BoundSessions.Bound
variable {ρ : Row} {W : World ρ.n}
theorem read_few {Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)} {watch rare w} (m : Φ.Marks watch rare) {β : Type} {p : X (signer ρ W) β}
    (h : Law.Calls (fun _ => true) p w) : Law.Calls watch (p.via Φ.text) w := by
  simpa using Hop.calls_via (k := 1) h fun z => by simpa using m.count z
theorem rare_on (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) {watch rare w} (m : Φ.Marks watch rare) (count : ∀ z, Countable (Φ.V z)) (e k least weak)
    (one : ∀ o, ∃ (z : Φ.Z) (u : Φ.V z → Φ.Rep o), ∀ s, (game ⟨false, e⟩ Φ k least weak).host (.inl o) s =
      .ask (.inr z) fun r => .ret (u r, s))
    (first : Law.Calls (fun _ => true) (setup (W := W)) w) (step : ∀ x y s, Law.Calls (fun _ => true) (answer (W := W) x y s) w)
    (last : ∀ k least weak f s, Law.Calls (fun _ => true) (final (W := W) k least weak f s) w)
    (A) (v : Gains) (N) (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    chance ⟨false, e⟩ Φ k least weak A ≤ chance ⟨true, e⟩ Φ k least weak A + max 0 (v.search 1 (w * (N + 2)) (1 / 2 ^ 256)) := by
  unfold chance game
  rw [chance_map, chance_map]
  refine (until_le watch rare (o := Sum.isLeft) _ (fun x s h => ?_) (fun x s h => ?_) _ _ A).trans (add_le_add le_rfl
    (seldom (by positivity) m.mass (fun x h => ?_) (read_few m first) (fun x s h => ?_) (fun a s => read_few m (last ..)) b n))
  all_goals rcases x with o | y
  · rfl
  · exact nomatch h
  · exact (h rfl).elim
  · exact Until.via (fun z => (m.link z).imp_right fun ⟨y, u, a, c, d⟩ => ⟨y, u, a, fun r z => ⟨c, d r z⟩⟩) (alike ρ W e y s)
  · exact one o
  · exact nomatch h
  · exact (h rfl).elim
  · exact read_few m (step _ y s)
theorem rare_of (marked : Marked) (work : Work) : Rare := fun ρ hρ W => by
  obtain ⟨a, b, c⟩ := work ρ hρ W
  obtain ⟨⟨_, _, m⟩, m'⟩ := marked ρ hρ W
  obtain ⟨h, h'⟩ := hosts ρ W
  obtain ⟨s, s'⟩ := steadies ρ W
  refine ⟨fun e k least weak => rare_on _ m s.1 e k least weak (h _ k least weak) a b c, fun w hw => ⟨fun whole => ?_, ?_⟩⟩
  · obtain ⟨_, _, m⟩ := (m' w hw).1 whole
    exact fun e k least weak => rare_on _ m ((s' w hw).1 whole).1 e k least weak ((h' w hw).1 whole _ k least weak) a b c
  · obtain ⟨_, _, m⟩ := (m' w hw).2
    exact fun e k least weak => rare_on _ m (s' w hw).2.1 e k least weak ((h' w hw).2 _ k least weak) a b c
end Rime.BoundSessions.Model.Rarely

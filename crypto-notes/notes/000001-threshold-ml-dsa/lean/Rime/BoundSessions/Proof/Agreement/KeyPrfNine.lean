import Rime.BoundSessions.Proof.Agreement.KeyKemFresh
import Rime.BoundSessions.Proof.Agreement.KeyPrfSpec
import Rime.BoundSessions.Proof.KeyGeneration.PrfNine
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (triesWith)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Caller Op Op.Reply answer ask boxFirst cell step)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Kem
export Rime.Keygen.Kem (Cpl Cpl.map Off off off_last on_tab)
end Rime.BoundSessions.Agreement.Keygen.Kem
namespace Rime.BoundSessions.Agreement.Keygen.Kem
export Rime.BoundSessions.Keygen.Kem (answer_steps avoids_like lawBelow like_triesOf)
end Rime.BoundSessions.Agreement.Keygen.Kem
namespace Rime.BoundSessions.Agreement.Keygen.Prf
export Rime.Keygen.Prf (star_at upd_off)
end Rime.BoundSessions.Agreement.Keygen.Prf
namespace Rime.BoundSessions.Agreement.Keygen.Prf
export Rime.BoundSessions.Keygen.Prf (Clean Clean.step Dead near_dead nine_avoids pieceBy tries_nine withTries withTries_ne)
end Rime.BoundSessions.Agreement.Keygen.Prf
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Prf
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Agreement.Keygen.Kem
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G)
def spare (c : Event) : Game Unit (Op.Reply (T := T)) (Option Dealt.Output) :=
  Game.on (lawBelow T) (boxFirst T) (withTries ld (answer C' ld 9) (pieceBy C' fun _ _ => cell (.root ld))) (boxLast c)
theorem nine_le (hl : Honest ld) (c : Event) (B : Caller T) : (boxed C' ld 9 T c).chance B ≤ (spare C' ld c).chance B := by
  rw [boxed_eq]
  refine on_tab (fun s U t U' => s = t ∧ Off (Dead s) U U' ∧ (s.lost ∨ Clean ld s U U')) ?_ ?_
    (fun a s U t U' r => r.1 ▸ off_last (avoids_verdict (fun _ => id) ..) r.2.1) B
  · exact .same _ fun x => .pure ⟨rfl, rfl, fun _ _ => rfl, .inr ⟨nofun, nofun, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩⟩
  rintro x s U _ U' ⟨rfl, o, i⟩
  by_cases n : x = .tries
  swap
  · rw [withTries_ne _ _ _ n]
    refine ((off (nine_avoids C' ld s n) o).left (leaves_of_path (answer_steps C' ld 9 s x))).mono fun r r' ⟨⟨a, b, d⟩, f⟩ =>
      ⟨a ▸ rfl, a ▸ rfl, Clean.step ld hl b (i.imp id fun i => ⟨i.past, i.star, fun m c sid q => (d (.inr (.pieceKey m sid)) c).1.trans (i.left m c sid q),
        fun m c sid => (d (.inr (.pieceKey m sid)) c).2.trans (i.right m c sid), fun q => (d (.inr (.root ld)) trivial).2.trans (i.root q)⟩) f n⟩
  subst n
  rw [tries_nine]
  simp only [withTries, triesWith]
  split_ifs with l
  · exact .pure ⟨rfl, rfl, o, i⟩
  have i := i.resolve_left fun u => l (.inl u)
  split
  swap
  · exact .pure ⟨rfl, rfl, o, .inl rfl⟩
  rename_i m y pi sa _
  obtain ⟨-, ms, st, rfl⟩ := star_at sa
  have d := i.star ms st
  rw [lazyT_map, lazyT_map]
  refine Cpl.map ?_
  change Cpl (lazyT _ (.ask _ _) _) (lazyT _ (.ask _ _) _) _
  rw [lazyT_ask_none _ (i.left _ d _ (.inl pi)), lazyT_ask_none _ (i.root pi)]
  refine .same _ fun k => (off (avoids_like (like_triesOf C' (near_dead s) k y.2.2.1 (List.finRange 64) []))
    (upd_off o (z := .inr (.pieceKey (ms ld) y.2.2.1)) (z' := .inr (.root ld)) d trivial _ _)).mono fun r r' ⟨a, b, e⟩ => ?_
  rw [← a]
  cases r.1 with
  | none => exact ⟨rfl, rfl, b, .inl rfl⟩
  | some p =>
    refine ⟨rfl, rfl, b, .inr ⟨i.past, i.star, fun m c sid q => ?_, fun m c sid => ?_, nofun⟩⟩
    · have q := (q.resolve_left nofun) ms st
      rw [(e (.inr (.pieceKey m sid)) c).1, Moment.upd_ne (by simp [q.symm])]; exact i.left m c sid (.inl pi)
    · rw [(e (.inr (.pieceKey m sid)) c).2, Moment.upd_ne (by simp)]; exact i.right m c sid
end Rime.BoundSessions.Agreement.Keygen.Prf

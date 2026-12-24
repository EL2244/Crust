import Rime.BoundSessions.Proof.Agreement.KeyPlan
import Rime.BoundSessions.Proof.KeyGeneration.LateLevel
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Cell Cell.law Low answer base step)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Shown
export Rime.Keygen.Shown (Made Tame tame_bind)
end Rime.BoundSessions.Agreement.Keygen.Shown
namespace Rime.BoundSessions.Agreement.Keygen.Shown
export Rime.BoundSessions.Keygen.Shown (tame_base)
end Rime.BoundSessions.Agreement.Keygen.Shown
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {ok : Ora T ⊕ Cell G → Prop} (C' : PieceSet G) (ld : Party G) (s : Box' T)
theorem tame_verdict (_ : ∀ y, ok (.inl (.f y))) (c k l a b x y) :
    Tame ok (fun _ => True) (verdict T c (fun y => base (T := T) (.f y)) k l a b x y) := trivial
def lastOf (c : Event) (o : Option Dealt.Output) (s : Box' T) : Low T Bool := raise ((boxed C' ld 0 T c).last o s)
def firstOf (c : Event) : Low T (Unit × Box' T) := raise ((boxed C' ld 0 T c).first ())
theorem boxed_on (lv : ℕ) (c : Event) : boxed C' ld lv T c =
    Game.on (laws Ora.law Cell.law) (V := Below T) (firstOf C' ld c) (answer C' ld lv) (lastOf C' ld c) := by
  unfold firstOf lastOf boxed Game.on; simp only [raise_lower]
theorem tame_last (hk : ∀ y, ok (.inl (.f y))) (c o) : Tame ok (fun _ => True) (lastOf C' ld c o s) := by
  unfold lastOf boxed Game.on; simp only [raise_lower]
  split
  · trivial
  · split
    · trivial
    · split
      · exact tame_verdict hk ..
      · trivial
theorem last_won (c o) (h : s.won) : lastOf C' ld c o s = pure true := by
  unfold lastOf boxed Game.on; simp only [raise_lower, h, if_true]
theorem last_lost (c o) (h : s.lost ∧ ¬ s.won) : lastOf C' ld c o s = pure false := by
  unfold lastOf boxed Game.on; simp only [raise_lower, h.1, h.2, if_true]; rfl
theorem tame_first (c) : Tame ok (fun y => y.2.shown = [] ∧ y.2.si = none ∧ y.2.image = none ∧ Made y.2) (firstOf (T := T) C' ld c) := by
  unfold firstOf boxed Game.on; simp only [raise_lower]
  exact fun _ => ⟨rfl, rfl, rfl, fun m h => by cases h⟩

end Rime.BoundSessions.Agreement.Keygen.Shown

-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.BackStub`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.ByteRep
import MoulinMajority.Counted.Proof.Programs.BackStub
namespace MoulinMajority.Adaptive.OnBytes.Code
export MoulinMajority.Counted.Programs (BackTabs backTabs exact)
namespace Back
export MoulinMajority.Counted.Programs.Back (dithBack_made)
end Back
namespace BackTabs
export MoulinMajority.Counted.Programs.BackTabs (mk)
end BackTabs
end MoulinMajority.Adaptive.OnBytes.Code
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Adaptive.OnBytes.Code
attribute [local instance] Bad.none
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)

theorem dith_made : Made 10000 fun c => ∀ (E : Library) [Dice E] [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) y r d t u w,
    backTabs .mk t → thin r u → pairs 70 d w →
    _root_.Cost.Ex E δ J (pair t (pair u w)) (sample (Cell.law (.dither y r d))) (fits (2 ^ 34) (table stream)) c (2 ^ 35 + 2 ^ 32) :=
  ⟨Back.dithBack_made.code, fun E _ _ δ Q R J y r d t u w h h' h'' => by
    unfold backTabs at h; exact Back.dithBack_made.spec E δ Q R J y r d _ u w h h' h'', Sized.out⟩

variable {E : Library} [Dice E] [Flips E] {δ : ENNReal} {Q : Type} {R : Q → Type} {J : Port Q R} {v : Val} {c c' c'' : Code} {m m' m'' : ℕ}
instance {y r d} {s : _root_.Cost.Rep Pair} [h : Ev E v BackTabs.mk backTabs c m] [h' : Ev E v r thin c' m'] [h'' : Ev E v d s c'' m'']
    [e : _root_.Cost.Sub s (pairs 70)] : _root_.Cost.Ex E δ J v (sample (Cell.law (.dither y r d))) (fits (2 ^ 34) (table stream))
      (.comp dith_made.code (.pair c (.pair c' c''))) (m + m' + m'' + (2 ^ 35 + 2 ^ 32) + 3) := by
  obtain ⟨_, j, g1, ⟨t, _, rfl, g2, u, w, rfl, g3, g4⟩, g5⟩ := (h.two (h'.two h'')).out
  exact ((dith_made.spec E δ Q R J y r d t u w g2 g3 (e.out _ _ g4)).after g1).mono (fun _ _ => id) (by omega)
end MoulinMajority.Adaptive.OnBytes.Code

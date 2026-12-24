import Steps.Callee
import Processor.Game
import Moulin.Game
import Model.PF.Prod
/-! A game depends on a program only through its law under each oracle function. -/
namespace Threshold.Processor
open Skel Skel.Prog Skel.Dist Orc

variable {α β σ C R : Type}
/-- Under each oracle function the outputs of the two programs have the same law. -/
def SameLaw (T T' : Orc α) : Prop := ∀ O (g : α → Rat), (T.run (fixed O) ()).E (g ·.1) = (T'.run (fixed O) ()).E (g ·.1)

theorem sameLaw_iff {T T' : Orc α} : SameLaw T T' ↔ ∀ O g, (under O T).E g = (under O T').E g := by simp only [SameLaw, E_under]
attribute [irreducible] SameLaw
theorem SameLaw.refl (T : Orc α) : SameLaw T T := sameLaw_iff.2 fun _ _ => rfl
/-- **Sequences keep the law.** -/
theorem SameLaw.bind {T T' : Orc α} {f f' : α → Orc β} (h : SameLaw T T') (k : ∀ a, SameLaw (f a) (f' a)) : SameLaw (T.bind f) (T'.bind f') :=
  sameLaw_iff.2 fun O g => by simp only [under_bind, sameLaw_iff.1 h O, sameLaw_iff.1 (k _) O]
theorem SameLaw.map {T T' : Orc α} (h : SameLaw T T') (f : α → β) : SameLaw (T.map f) (T'.map f) :=
  sameLaw_iff.2 fun O g => by simp only [under_map, sameLaw_iff.1 h O]
theorem SameLaw.coin (d : Dist β) {k k' : β → Orc α} (h : ∀ b, SameLaw (k b) (k' b)) : SameLaw (.coin d k) (.coin d k') :=
  sameLaw_iff.2 fun O g => by simp only [under_coin, sameLaw_iff.1 (h _) O]
theorem SameLaw.ite {p : Prop} {_ : Decidable p} {a a' b b' : Orc α} (h : SameLaw a a') (k : SameLaw b b') : SameLaw (if p then a else b) (if p then a' else b') := by
  split <;> assumption
theorem SameLaw.via {step step' : σ → C → Orc (R × σ)} (h : ∀ w c, SameLaw (step w c) (step' w c)) (A : Prog C R α) (w : σ) :
    SameLaw (A.via step w) (A.via step' w) := by
  induction A generalizing w with
  | ret => exact .refl _
  | ask c k ih => exact (h w c).bind fun _ => ih ..
  | coin d k ih => exact .coin d fun _ => ih ..
theorem SameLaw.foldlM {f f' : σ → α → Orc σ} (h : ∀ s a, SameLaw (f s a) (f' s a)) : ∀ (l : List α) s, SameLaw (l.foldlM f s) (l.foldlM f' s)
  | [], _ => .refl _
  | a :: l, s => (h s a).bind (foldlM h l)
/-- **Steps and tests with the same law give the same chance of a win.** -/
theorem SameLaw.wins {step step' : σ → C → Orc (R × σ)} {won won' : α → σ → Orc Bool} (h : ∀ w c, SameLaw (step w c) (step' w c))
    (k : ∀ a w, SameLaw (won a w) (won' a w)) (w : σ) (A : Prog C R α) : wins step w won A = wins step' w won' A :=
  lazy_eq_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => sameLaw_iff.1 ((SameLaw.via h A w).bind fun _ => k ..) O ind
/-- **Each program that gives the events of each call, with a fault where the call never stops, has the law of the chosen one.** -/
theorem chosen_sameLaw {ι ε : Type} {B : ι → Binary ε} {code : ε → Lang.Proc} {X : Callee ι ε} (p : Plays B code X) (s : Strict B code X) (x e ins) :
    SameLaw (X x e ins) (chosen B code x e ins) := sameLaw_iff.2 fun O g => by
  have c := chosen_plays B code
  by_cases h : ∃ l, (x.2.call (B x.1) code e ins).Runs O (x.2.start e ins) l
  · obtain ⟨l, h⟩ := h
    rw [gives_under (p x e ins O l h), gives_under (c.1 x e ins O l h)]
  · rw [gives_under (s x e ins O h), gives_under (c.2 x e ins O h)]

end Threshold.Processor
namespace Threshold.Moulin
open Processor
/-- A step of the game on two machines whose entries have the same law. -/
theorem step_sameLaw {σ : Type} (m : Machine XQ σ) {exec} (h : ∀ e s x, SameLaw (exec e s x) (m.exec e s x)) (W w c) :
    SameLaw (step { m with exec := exec } W w c) (step m W w c) := by
  cases c <;> simp only [step, World.run]
  case make => exact .ite (.coin _ fun _ => (h ..).map _) (.refl _)
  all_goals first | exact .refl _ | (split <;> first | exact .refl _ | exact (h ..).map _ | exact .ite ((h ..).map _) (.refl _))
end Threshold.Moulin

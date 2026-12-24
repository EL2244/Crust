import Graupel.Adaptive.Keygen.Statement.ManyRounds
import Common.Tools.Prog
/-! # The moves of rounds 0 to 22 are the same code in Rounds and in ManyRounds -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Entire
open Classical Common
open Net (Base)
set_option exponentiation.threshold 512
variable {T N n : ℕ} {J : Rounds.Joint N} {E : Evaluator} {F : Primitives E} {α : Type}
def Early : Rounds.Move T J F → Prop | .late _ | .pass .. => False | _ => True
section
variable {X X' : Type} {R : X → Type} {R' : X' → Type} {P : Rounds.Parts T J F R} {P' : Rounds.Parts T J F R'} {g : (x : X) → Prog X' R' (R x)}
  (toss : ∀ x, P'.toss x = (P.toss x).via g) (tag : ∀ x, P'.tag x = (P.tag x).via g) (begin : ∀ j i w, P'.begin j i w = (P.begin j i w).via g)
  (goes : ∀ j i r x a w, P'.goes j i r x a w = (P.goes j i r x a w).via g)
theorem via_elim {β : Type} (o : Option β) (p : Prog X R α) (f : β → Prog X R α) : (o.elim p f).via g = o.elim (p.via g) fun b => (f b).via g := by
  cases o <;> rfl
theorem via_ret (a : α) : (pure a : Prog X R α).via g = pure a := rfl
include tag in
theorem via_tested (C l i e d x t) : Rounds.tested P'.tag C l i e d x t = (Rounds.tested P.tag C l i e d x t).via g := by
  simp only [Rounds.tested, Common.via_map, Common.via_each, apply_ite (Prog.via g), tag, via_ret]
include toss tag in
theorem via_emit (u j i l ns d) : Rounds.emit P' u j i l ns d = fun y => (Rounds.emit P u j i l ns d y).via g := funext fun y => by
  simp only [Rounds.emit, Rounds.tags, Common.via_map, Common.via_bind, Common.via_each, apply_ite (Prog.via g), via_elim, via_ret, toss, tag]
include toss tag begin goes in
theorem via_moves {x} (e : Early x) (C u) : Rounds.moves n P' C x u = (Rounds.moves n P C x u).via g := by
  cases x <;> first | exact e.elim | simp only [Rounds.moves, via_emit toss tag, via_tested tag, Common.via_map, Common.via_bind,
    apply_ite (Prog.via g), via_elim, via_ret, toss, tag, begin, goes]
end
variable (T J F) in
/-- The calls below Rounds as calls below ManyRounds. -/
def across : (x : Wire.Call J.late T N F ⊕ Rounds.Below J) → Prog (ManyRounds.Among T J F ⊕ Rounds.Below J)
    (Two (ManyRounds.Among.Ans T J F) (Rounds.Below.Ans J)) (Two (Wire.Call.Ans J.late T N F) (Rounds.Below.Ans J) x)
  | .inl y => pure (Rounds.unread T J F y) | .inr z => call (Sum.inr z)
theorem own_moves (s : Moulin.Engine.Crs (Base N)) {x} (e : Early x) (C u) :
    Rounds.moves n (ManyRounds.own T J F s) C x u = (Rounds.moves n (Rounds.own T J F s) C x u).via (across T J F) :=
  via_moves (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) e C u
theorem own_tested (s : Moulin.Engine.Crs (Base N)) (C l i e d x t) : Rounds.tested (ManyRounds.own T J F s).tag C l i e d x t =
    (Rounds.tested (Rounds.own T J F s).tag C l i e d x t).via (across T J F) := via_tested (fun _ => rfl) ..
theorem early_moves {X : Type} {R : X → Type} (P : Rounds.Parts T J F R) (later enter) {x} (e : Early x) (u : ManyRounds.Desk J) :
    ManyRounds.moves n P later enter (.early x) u = (fun r => (some r.1, { u with front := r.2 })) <$> Rounds.moves n P u.fallen x u.front := by
  cases x <;> first | exact e.elim | rfl
end Graupel.Adaptive.Keygen.Entire

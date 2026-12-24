import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BaseServe
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Statement.LiftTrees
open Quantum
noncomputable section
namespace Rime.Estimates.Whole
open Classical Function Common Quantum
open Rime.Whole (moved movedTree)
section
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (pt : Q → Q') (m : (x : Q) → R' (pt x) → R x) {S : Regs}
theorem moved_bind (p : Prog Q R α) (f : α → Prog Q R β) :
    moved pt m (p >>= f) = moved pt m p >>= fun a => moved pt m (f a) := by
  show moved pt m (p.bind f) = (moved pt m p).bind _
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext fun r => ih _)
theorem moved_each (n : ℕ) (f : Fin n → Prog Q R α) : moved pt m (each n f) = each n fun i => moved pt m (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, moved_bind, ih]; rfl
theorem moved_shadow (t : _root_.Quantum.Tree S Q R α) (ψ) : (movedTree pt m t).shadow ψ = moved pt m (t.shadow ψ) := by
  induction t generalizing ψ with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b ψ)
  | ask x k ih => exact congrArg _ (funext fun b => ih _ ψ)
  | act n op k ih => exact congrArg _ (funext fun b => ih _ _)
  | layer l f k ih =>
    simp only [movedTree, Tree.shadow, moved_bind, ih, every, map_eq_pure_bind, moved_each]; rfl
theorem moved_caps {o o' ok ok'} (e : ∀ x, o' (pt x) = o x) (h : ∀ f, ok f → ok' (moved pt m f)) (t : _root_.Quantum.Tree S Q R α) {q d n}
    (c : t.Caps o ok q d n) : (movedTree pt m t).Caps o' ok' q d n := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih => exact ⟨e x ▸ c.1, fun r => e x ▸ ih _ (c.2 _)⟩
  | act n op k ih => exact ⟨c.1, fun i => ih i (c.2 i)⟩
  | layer l f k ih => exact ⟨fun x => h _ (c.1 x), c.2.1, c.2.2.1, ih c.2.2.2⟩
theorem moved_plain {o o'} (e : ∀ x, o' (pt x) = o x) (f : Prog Q R α) {j} (h : Law.Plain o f j) : Law.Plain o' (moved pt m f) j := by
  induction f generalizing j with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask x k ih => exact ⟨(e x).trans h.1, h.2.1, fun r => ih _ (h.2.2 _)⟩
end
end Rime.Estimates.Whole

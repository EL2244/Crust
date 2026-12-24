import Common.Hops.Proof.Basic
import Common.Tools.Prog
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
open Common.Hop
noncomputable section
namespace Shared.Gauss.Core
open Classical Finset Function Common
variable {α : Type}
theorem leaves_mono {Q : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) :
    Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_any {Q β : Type} {R : Q → Type} {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β}
    (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := leaves_bind (leaves_true p) fun a _ => h a
theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α}
    (r : (x : Q) → Prog Q' R' (R x)) (h : Leaves P p) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_any (r x) fun b => ih b (h b)
theorem leaves_ite {Q : Type} {R : Q → Type} {P : α → Prop} {p p' : Prog Q R α} {b : Prop} {i : Decidable b} (h : b → Leaves P p)
    (h' : ¬ b → Leaves P p') : Leaves P (@ite _ b i p p') := by
  cases i with
  | isTrue e => exact h e
  | isFalse e => exact h' e
theorem calls_if {Q : Type} {R : Q → Type} {c : Q → Bool} {n : ℕ} {p p' : Prog Q R α} {b : Prop} {i : Decidable b}
    (h : Law.Calls c p n) (h' : Law.Calls c p' n) : Law.Calls c (@ite _ b i p p') n := by cases i <;> assumption

variable {c : Bytes → Bool}
theorem calls_map {Q β : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {n : ℕ} (f : α → β) (h : Law.Calls c p n) :
    Law.Calls c (f <$> p) n := calls_add (m := 0) h fun _ => trivial
end Shared.Gauss.Core

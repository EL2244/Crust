import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Estimates.Proof.Recorded.Spec
import Rime.Estimates.Proof.Rest
import Shared.Circuit.Base1
open Common.Hop Rime.Estimates.Recorded
noncomputable section
namespace Rime.Estimates.Whole
open Classical Finset Function Shared.Games Common
variable {G : Setting} {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool}
theorem spends_left {p : Prog Q R α} {P : α → ℕ → Prop} {k n : ℕ} (h : Law.Calls c p k)
    (l : Leaves (fun a => ∀ m, n ≤ m + k → P a m) p) (hk : k ≤ n) : Law.Spends c p n P := by
  induction p generalizing k n with
  | ret a => exact l n (by omega)
  | draw p f ih => exact fun b hb => ih b (h b hb) (l b) hk
  | ask x f ih =>
    have := h.1
    refine ⟨by omega, fun r => ih r (h.2 r) ?_ (by omega)⟩
    have mono {q : Prog Q R α} {A B : α → Prop} (u : Leaves A q) (i : ∀ a, A a → B a) : Leaves B q := by
      simpa using leaves_bind (P' := B) (f := pure) u i
    exact mono (l r) fun a ha m hm => ha m (by omega)
theorem leaves_of {A B : α → Prop} {q : Prog Q R α} (u : Leaves A q) (i : ∀ a, A a → B a) : Leaves B q := by
  simpa using leaves_bind (P' := B) (f := pure) u i
theorem leaves_fmap {A : α → Prop} {B : β → Prop} {q : Prog Q R α} {f : α → β} (u : Leaves A q) (i : ∀ a, A a → B (f a)) :
    Leaves B (f <$> q) := leaves_bind u i
theorem leaves_through {A : α → Prop} {q : Prog Q R α} (u : Leaves A q) (r : (x : Q) → Prog Q' R' (R x)) : Leaves A (q.via r) := by
  induction q with
  | ret a => exact u
  | draw p k ih => exact fun b => ih b (u b)
  | ask x k ih => exact leaves_bind (leaves_true _) fun y _ => ih y (u y)
theorem leaves_if {P : α → Prop} {b : Prop} [Decidable b] {p q : Prog Q R α} (x : Leaves P p) (y : Leaves P q) :
    Leaves P (if b then p else q) := by split <;> assumption
theorem leaves_after {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) :=
  leaves_bind (leaves_true p) fun a _ => h a

theorem give_le {i : Party G} {ct pts} {k : ℕ} (h : List.length pts ≤ k) :
    (points (List.map (fun x => (i, x)) [Note.answer ct pts])).length ≤ k := by simpa [points] using h
theorem calls_all {p : Prog Q R α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have := h.1; have := Bool.toNat_le (c x)
    exact ⟨by simp at *; omega, fun r => Law.calls_mono (ih r (h.2 r)) (by simp; omega)⟩
theorem calls_heads {hash : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (hash y) 1) (l : List Bytes) :
    Law.Calls c (heads hash l) l.length := by
  induction l with
  | nil => trivial
  | cons x l ih => exact calls_le (h x) (fun _ => calls_add (m := 0) ih fun _ => trivial) (by simp; omega)
end Rime.Estimates.Whole

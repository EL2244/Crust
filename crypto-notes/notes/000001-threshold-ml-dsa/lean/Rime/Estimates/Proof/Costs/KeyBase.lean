import Common.Hops.Proof.Eval
import Quantum.Proof.BuiltOwn
import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.KeyGeneration.CountTac
import Rime.Estimates.Proof.KeyGeneration.Plan
import Rime.Estimates.Proof.Rest
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Estimates.Costs
open Classical Function Shared.Games Common Rime.Estimates.Keygen
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {ω : Q → ℕ} {n m : ℕ}
def Weighs (ω : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, n => ∀ b ∈ p.support, Weighs ω (k b) n
  | .ask x k, n => ω x ≤ n ∧ ∀ r, Weighs ω (k r) (n - ω x)
theorem Weighs.mono {p : Prog Q R α} (h : Weighs ω p n) (l : n ≤ m) : Weighs ω p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem Weighs.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Weighs ω p n) (h' : ∀ a, Weighs ω (f a) m) :
    Weighs ω (p.bind f) (n + m) := by
  induction p generalizing n with
  | ret a => exact (h' a).mono (Nat.le_add_left ..)
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => (ih r (h.2 r)).mono (by have := h.1; omega)⟩
theorem Weighs.map {p : Prog Q R α} (f : α → β) (h : Weighs ω p n) : Weighs ω (f <$> p) n :=
  Weighs.bind (m := 0) h fun _ => trivial
theorem weighs_call (x : Q) (l : ω x ≤ n) : Weighs ω (call x : Prog Q R (R x)) n := ⟨l, fun _ => trivial⟩
theorem weighs_of_calls {p : Prog Q R α} {k : ℕ} (h : Law.Calls (fun _ => true) p n) (l : ∀ x, ω x ≤ k) : Weighs ω p (k * n) := by
  induction p generalizing n with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from h.1)
    have := l x
    exact ⟨by rw [Nat.mul_add]; omega, fun r => (ih r (h.2 r)).mono (by simp only [Bool.toNat_true, Nat.add_sub_cancel, Nat.mul_add]; omega)⟩
theorem Weighs.via {p : Prog Q R α} {ω' : Q' → ℕ} {r : (x : Q) → Prog Q' R' (R x)} (h : Weighs ω p n)
    (u : ∀ x, Weighs ω' (r x) (ω x)) : Weighs ω' (p.via r) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ((u x).bind fun y => ih y (h.2 y)).mono (by have := h.1; omega)
theorem spends_weighed {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {c : Q' → Bool} (u : ∀ x t, Law.Calls c (h x t) (ω x))
    {p : Prog Q R α} {P : α → Prop} {N : ℕ} (v : Weighs ω p n) (w : Law.Spends (fun _ => false) p 0 fun a _ => P a) (t : σ)
    (l : n + m ≤ N) : Law.Spends c (p.serve h t) N fun r j => P r.1 ∧ m ≤ j := by
  induction p generalizing n N t with
  | ret a => exact ⟨w, by omega⟩
  | draw q f ih => exact fun b hb => ih b (v b hb) (w b hb) t l
  | ask x f ih =>
    have := v.1
    exact Law.spends_bind.2 (Law.spends_of_calls (u x t) (by omega) fun r j e => ih r.1 (v.2 r.1) (w.2 r.1) r.2 (by omega))
theorem spends_none (p : Prog Q R α) : Law.Spends (fun _ => false) p 0 fun _ _ => True := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun b _ => ih b
  | ask x f ih => exact ⟨le_rfl, ih⟩
end
variable {G : Setting}
theorem width_small : 2 ≤ width G ∧ width G ≤ G.width + 2 := by
  have := Finset.card_le_univ G.W.C; have := n_le (G := G); simp only [Fintype.card_fin] at *; unfold Keygen.width; omega
end Rime.Estimates.Costs

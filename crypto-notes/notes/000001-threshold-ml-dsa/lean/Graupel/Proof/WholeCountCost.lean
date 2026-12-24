import Common.Hops.Proof.PassOwn
import Common.Tools.Prog
import Graupel.Statement.Reductions.Ciphertexts
noncomputable section
namespace Graupel.Proof.Whole
open Classical Finset Function Common Graupel.Proof.Up
open Common (Layer Sends onBelow)
open Graupel.Proof.Sign (Engine Top)
variable {I Q α I' Q' α' I'' Q'' α'' β σ Z Z₀ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
  {V₀ : Z₀ → Type} {w : Q → ℕ} {w' : Q' → ℕ} {n m k d : ℕ}

def Costs (w : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw p f, n => ∀ b ∈ p.support, Costs w (f b) n
  | .ask x f, n => w x ≤ n ∧ ∀ r, Costs w (f r) (n - w x)
theorem Costs.weaken {u : Q → ℕ} {p : Prog Q R α} (h : Costs w p n) (lw : ∀ x, u x ≤ w x) (l : n ≤ m) : Costs u p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb) l
  | ask x f ih => exact ⟨(lw x).trans (h.1.trans l), fun r => ih r (h.2 r) (by have := lw x; omega)⟩
theorem Costs.mono {p : Prog Q R α} (h : Costs w p n) (l : n ≤ m) : Costs w p m := h.weaken (fun _ => le_rfl) l
theorem Costs.calls {c : Q → Bool} {p : Prog Q R α} (h : Costs w p n) (lw : ∀ x, (c x).toNat ≤ w x) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨(lw x).trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (by have := lw x; omega)⟩
theorem costs_of_calls {c : Q → Bool} {p : Prog Q R α} (h : Law.Calls c p n) (lw : ∀ x, w x ≤ d * (c x).toNat) :
    Costs w p (d * n) := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    have l := Nat.mul_le_mul_left d h.1
    exact ⟨(lw x).trans l, fun r => (ih r (h.2 r)).mono (by rw [Nat.mul_sub]; have := lw x; omega)⟩
theorem costs_add {p : Prog Q R α} {f : α → Prog Q R β} (h : Costs w p n) (h' : ∀ a, Costs w (f a) m) :
    Costs w (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact (h' a).mono (Nat.le_add_left ..)
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask x g ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => (ih r (h.2 r)).mono (by have := h.1; omega)⟩
theorem costs_le {p : Prog Q R α} {f : α → Prog Q R β} (h : Costs w p n) (h' : ∀ a, Costs w (f a) m) (l : n + m ≤ k) :
    Costs w (p >>= f) k := (costs_add h h').mono l
theorem costs_map {p : Prog Q R α} {f : α → β} (h : Costs w p n) : Costs w (f <$> p) n := costs_add (m := 0) h fun _ => trivial
theorem costs_then {p : Prog Q R α} {f : α → β} (h : Costs w p n) (l : n ≤ m) : Costs w (f <$> p) m := costs_map (h.mono l)
theorem costs_call (x : Q) (l : w x ≤ n) : Costs w (call x : Prog Q R (R x)) n := ⟨l, fun _ => trivial⟩
theorem costs_sample (p : PMF α) : Costs w (sample p : Prog Q R α) n := fun _ _ => trivial
theorem costs_drawn {p : PMF α} {f : α → Prog Q R β} (h : ∀ a, Costs w (f a) n) : Costs w (sample p >>= f) n := fun a _ => h a
theorem costs_ite {p p' : Prog Q R α} {b : Prop} [Decidable b] (h : b → Costs w p n) (h' : Costs w p' n) :
    Costs w (if b then p else p') n := by split_ifs with u; exacts [h u, h']
theorem costs_elim {x : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : Costs w p n) (h' : ∀ y, Costs w (f y) n) :
    Costs w (x.elim p f) n := by cases x; exacts [h, h' _]
theorem costs_sum {f : Fin k → Prog Q R α} {b : Fin k → ℕ} (h : ∀ i, Costs w (f i) (b i)) : Costs w (each k f) (∑ i, b i) := by
  induction k with
  | zero => trivial
  | succ k ih => exact costs_le (h 0) (fun _ => costs_add (m := 0) (ih fun i => h i.succ) fun _ => trivial) (by simp [Fin.sum_univ_succ])
theorem costs_each {f : Fin k → Prog Q R α} (h : ∀ i, Costs w (f i) n) : Costs w (each k f) (k * n) := by
  simpa using costs_sum h
theorem costs_via {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} (hr : ∀ x, Costs w' (r x) (w x)) (h : Costs w p n) :
    Costs w' (p.via r) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact costs_le (p := r x) (hr x) (fun y => ih y (h.2 y)) (by have := h.1; omega)
theorem costs_serve {p : Prog Q R α} {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (hg : ∀ x s, Costs w' (g x s) (w x))
    (h : Costs w p n) (s : σ) : Costs w' (p.serve g s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb) s
  | ask x f ih => exact costs_le (p := g x s) (hg x s) (fun y => ih y.1 (h.2 y.1) y.2) (by have := h.1; omega)
abbrev sided (w : Q → ℕ) (e : ℕ) : Q ⊕ Z → ℕ := Sum.elim w fun _ => e
theorem costs_right {e : ℕ} {p : Prog (Q ⊕ Z) (Two R V) α} (h : Costs (sided w e) p n) :
    Costs (sided w e) (right (V₀ := V₀) p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => rcases x with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩

structure Pays (L : Layer I R α I' R' α') (w' : Q' → ℕ) (e : ℕ) (w : Q → ℕ) (a b : ℕ) : Prop where
  (first : ∀ i, Costs (sided w' e) (L.first i) a) (host : ∀ x s, Costs (sided w' e) (L.host x s) (w x))
  last : ∀ y s, Costs (sided w' e) (L.last y s) b
variable {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {w'' : Q'' → ℕ} {e a b a' b' : ℕ}
theorem Pays.comp (h : Pays L w' e w a b) (h' : Pays L' w'' e w' a' b') : Pays (L.comp L') w'' e w (a' + a) (b + b') := by
  have inner : ∀ y t, Costs (sided w'' e) (L'.inner L.V y t) (sided w' e y) := by
    rintro (x | z) t; exacts [costs_right (h'.host x t), ⟨le_rfl, fun _ => trivial⟩]
  exact ⟨fun i => costs_add (costs_right (h'.first i)) fun y => costs_map (costs_serve inner (h.first _) _),
    fun x s => costs_map (costs_serve inner (h.host x _) _),
    fun y s => costs_add (costs_serve inner (h.last y _) _) fun r => costs_right (h'.last ..)⟩
theorem Pays.own (h : Pays L w' e w a b) {o : Q → Bool} {c : Q' ⊕ L.Z → Bool} {A : I → Prog Q R α} {M : ℕ} (s : Sends o A M)
    (each : ∀ x, ¬ o x → w x ≤ k) (mark : ∀ y, (c y).toNat ≤ sided w' e y) (l : a + k * M + b ≤ n) : L.Own o c A n :=
  (Hop.Pass.owns _ _ _ _ _ _ _ _ L o c A M s).2.1 (fun _ j => k * j + b) n
    ⟨fun i => Law.spends_of_calls ((h.first i).calls mark) (by omega) fun _ _ u => by omega,
      fun x t j hx => Law.spends_of_calls (((h.host x t).mono (each x hx)).calls mark) (by rw [Nat.mul_succ]; omega)
        fun _ _ u => by rw [Nat.mul_succ] at u; omega,
      fun y t j => Law.calls_mono ((h.last y t).calls mark) (by omega)⟩
end Graupel.Proof.Whole

import Rime.Proof.Lemmas.Gadget.Open

open scoped ENNReal Classical

namespace Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding

noncomputable def Ex {α : Type*} (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * f a

noncomputable def ind (p : Prop) : ℝ≥0∞ := if p then 1 else 0

structure Scheme (Rm X Gf U Dm Dt Hn : Type) where
  PR : PMF Rm
  Px : PMF X
  Pg : PMF Gf
  D : Bool → Rm → Dm
  hint : Rm → U → Gf → Hn
  rd0 : X × Gf → Dt
  rd1 : X × Gf → U → Dt
  rdB : X → Hn → Dm → U → Dt
  rdB_real : ∀ R u x g, rdB x (hint R u g) (D false R) u = rd0 (x, g)
  rdB_gad : ∀ R u x g, rdB x (hint R u g) (D true R) u = rd1 (x, g) u
  mu : PMF Dt
  Op : Dt → PMF ((X × Gf) × U)
  ok : U → Prop
  strict : Bool

variable {Rm X Gf U Dm Dt Hn : Type}

variable [Fintype U] [Nonempty U]

noncomputable def Scheme.P (S : Scheme Rm X Gf U Dm Dt Hn) : PMF (X × Gf) := prodPMF S.Px S.Pg

section ex
variable {α β : Type*}

@[simp] theorem Ex_pure (a : α) (f : α → ℝ≥0∞) : Ex (PMF.pure a) f = f a := by
  unfold Ex
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

theorem Ex_bind (p : PMF α) (q : α → PMF β) (f : β → ℝ≥0∞) :
    Ex (p.bind q) f = Ex p fun a => Ex (q a) f := by
  unfold Ex
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem Ex_map (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) : Ex (p.map g) f = Ex p fun a => f (g a) := by
  rw [PMF.map, Ex_bind]; simp [Function.comp]

theorem Ex_mono (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) : Ex p f ≤ Ex p g :=
  ENNReal.tsum_le_tsum fun a => by gcongr; exact h a

theorem Ex_mono_support (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a, p a ≠ 0 → f a ≤ g a) : Ex p f ≤ Ex p g :=
  ENNReal.tsum_le_tsum fun a => by
    by_cases ha : p a = 0
    · simp [ha]
    · gcongr; exact h a ha

theorem Ex_comm (p : PMF α) (q : PMF β) (f : α → β → ℝ≥0∞) :
    Ex p (fun a => Ex q (f a)) = Ex q fun b => Ex p fun a => f a b := by
  unfold Ex
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_left_comm]

@[simp] theorem Ex_const (p : PMF α) (c : ℝ≥0∞) : Ex p (fun _ => c) = c := by
  unfold Ex; rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem Ex_mul_left (p : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) : Ex p (fun a => c * f a) = c * Ex p f := by
  unfold Ex; rw [← ENNReal.tsum_mul_left]; simp only [mul_left_comm]

theorem Ex_add (p : PMF α) (f g : α → ℝ≥0∞) : Ex p (fun a => f a + g a) = Ex p f + Ex p g := by
  unfold Ex; simp only [mul_add, ENNReal.tsum_add]

theorem Ex_sum {κ : Type*} (p : PMF α) (t : Finset κ) (f : κ → α → ℝ≥0∞) :
    Ex p (fun a => ∑ k ∈ t, f k a) = ∑ k ∈ t, Ex p (f k) := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons k t hk ih => simp only [Finset.sum_cons, Ex_add, ih]

theorem Ex_le_const (p : PMF α) {f : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a, f a ≤ c) : Ex p f ≤ c :=
  (Ex_mono p h).trans_eq (Ex_const p c)

theorem Ex_le_of_le {p q : PMF α} {c : ℝ≥0∞} (h : ∀ a, p a ≤ c * q a) (f : α → ℝ≥0∞) :
    Ex p f ≤ c * Ex q f := by
  unfold Ex; rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun a => by rw [← mul_assoc]; gcongr; exact h a

theorem Ex_prod (p : PMF α) (q : PMF β) (f : α × β → ℝ≥0∞) :
    Ex (prodPMF p q) f = Ex p fun a => Ex q fun b => f (a, b) := by
  rw [prodPMF, Ex_bind]; simp only [Ex_map]

end ex

end Rime.Lemmas.Binding

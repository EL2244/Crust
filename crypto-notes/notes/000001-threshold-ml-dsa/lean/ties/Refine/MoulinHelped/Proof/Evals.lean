import MoulinHelped.Model.Task
import MoulinHelped.Proof.Game.Field
open Moulin Moulin.Proof MoulinHelped
/-! # Held values read at a party's points

A party computes on its points what a program computes on held values. Reading a held value at the points is linear and
sends 1 to 1, so it passes through each form in which programs combine values. -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof
variable {S : Type} [AddCommGroup S] [Module Fp S] [One S] {a : S → Fp}

/-- The reading a is linear and sends 1 to 1. -/
structure Evals (a : S → Fp) : Prop where
  (add : ∀ x y, a (x + y) = a x + a y) (smul : ∀ (c : Fp) x, a (c • x) = c * a x) (one : a 1 = 1)
theorem evals_at (pts : Bool → ℕ → Fp) : Evals fun x : Affine => x pts := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩
theorem evals_held {G : Setup} (P : Plan) (t : MoulinHelped.Task G) (i : Party G) (o : PartyState G) : Evals (P.eval t i o) := evals_at _
theorem cell_at (pts : Bool → ℕ → Fp) (b : Bool) (n : ℕ) : cell b n pts = pts b n := rfl
namespace Evals
variable (h : Evals a)
include h
/-- The reading as a linear map. -/
def lin : S →ₗ[Fp] Fp := ⟨⟨a, h.add⟩, h.smul⟩
theorem zero : a 0 = 0 := h.lin.map_zero
theorem neg (x : S) : a (-x) = -a x := h.lin.map_neg x
theorem sub (x y : S) : a (x - y) = a x - a y := h.lin.map_sub x y
theorem sum {ι : Type} (s : Finset ι) (f : ι → S) : a (∑ i ∈ s, f i) = ∑ i ∈ s, a (f i) := map_sum h.lin f s
theorem ite (p : Prop) [Decidable p] (x y : S) : a (if p then x else y) = if p then a x else a y := apply_ite ..
theorem bit (e : S) : a (MoulinHelped.bit e) = (2 : Fp)⁻¹ * (1 + a e) := by rw [MoulinHelped.bit, h.smul, h.add, h.one]
theorem ntt (f : Fin 256 → S) (k : Fin 256) : a (Proof.ntt f k) = Proof.ntt (fun i => a (f i)) k := by
  simp only [Proof.ntt, h.sum, h.smul, smul_eq_mul]
theorem intt (f : Fin 256 → S) (k : Fin 256) : a (Proof.intt f k) = Proof.intt (fun i => a (f i)) k := by
  simp only [Proof.intt, h.sum, h.smul, smul_eq_mul]
theorem slot (x : ℕ → S) (b k : ℕ) : a (MoulinHelped.slot x b k) = MoulinHelped.slot (fun i => a (x i)) b k := h.ntt ..
theorem below (n : ℕ) (x : ℕ → S) (i : ℕ) : a (MoulinHelped.below n x i) = MoulinHelped.below n (fun j => a (x j)) i := by
  unfold MoulinHelped.below; split_ifs; exacts [rfl, h.zero]
theorem onDigit (f : ℕ → Fp) (l u p : S) : a (MoulinHelped.onDigit f l u p) =
    f 0 + (f 1 - f 0) * a l + (f 2 - f 0) * a u + (f 0 - f 1 - f 2 + f 3) * a p := by
  simp only [MoulinHelped.onDigit, h.add, h.smul, h.one, mul_one]
theorem numVal (x : MoulinHelped.Num S) : a x.val = ∑ j ∈ range (2 * x.g), (2 : Fp) ^ j * a (x.bits j) := by
  simp only [Num.val, h.sum, h.smul]
end Evals
end Refine.Helped

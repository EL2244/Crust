import Graupel.Flat.Proof.Plan.Lower
import Common.Tools.GaussVec
import Common.Tools.Mean
/-! # Flat Graupel: a shut attempt shows nothing of its response -/
noncomputable section
namespace Graupel.Flat.Signer.Swap
open Classical Function Common
open Graupel.Proof.Sign (Caps Held raised)
variable {Q' σ : Type} {R : Q' → Type}

theorem val_shift {N : ℕ} [NeZero N] (b : ZMod N) (n : ℕ) : ∃ m : ℕ, (b + n).val + N * m = b.val + n :=
  ⟨(b.val + n) / N, by
    rw [show b + n = ((b.val + n : ℕ) : ZMod N) by simp, ZMod.val_natCast]; exact Nat.mod_add_div _ _⟩
/-- Adds the numbers a. -/
def adding (N : ℕ) {n : ℕ} (a : Fin n → ℕ) : (Fin n → ZMod N) ≃ (Fin n → ZMod N) := Equiv.addRight fun i => (a i : ZMod N)
theorem val_adding {N n : ℕ} [NeZero N] (a : Fin n → ℕ) (b : Fin n → ZMod N) (i : Fin n) :
    ∃ m : ℕ, (adding N a b i).val + N * m = (b i).val + a i := val_shift (b i) (a i)
theorem cast_shift {N : ℕ} (e : ℤ) (a m : ℕ) : ((e + (a - N * m) : ℤ) : ZMod N) = a + e := by
  push_cast; rw [ZMod.natCast_self, zero_mul, sub_zero, add_comm]
theorem centre_shift {v b z m r p t : ℕ} (u : ℝ) (hp : p ≠ 0) (h : v + r * 2 ^ t * p * m = b + z * (2 ^ t * p)) :
    (2 : ℝ) ^ 8 * v / (2 ^ t * p) - u = 2 ^ 8 * b / (2 ^ t * p) - u + (((2 ^ 8 * z : ℕ) - (2 ^ 8 * r : ℕ) * m : ℤ) : ℝ) := by
  have e : (v : ℝ) + r * 2 ^ t * p * m = b + z * (2 ^ t * p) := by exact_mod_cast h
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  rw [eq_sub_of_add_eq e]; push_cast; field_simp; ring
/-- The masks moved by z, in units of the grid. -/
def moved (bits : ℕ) (z : Vec 5 Fq) : Masks bits ≃ Masks bits :=
  adding (q * 2 ^ bits * P4) fun i => (z i).val * (2 ^ bits * P4)
theorem covered_moved (C : Caps) (x : Close) (z : Vec 5 Fq) (b : Masks C.bits) :
    covered C x 0 (moved C.bits z b) = covered C x z b := by
  choose m hm using val_adding (fun i => (z i).val * (2 ^ C.bits * P4)) b
  have centre (i) : (2 : ℝ) ^ 8 * (moved C.bits z b i).val / (2 ^ C.bits * P4) - x.u' i = _ :=
    centre_shift (x.u' i) (by decide) (hm i)
  unfold covered
  simp only [centre]
  rw [← Gauss.each_gauss_map_add (s := fun _ => x.width) (fun _ => x.pos.2.ne'), PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun e => funext fun i => ?_)
  simp only [comp, raised, Pi.add_apply, Pi.zero_apply, ZMod.val_zero, mul_zero, Nat.cast_zero, zero_add]
  exact cast_shift (e i) _ _
theorem covered_unif (C : Caps) (x : Close) (z : Vec 5 Fq) :
    (unif (Masks C.bits)).bind (covered C x z) = (unif (Masks C.bits)).bind (covered C x 0) := by
  conv_rhs => rw [← unif_map_equiv (moved C.bits z), PMF.bind_map]
  exact congrArg _ (funext fun b => (covered_moved C x z b).symm)

/-- Two picks that show the same on the true key. -/
def Same (h h' : Held) : Prop := h.2.1.v = h'.2.1.v ∧ h.2.1.accepts (rangeOf h.2.1.v) = h'.2.1.accepts (rangeOf h.2.1.v) ∧
  (h.2.1.accepts (rangeOf h.2.1.v) → h.2.2 = h'.2.2)
/-- Two attempts that show the same at close. -/
def Like (d d' : Try) : Prop :=
  d.report = d'.report ∧ d.gk = d'.gk ∧ ∃ h ∈ d.held, ∃ h' ∈ d'.held, d.report.Names d.gk → Same h h'
theorem released_iff (x : Close) {d : Try} {h : Held} (e : h ∈ d.held) : Released x d ↔
    x.agreed ∧ d.report.Names d.gk ∧ x.value = h.2.1.v ∧ h.2.1.accepts (rangeOf h.2.1.v) := by
  simp only [Released, Option.mem_def.1 e, Option.mem_def, Option.some.injEq, exists_eq_left', Shut, Lock.Picked.delta,
    Lock.Picked.rejected, not_or, not_not]
  refine and_congr_right fun _ => ⟨fun ⟨⟨n, a⟩, b⟩ => ?_, fun ⟨n, a, b⟩ => ?_⟩
  · have v : x.value = h.2.1.v := Fin.ext (by omega)
    exact ⟨n, v, by by_contra c; rw [v, if_neg c] at a; exact one_ne_zero a⟩
  · rw [a, if_pos b]; exact ⟨⟨n, rfl⟩, sub_self _⟩
theorem Like.released {d d' : Try} (h : Like d d') (x : Close) : Released x d ↔ Released x d' := by
  obtain ⟨r, g, a, e, a', e', s⟩ := h
  rw [released_iff x e, released_iff x e', ← r, ← g]
  exact and_congr_right fun _ => and_congr_right fun n => by rw [← (s n).1, (s n).2.1]
theorem Like.unlocked {d d' : Try} (h : Like d d') (C : Caps) (M : ZMatrix) (x : Close) (s : σ) :
    unlocked (R := R) C M (unif _) x d s = unlocked C M (unif _) x d' s := by
  have rel := h.released x
  obtain ⟨-, -, a, e, a', e', same⟩ := h
  unfold Signer.unlocked closing
  rw [Option.mem_def.1 e, Option.mem_def.1 e']
  by_cases r : Released x d
  · obtain ⟨-, n, -, acc⟩ := (released_iff x e).1 r
    rw [if_pos r, if_pos (rel.1 r)]; simp only [Option.elim, (same n).2.2 acc]
  · rw [if_neg r, if_neg (mt rel.2 r)]; simp only [Option.elim]
    rw [covered_unif C x a.2.2, covered_unif C x a'.2.2]
end Graupel.Flat.Signer.Swap

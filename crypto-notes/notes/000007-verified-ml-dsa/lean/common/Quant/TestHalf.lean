import Quant.TestSum
/-! One classical query does not decide the parity of two values. -/
namespace MlDsa.Quant.Test
open Skel Skel.Q Skel.Dist
open Problems (Y)
attribute [local irreducible] FinSum.funsOn lsum
variable (p : Bool → XQ)

def check (o : Bool) : Prog XQ Y Bool := .ask (p false) fun a => .ask (p true) fun b => .ret (o == (bit a ^^ bit b))
theorem half (f : Bool → Bool) (hf : f true = !f false) : (unif (FinSum.univ Y)).E (fun y => ind (f (bit y))) = 1 / 2 := by
  let e : Y := fun _ => 1
  have a := lsum_invol full.nodup full.all (xorY · e) (fun y => xor_xor y e) fun y => ind (f (bit y))
  have m := mass_unif (List.ne_nil_of_mem (full.all e))
  have s : (unif (FinSum.univ Y)).E (fun y => ind (f (bit (xorY y e))) + ind (f (bit y))) = 1 := by
    rw [← m]
    refine E_congr _ fun y => ?_
    rw [bit_xor, show bit e = true from (by decide : (1 : Fin 256).val.testBit 0 = true)]
    cases bit y <;> simp only [Bool.false_xor, Bool.xor_self, hf] <;> cases f false <;> decide +kernel
  rw [E_add, E_unif, a, ← E_unif] at s
  generalize (unif (FinSum.univ Y)).E (fun y => ind (f (bit y))) = x at s ⊢
  grind
theorem check_half (hp : p false ≠ p true) (o : Bool) (τ : Table XQ Y) (h : look τ (p false) = none ∨ look τ (p true) = none) :
    ((check p o).run (lazy (FinSum.univ Y)) τ).E (fun r => ind r.1) ≤ 1 / 2 := by
  have h0 : (0 : Rat) ≤ 1 / 2 := by decide +kernel
  have two : ∀ a τ', look τ' (p true) = none →
      (lazy (FinSum.univ Y) τ' (p true)).E (fun r => ind (o == (bit a ^^ bit r.1))) ≤ 1 / 2 := fun a τ' e => by
    rw [E_lazy_none e]
    exact le_of_eq' (half (fun b => o == (bit a ^^ b)) (by cases o <;> cases bit a <;> rfl))
  simp only [check, Prog.run, E_bind, E_pure]
  cases h1 : look τ (p true) with
  | none =>
    cases h2 : look τ (p false) with
    | some a => rw [E_lazy_some h2]; exact two a τ h1
    | none => rw [E_lazy_none h2]; exact E_le_const _ h0 fun a _ => two a _ (by simp only [look, if_neg hp, h1])
  | some b =>
    rw [E_lazy_none (h.resolve_right (by rw [h1]; exact nofun))]
    refine le_of_eq' (Eq.trans (E_congr _ fun a => E_lazy_some (y := b) (by simp only [look, if_neg hp, h1]) _) ?_)
    exact half (fun a => o == (a ^^ bit b)) (by cases o <;> cases bit b <;> rfl)
theorem one_half (hp : p false ≠ p true) (P : Prog XQ Y Bool) (n : Nat) (hP : Prog.Budget (fun _ => 1) P n) (τ : Table XQ Y)
    (h : (look τ (p false) = none ∧ look τ (p true) = none ∧ n ≤ 1) ∨
      ((look τ (p false) = none ∨ look τ (p true) = none) ∧ n = 0)) :
    ((P.bind (check p)).run (lazy (FinSum.univ Y)) τ).E (fun r => ind r.1) ≤ 1 / 2 := by
  have h0 : (0 : Rat) ≤ 1 / 2 := by decide +kernel
  induction P generalizing n τ with
  | ret o => exact check_half p hp o τ (h.elim (fun a => .inl a.1) And.left)
  | coin d k ih =>
    simp only [Prog.bind, Prog.run, E_bind]
    exact E_le_const _ h0 fun b hb => ih b n (hP b hb) τ h
  | ask x k ih =>
    have h1 : 1 ≤ n := hP.1
    obtain ⟨a, b, c⟩ := h.resolve_right fun z => by omega
    simp only [Prog.bind, Prog.run, E_bind]
    cases e : look τ x with
    | some y => rw [E_lazy_some e]; exact ih y _ (hP.2 y) τ (.inr ⟨.inl a, Nat.sub_eq_zero_of_le c⟩)
    | none =>
      rw [E_lazy_none e]
      refine E_le_const _ h0 fun y _ => ih y _ (hP.2 y) _ (.inr ⟨?_, Nat.sub_eq_zero_of_le c⟩)
      by_cases z : x = p false
      · exact .inr (by simp only [look, z, if_neg hp, b])
      · exact .inl (by simp only [look, if_neg z, a])
/-- **One classical query gives it with chance one half at most.** -/
theorem classical_half (hp : p false ≠ p true) (P : Prog XQ Y Bool) (hP : Prog.Budget (fun _ => 1) P 1) :
    ((P.bind (check p)).run (lazy (FinSum.univ Y)) []).Pr (·.1) ≤ 1 / 2 := one_half p hp P 1 hP [] (.inl ⟨rfl, rfl, Nat.le_refl 1⟩)

end MlDsa.Quant.Test

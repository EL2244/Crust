import Frm.AdExtQuad
import Frm.UovRank
namespace Frm.Oil
open Skel Skel.Dist Lean.Grind Arith Unif Frm.Ad.Ext

/-- The field with two elements. -/
def F2 : Type := Fin 2
instance : CommRing F2 := inferInstanceAs (CommRing (Fin 2))
instance : DecidableEq F2 := inferInstanceAs (DecidableEq (Fin 2))
instance : FinT F2 := ⟨[0, 1], by decide, (by decide : ∀ a : Fin 2, a ∈ [0, 1])⟩
instance : Field F2 where
  inv := id
  div a b := a * b
  zpow := ⟨fun a n => a ^ n.natAbs⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := by decide
  inv_zero := rfl
  mul_inv_cancel {a} := (by decide : ∀ a : Fin 2, a ≠ 0 → a * a = 1) a
  zpow_zero := Semiring.pow_zero
  zpow_succ := Semiring.pow_succ
  zpow_neg a n := congrArg (fun k : Nat => a ^ k) (Int.natAbs_neg n)

section
variable {K : Type} [Field K] [FinT K] {a b : K}
instance [DecidableEq K] : DecidableEq (Ad.Ext.Quad a b) := fun x y =>
  decidable_of_iff (x.re = y.re ∧ x.im = y.im) ⟨fun e => Ad.Ext.Quad.ext e.1 e.2, fun e => e ▸ ⟨rfl, rfl⟩⟩
instance : FinT (Ad.Ext.Quad a b) :=
  ⟨(univ (K × K)).map fun x => ⟨x.1, x.2⟩, nodup_map_of_injOn _ nodup_univ fun _ _ _ _ e => Prod.ext (congrArg Ad.Ext.Quad.re e) (congrArg Ad.Ext.Quad.im e),
    fun x => List.mem_map.2 ⟨(x.re, x.im), mem_univ _, rfl⟩⟩
omit [Field K] in
theorem card_quad : card (Ad.Ext.Quad a b) = card K * card K := (List.length_map _).trans (length_pairs _ _)
theorem noRoot [DecidableEq K] (e : (univ K).all (fun x => x * x - a * x - b ≠ 0) = true) : NoRoot a b :=
  ⟨fun x => of_decide_eq_true (List.all_eq_true.1 e x (mem_univ x))⟩
end

instance : NoRoot (1 : F2) 1 := noRoot (by decide +kernel)
abbrev F4 := Ad.Ext.Quad (1 : F2) 1
instance : NoRoot (1 : F4) ⟨0, 1⟩ := noRoot (by decide +kernel)
/-- The field with 16 elements, as F₄[t] / (t² + t + ω). -/
abbrev F16 := Ad.Ext.Quad (1 : F4) ⟨0, 1⟩
instance : NoRoot (1 : F16) ⟨0, ⟨0, 1⟩⟩ := noRoot (by decide +kernel)
/-- The field with 256 elements, as a quadratic extension of F16. -/
abbrev F256 := Ad.Ext.Quad (1 : F16) ⟨0, ⟨0, 1⟩⟩

/-- **The numbers at fields of these sizes.** -/
theorem uov_fields {Sa Sa' : Type} [Mod F256 Sa] [Mod F16 Sa'] (salt : Dist Sa) (salt' : Dist Sa') :
    card F256 = 256 ∧ card F16 = 16 ∧
    (let S := uov (unifT (UKey F256 68 44 44)) salt;
      (2 ^ 64 : Nat) * S.gen.E (fun k => S.fails k ^ 34) ≤ 1 / 2 ^ 206) ∧
    (let S := uov (unifT (UKey F16 96 64 64)) salt';
      (2 ^ 64 : Nat) * S.gen.E (fun k => S.fails k ^ 48) ≤ 1 / 2 ^ 123) :=
  have c : card F16 = 16 := by rw [card_quad, card_quad]; rfl
  have c' : card F256 = 256 := by rw [card_quad, c]
  ⟨c', c, (uov_numbers salt 34).1 c' (Nat.le_refl _), (uov_numbers salt' 48).2 c (Nat.le_refl _)⟩
end Frm.Oil

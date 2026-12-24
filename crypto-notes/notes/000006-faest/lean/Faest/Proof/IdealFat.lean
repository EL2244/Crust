import Faest.Spec.IdealCipher
import Faest.Proof.SimBadBody
/-! `K`-bounded `H₄`. -/
namespace Faest.Ideal
open Prog SimBad
variable {C : Ctx}

def FatK (K : Nat) (H : D4 C → C.Ans) : Prop :=
  ∃ mu v, K + 1 ≤ (Enum.elems : List (BitVec 128)).countP fun p => (H (p, mu)).setWidth 128 = v

theorem avg_fatK (hP : Ctx.ParamsOK C.P) (K : Nat) : avg (fun H : D4 C → C.Ans => ind (FatK K H)) ≤ C.deltaK K := by
  have h1 : ∀ x ∈ (Enum.elems : List (C.Mu × BitVec 128)),
      avg (fun H : D4 C → C.Ans => ind (K + 1 ≤ (Enum.elems : List (BitVec 128)).countP
        fun p => (H (p, x.1)).setWidth 128 = x.2)) ≤ 1 / (Ctx.fact (K + 1) : Rat) := by
    intro x _
    have := avg_ind_count_ge (D := D4 C) (B := C.Ans) (fun b => decide (b.setWidth 128 = x.2))
      (ρ := 1 / 2 ^ 128) (by grind) (by simp [avg_ind_setWidth_eq (le_M hP)])
      ((Enum.elems : List (BitVec 128)).map fun p => (p, x.1))
      (nodup_map_of_inj Enum.nodup fun a b h => (Prod.mk.inj h).1) (K + 1)
    have hl : (((Enum.elems : List (BitVec 128)).map fun p => (p, x.1)).length : Rat) * (1 / 2 ^ 128) = 1 := by
      have : (Enum.elems : List (BitVec 128)).length = 2 ^ 128 := card_bitVec 128
      rw [List.length_map, this]; simp; grind
    have h1p : ∀ n : Nat, (1 : Rat) ^ n = 1 := fun n => by
      induction n with
      | zero => exact Rat.pow_zero _
      | succ n ih => rw [Rat.pow_succ, ih, Rat.mul_one]
    rw [hl, h1p, fact_eq] at this
    simpa [List.countP_map, Function.comp_def] using this
  have h2 := avg_ind_exists_le_mul _ _ h1
  have hl : (Enum.elems : List (C.Mu × BitVec 128)).length = 2 ^ (2 * C.P.lam + 128) := by
    have := card_prod (α := C.Mu) (β := BitVec 128)
    rw [card_bitVec, card_bitVec, ← Nat.pow_add] at this; exact this
  rw [hl] at h2
  refine Rat.le_trans (avg_mono fun H => ind_mono ?_) (Rat.le_trans h2 ?_)
  · rintro ⟨mu, v, h⟩; exact ⟨(mu, v), Enum.complete _, h⟩
  · simp [Ctx.deltaK, Rat.natCast_pow, Rat.div_def]

theorem avg_ivK {K : Nat} {H : D4 C → C.Ans} (h : ¬FatK K H) (mu : C.Mu) (v : BitVec 128) :
    avg (fun p => ind ((H (p, mu)).setWidth 128 = v)) ≤ K / 2 ^ 128 := by
  have h1 := avg_ind_countP fun p : BitVec 128 => decide ((H (p, mu)).setWidth 128 = v)
  simp only [decide_eq_true_eq, card_bitVec] at h1
  simp only [h1, Rat.natCast_pow]
  refine div_le_div_right' (by grind) (Rat.natCast_le_natCast.2 ?_)
  exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun h' => h ⟨mu, v, h'⟩)

end Faest.Ideal

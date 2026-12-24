import Gyre.Async.Proof.Arith.PrepNum
import Gyre.Async.Proof.Circuit.PrepDefs
open Gyre.Async.Arith Common Common.Coin

noncomputable section
namespace Gyre.Async.Circuit.Prep
open Classical Finset
open Gyre.Async.Arith.Prepare (nth_of_lt numbers numbers_bit)

variable {α : Type}

attribute [local irreducible] Coin.unif

abbrev Use := (Fin 2830 × Fin 23) ⊕ (Fin (5 * 256) × Fin 6) ⊕ (Fin (6 * 256) × Fin 1) ⊕ (Fin (6 * 256) × Fin 4)

def Use.place : Use → Fin 80450
  | .inl (s, i) => ⟨23 * s + i, by omega⟩
  | .inr (.inl (c, j)) => ⟨65090 + 6 * c + j, by omega⟩
  | .inr (.inr (.inl (c, j))) => ⟨72770 + c + j, by omega⟩
  | .inr (.inr (.inr (c, j))) => ⟨74306 + 4 * c + j, by omega⟩

theorem Use.place_injective : Function.Injective Use.place := by
  rintro (⟨a, i⟩ | ⟨a, i⟩ | ⟨a, i⟩ | ⟨a, i⟩) (⟨b, j⟩ | ⟨b, j⟩ | ⟨b, j⟩ | ⟨b, j⟩) h <;>
    simp only [Use.place, Fin.mk.injEq] at h <;>
    first
    | (obtain rfl : a = b := Fin.ext (by omega); obtain rfl : i = j := Fin.ext (by omega); rfl)
    | (exfalso; omega)

def Use.group : (Use → Fin 2) ≃ (Fin 2830 → Fin 23 → Fin 2) × Rest :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans <| Equiv.prodCongr (Equiv.curry _ _ _) <|
  (Equiv.sumArrowEquivProdArrow _ _ _).trans <| Equiv.prodCongr (numbers _ 6 (63 + 1) rfl) <|
  (Equiv.sumArrowEquivProdArrow _ _ _).trans <| Equiv.prodCongr (numbers _ 1 (1 + 1) rfl) (numbers _ 4 16 rfl)

theorem fits_group (bits : Fin 80450 → Fin 2) : Fits (nth fun i => ((bits i).val : Fq))
    (Use.group (bits ∘ Use.place)).1 (Use.group (bits ∘ Use.place)).2 where
  slot s i := by
    rw [nth_of_lt _ (by omega)]
    rfl
  lam c j hj := by
    rw [nth_of_lt _ (by omega)]
    exact congrArg Nat.cast (numbers_bit (w := 6) rfl (fun p => bits (Use.place (.inr (.inl p)))) c hj).symm
  lam' c := by
    rw [nth_of_lt _ (by omega)]
    have h := numbers_bit (w := 1) (m := 1 + 1) rfl (fun p => bits (Use.place (.inr (.inr (.inl p))))) c (j := 0) one_pos
    rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt (Fin.isLt _)] at h
    exact congrArg Nat.cast h.symm
  u c j hj := by
    rw [nth_of_lt _ (by omega)]
    exact congrArg Nat.cast (numbers_bit (w := 4) rfl (fun p => bits (Use.place (.inr (.inr (.inr p))))) c hj).symm

theorem cut_bits {k : (Fin 80450 → Fin 2) → Coin.P α} {k' : (Fin 2830 → Fin 23 → Fin 2) × Rest → Coin.P α}
    (h : ∀ bits τ, Fits (nth fun i => ((bits i).val : Fq)) τ.1 τ.2 → Eqv (k bits) (k' τ)) :
    Eqv (Coin.unif (Fin 80450 → Fin 2) >>= k) (Coin.unif ((Fin 2830 → Fin 23 → Fin 2) × Rest) >>= k') :=
  (Eqv.bind_right fun bits _ => h bits _ (fits_group bits)).trans <|
    (Eqv.unif_comp Use.place_injective fun w => k' (Use.group w)).trans (Eqv.unif_equiv Use.group k').symm

end Gyre.Async.Circuit.Prep

import Selection.Proof.Mqom.Field
/-! The products and the embedding of field.rs on words of 16 bits. -/
namespace Refine.Mqom
open Faest Selection.Mqom

def wide (x : GF 8) : BitVec 16 := x.val.setWidth 16
theorem wide_add (x y : GF 8) : wide (x + y) = wide x ^^^ wide y := by simp [wide]

def fold (x : BitVec 16) : BitVec 16 := x &&& 255 ^^^ x >>> 8 ^^^ x >>> 8 <<< 1 ^^^ x >>> 8 <<< 3 ^^^ x >>> 8 <<< 4

theorem xor_and (x y k : BitVec 16) : (x ^^^ y) &&& k = x &&& k ^^^ y &&& k := by
  ext i; simp [Bool.and_xor_distrib_right]

theorem fold_xor (x y : BitVec 16) : fold (x ^^^ y) = fold x ^^^ fold y := by
  simp only [fold, xor_and, BitVec.ushiftRight_xor_distrib, BitVec.shiftLeft_xor_distrib]; ac_rfl

def product (a b : BitVec 16) : BitVec 16 := fold <| fold <|
  ((a &&& 73) * (b &&& 73) ^^^ (a &&& 146) * (b &&& 36) ^^^ (a &&& 36) * (b &&& 146)) &&& 37449 |||
  ((a &&& 73) * (b &&& 146) ^^^ (a &&& 146) * (b &&& 73) ^^^ (a &&& 36) * (b &&& 36)) &&& 9362 |||
  ((a &&& 73) * (b &&& 36) ^^^ (a &&& 146) * (b &&& 146) ^^^ (a &&& 36) * (b &&& 73)) &&& 18724

/-- Every third bit, from bit `i` on. -/
def mask (i : Fin 3) : BitVec 16 := 37449 <<< i.val
def third (i : Fin 3) (x : GF 8) : GF 8 := ⟨x.val &&& (mask i).setWidth 8⟩

theorem thirds (x : GF 8) : x = third 0 x + third 1 x + third 2 x ∧ wide x &&& 73 = wide (third 0 x) ∧
    wide x &&& 146 = wide (third 1 x) ∧ wide x &&& 36 = wide (third 2 x) ∧ ∀ i, third i (third i x) = third i x := by
  obtain ⟨x⟩ := x; revert x; decide +kernel

theorem product_thirds : ∀ (i : Fin 3) (x : BitVec 8), third i ⟨x⟩ = ⟨x⟩ → ∀ (j : Fin 3) (y : BitVec 8), third j ⟨y⟩ = ⟨y⟩ →
    fold (fold (wide ⟨x⟩ * wide ⟨y⟩ &&& mask (i + j))) = wide (⟨x⟩ * ⟨y⟩) := by decide +kernel

theorem or_masks (x y z : BitVec 16) :
    x &&& 37449 ||| y &&& 9362 ||| z &&& 18724 = x &&& mask 0 ^^^ y &&& mask 1 ^^^ z &&& mask 2 := by
  have h : ∀ i : Fin 16, ∀ a b c : Bool, ((a && (37449#16)[i] || b && (9362#16)[i] || c && (18724#16)[i]) =
    ((a && (mask 0)[i] ^^ b && (mask 1)[i]) ^^ c && (mask 2)[i])) := by decide
  ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_xor]; exact h ⟨i, hi⟩ _ _ _

theorem product_wide (x y : GF 8) : product (wide x) (wide y) = wide (x * y) := by
  obtain ⟨hx, x0, x1, x2, ix⟩ := thirds x
  obtain ⟨hy, y0, y1, y2, iy⟩ := thirds y
  have h (i j k) (e : i + j = k) : fold (fold (wide (third i x) * wide (third j y) &&& mask k)) = wide (third i x * third j y) :=
    e ▸ product_thirds i _ (ix i) j _ (iy j)
  rw [product, or_masks, x0, x1, x2, y0, y1, y2]
  simp only [xor_and, fold_xor, h 0 0 0 rfl, h 1 2 0 rfl, h 2 1 0 rfl, h 0 1 1 rfl, h 1 0 1 rfl, h 2 2 1 rfl,
    h 0 2 2 rfl, h 1 1 2 rfl, h 2 0 2 rfl, ← wide_add]
  congr 1; grind

theorem low_wide (a : BitVec 16) : a &&& 255 = wide (L.lo a) := by
  have h : ∀ i : Fin 16, (255#16)[i] = decide (i.val < 8) := by decide
  ext i hi; have := h ⟨i, hi⟩; simp_all [wide, L.lo, Bool.and_comm]
theorem high_wide (a : BitVec 16) : a >>> 8 = wide (L.hi a) := by
  ext i hi; by_cases c : i < 8 <;> simp [wide, L.hi, c]; exact BitVec.getLsbD_of_ge _ _ (by omega)
theorem join_wide (x y : GF 8) : wide x ||| wide y <<< 8 = y.val ++ x.val := by
  apply bv_ext; intro i hi; rw [BitVec.getLsbD_append]
  by_cases c : i < 8 <;> simp [wide, c, hi, show i - 8 < 16 by omega]
  exact fun h => absurd (BitVec.lt_of_getLsbD h) c

theorem karatsuba (a b : BitVec 16) :
    wide (L.lo a * L.lo b) ^^^ wide (L.hi a * L.hi b * ⟨0x20⟩) |||
      (wide ((L.lo a + L.hi a) * (L.lo b + L.hi b)) ^^^ wide (L.lo a * L.lo b)) <<< 8 = mul16 a b := by
  rw [← wide_add, ← wide_add, join_wide]
  refine L.ext16 ?_ ?_ <;> simp only [L.lo_append, L.hi_append, L.lo_mul, L.hi_mul]; grind

def embedded (n : BitVec 16) : BitVec 16 :=
  (n ^^^ n >>> 2) &&& 1 ||| n &&& 4 ||| n <<< 1 &&& 8 ||| (n <<< 1 ^^^ n <<< 2) &&& 16 ||| (n <<< 2 ^^^ n <<< 4) &&& 32 |||
    (n <<< 4 ^^^ n <<< 5) &&& 64 ||| (n <<< 4 ^^^ n <<< 6) &&& 128

theorem embedded_eq {P : Selection.Mqom.Params} (h : P = .fast ∨ P = .short) (x : BitVec 8) :
    embedded (x.setWidth 16) = (lift (P := P) (x.extractLsb' 0 P.base)).val.setWidth 16 := by
  rcases h with rfl | rfl <;> revert x <;> decide +kernel

end Refine.Mqom

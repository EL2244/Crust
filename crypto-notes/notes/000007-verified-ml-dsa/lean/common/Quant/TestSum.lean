import Quant.Usual
import Quant.Q.Bridge
/-! Signs and sums. -/
namespace MlDsa.Quant.Test
open Skel Skel.Q Skel.Dist
open Problems (Y)
attribute [local irreducible] FinSum.funsOn
set_option exponentiation.threshold 600

def bit (y : Y) : Bool := (y 0).val.testBit 0
def sg (b : Bool) : Rat := if b then -1 else 1
theorem bit_xor (a b : Y) : bit (xorY a b) = (bit a ^^ bit b) := Nat.testBit_xor ..
theorem sg_xor (a b : Bool) : sg (a ^^ b) = sg a * sg b := by cases a <;> cases b <;> decide +kernel
theorem sg_sq (a : Bool) : sg a * sg a = 1 := by cases a <;> decide +kernel
theorem full : Full (FinSum.univ Y) := ⟨FinSum.nodup_univ, FinSum.mem_univ⟩
/-- The amplitude 2^-257. -/
def amp : Rat := 1 / 2 ^ 257
abbrev J := Y × Bool
theorem card_two {β : Type} [FinSum.FinT β] {n : Nat} (h : FinSum.card β = n) : (FinSum.univ (β × Bool)).length = n * 2 :=
  h ▸ FinSum.card_prod β Bool
theorem cardY : FinSum.card Y = 2 ^ 512 := by rw [FinSum.card_fun, FinSum.card_fin, FinSum.card_fin]
theorem cardJ : ((FinSum.univ J).length : Rat) * (amp * amp) = 1 / 2 := by
  have e : ∀ n : Nat, n = 2 ^ 512 * 2 → (n : Rat) * (amp * amp) = 1 / 2 := fun n h => by rw [h]; decide +kernel
  exact e _ (card_two cardY)
theorem sum_sq : lsum (FinSum.univ J) (fun j => amp * sg (bit j.1) * (amp * sg (bit j.1))) = 1 / 2 := by
  have e : ∀ a x : Rat, x * x = 1 → a * x * (a * x) = a * a := fun a x h => by grind
  exact (lsum_congr fun j _ => e amp _ (sg_sq _)).trans ((lsum_const ..).trans cardJ)
theorem bessel {ι : Type} (u : List ι) (f g : ι → Rat) (hf : lsum u (fun j => f j * f j) = 1 / 2) :
    2 * (lsum u (fun j => f j * g j) * lsum u fun j => f j * g j) ≤ lsum u fun j => g j * g j := by
  generalize ha : lsum u (fun j => f j * g j) = a
  have h := lsum_nonneg (u := u) (f := fun j => (g j - 2 * a * f j) * (g j - 2 * a * f j)) fun j _ => sq_nn _
  rw [lsum_congr (g := fun j => g j * g j + ((-4 * a) * (f j * g j) + (4 * a * a) * (f j * f j))) fun j _ => by grind,
    lsum_add, lsum_add, lsum_mul_left, lsum_mul_left, ha, hf] at h
  grind

theorem sum_two {β : Type} [FinSum.FinT β] (f : Bool × β → Rat) : lsum (FinSum.univ (Bool × β)) f =
    lsum (FinSum.univ β) (fun j => f (false, j)) + lsum (FinSum.univ β) fun j => f (true, j) := by
  show lsum (FinSum.pairs [false, true] (FinSum.univ β)) f = _
  unfold FinSum.pairs
  rw [lsum_flatMap, lsum_cons, lsum_cons, lsum_nil, lsum_map, lsum_map, Rat.add_zero]

end MlDsa.Quant.Test

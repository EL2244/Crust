import Model.LK.Defs
import Model.LK.Slots
import Model.LK.Sem
/-! Γ and the tested values from the slots. -/
namespace LK
open Lean.Grind MM MM.Pg Fields E2E
open Sig (NP iv sumTo sumTo_congr)
open Sig.Circ (numN numR bit Segs)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Sig.sumTo

def castP (a : NP Int) : NP FP := ⟨fun k => (a.f k : FP), fun i => by rw [a.anti, Ring.intCast_neg]⟩
theorem cast_auto (a : NP Int) (k : Int) : (castP a * (castP a).conj).f k = (((Lighter.Level.auto a).f k : Int) : FP) := by
  rw [Lighter.Level.auto, NP.mul_f, NP.mul_f, Sig.intCast_sumTo]
  exact sumTo_congr fun i _ => by rw [Ring.intCast_mul, NP.conj_f, NP.conj_f]; rfl

theorem om_eq : realC.ω = om := rfl
theorem neg_one_sub (a b : FP) : a + -1 * b = a - b := by grind
theorem sq_int (a : Int) : a ^ 2 = a * a := by grind
theorem gHalf_eq (b : Nat) : (gHalf b : FP) = ((((if b < 7 then 2 else 12 : Nat) : Nat) : Int) : FP) := by
  unfold gHalf; split <;> decide +kernel
theorem castP_coeff (a : NP Int) (j : Nat) : (castP a).coeff j = ((a.coeff j : Int) : FP) := rfl
theorem swap3 (a b c : FP) : a * b * c = a * c * b := by grind
theorem gam_cast {v : Nat → FP} {key : Nat → Int} (n : Nat) (hn : n ≤ 15) (hv : ∀ i, i < 3840 → v i = (key i : FP))
    (w : Nat → FP) {m : Nat} (hm : m < 256) :
    gamV realC (γV realC v n w) m = sumTo n fun b => w b * (((Lighter.Level.auto (polys key b)).coeff m : Int) : FP) := by
  have sl : ∀ b, b < n → ∀ k, slotV realC k (fun j => v (256 * b + j)) = slotL k (castP (polys key b)).coeff := fun b hb k => by
    unfold slotV slotL
    rw [om_eq]
    exact sumTo_congr fun j hj => by
      dsimp only
      rw [hv _ (by omega), castP_coeff, polys, NP.coeff_ofCoeffs _ hj]
  have la : ∀ m, lauV realC (γV realC v n w) m = laurent (fun k => sumTo n fun b =>
      w b * slotL k (castP (polys key b)).coeff * slotL ((648 - k) % 648) (castP (polys key b)).coeff) m := fun m => by
    unfold lauV laurent
    rw [om_eq]
    refine congrArg _ (sumTo_congr fun k hk => congrArg _ ?_)
    unfold γV
    refine sumTo_congr fun b hb => ?_
    rw [sl b hb, sl b hb]
    by_cases c : k ≤ 324
    · rw [show min k (648 - k) = k by omega]
    · rw [show min k (648 - k) = (648 - k) % 648 by omega, show (648 - (648 - k) % 648) % 648 = k by omega, swap3]
  have u := congrArg (fun a : NP FP => a.coeff m) (unslot_mul n w (fun b => castP (polys key b)) fun b => castP (polys key b))
  simp only [unslot, NP.coeff_ofCoeffs _ hm] at u
  rw [gamV, la, la, neg_one_sub, u, NP.coeff, NP.sumTo_f]
  exact sumTo_congr fun b _ => by rw [NP.C_mul_f, cast_auto, NP.coeff]

theorem pair_cast (g : Nat → FP) (c : Nat → Int) (h : ∀ m, m < 256 → g m = (c m : FP)) {j : Nat} (hj : j < 64) :
    g (j + 1) * g (j + 1) + (if j < 63 then g (127 - j) else 0) * (if j < 63 then g (127 - j) else 0) =
      ((c (j + 1) ^ 2 + (if j + 1 < 64 then c (128 - (j + 1)) ^ 2 else 0) : Int) : FP) := by
  rw [h (j + 1) (by omega), sq_int (c (j + 1))]
  by_cases e : j < 63
  · rw [if_pos e, if_pos (show j + 1 < 64 by omega), h (127 - j) (by omega), show 128 - (j + 1) = 127 - j by omega,
      sq_int (c (127 - j)), Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul]
  · rw [if_neg e, if_neg (show ¬ j + 1 < 64 by omega), Int.add_zero, Ring.intCast_mul, Semiring.mul_zero, Semiring.add_zero]
theorem half_G : ∀ i, i < 15 → (rowL.part (256 * i)).G / 2 = if i < 7 then 2 else 12 := by decide +kernel

section
variable {v : Nat → FP} {key : Nat → Int} (hv : ∀ i, i < 3840 → v i = (key i : FP))
include hv
theorem gam_Gam {m : Nat} (hm : m < 256) : gamV realC (γV realC v 15 gHalf) m = (((rowL.Gam key).coeff m : Int) : FP) := by
  rw [gam_cast 15 (by omega) hv _ hm, Lighter.Row.Gam, NP.coeff, show rowL.l + rowL.k = 15 from rfl, NP.sumTo_f, Sig.intCast_sumTo]
  refine sumTo_congr fun b hb => ?_
  rw [NP.C_mul_f, half_G b hb, Ring.intCast_mul, gHalf_eq, NP.coeff]
theorem gam_Gam1 {m : Nat} (hm : m < 256) : gamV realC (γV realC v 7 fun _ => 1) m = (((rowL.Gam1 key).coeff m : Int) : FP) := by
  rw [gam_cast 7 (by omega) hv _ hm, Lighter.Row.Gam1, NP.coeff, show rowL.l = 7 from rfl, NP.sumTo_f, Sig.intCast_sumTo]
  exact sumTo_congr fun b _ => by rw [Semiring.one_mul, NP.coeff]
theorem x_pairSq {j : Nat} (hj : j < 64) : xV realC (γV realC v 15 gHalf) j = ((pairSq key (j + 1) : Int) : FP) := by
  rw [xV, gam2V, pairSq]
  exact pair_cast (gamV realC (γV realC v 15 gHalf)) (rowL.Gam key).coeff (fun _ hm => gam_Gam hv hm) hj
theorem tested_val {n : Nat} (hn : n < 73) :
    testedV realC (γV realC v 15 gHalf) (γV realC v 7 fun _ => 1) n = ((testVal key n : Int) : FP) := by
  unfold testedV testVal
  by_cases c0 : n = 0
  · rw [if_pos c0, if_pos c0]; exact gam_Gam hv (by omega)
  rw [if_neg c0, if_neg c0]
  by_cases c1 : n < 65
  · rw [if_pos c1, if_pos (by omega), x_pairSq hv (by omega), show n - 1 + 1 = n by omega]
  rw [if_neg c1, if_neg (show ¬ n ≤ 64 by omega)]
  by_cases c2 : n < 70
  · rw [if_pos c2, if_pos c2, Sig.intCast_sumTo, show (if n < 69 then 15 else 4) = if n = 69 then 4 else 15 by split <;> split <;> omega]
    exact sumTo_congr fun j hj => by
      rw [x_pairSq hv (by split at hj <;> omega), show 15 * (n - 65) + j + 1 = 15 * (n - 65) + 1 + j by omega]
  rw [if_neg c2, if_neg c2]
  by_cases c3 : n = 70
  · rw [if_pos c3, if_pos c3, Sig.intCast_sumTo]
    exact sumTo_congr fun j hj => x_pairSq hv hj
  rw [if_neg c3, if_neg c3]
  by_cases c4 : n = 71
  · rw [if_pos c4, if_pos c4]; exact gam_Gam1 hv (by omega)
  rw [if_neg c4, if_neg c4, yV, Sig.sum127, Sig.intCast_sumTo]
  exact sumTo_congr fun j hj => by rw [gam_Gam1 hv (by omega), Ring.intCast_mul]
end
end LK

import Signer.CoreDef
import Signer.LatBox
import Problems.Filter.BlockA
/-! Residues, products and rounding in the two models of the integers modulo q. -/
namespace MlDsa.Signer.Lat
open Rejected (Zq Idx app size nega)
open Rejected.Fips (hq)
open Problems (Mat polysQ tOf)
open Sig.Polys (Rq coef toq matVec ofInts)
noncomputable section

theorem cast_congr {a b : Int} (h : a % 8380417 = b % 8380417) : (a : Zq) = (b : Zq) := by
  rw [ZMod.intCast_eq_intCast_iff', hq]; exact h
theorem val_cast (a : Int) : (((a : Zq).val : Nat) : Int) = a % 8380417 := by rw [ZMod.val_intCast, hq]
def cv (x : Sig.Fq) : Zq := ((x.val : Int) : Zq)
theorem cv_add (x y : Sig.Fq) : cv (x + y) = cv x + cv y := by
  unfold cv
  rw [← Int.cast_add]
  have : (x + y).val = (x.val + y.val) % 8380417 := Sig.ZP.val_add x y
  exact cast_congr (by omega)
theorem cv_mul (x y : Sig.Fq) : cv (x * y) = cv x * cv y := by
  unfold cv
  rw [← Int.cast_mul]
  have : (x * y).val = (x.val * y.val) % 8380417 := Sig.ZP.val_mul x y
  refine cast_congr ?_
  rw [this, ← Int.natCast_mul]
  omega
theorem cv_neg (x : Sig.Fq) : cv (-x) = - cv x := by
  unfold cv
  rw [← Int.cast_neg]
  have : (-x).val = (8380417 - x.val) % 8380417 := Sig.ZP.val_neg x
  have l : x.val < 8380417 := x.val_lt
  exact cast_congr (by omega)
theorem cv_sum (n : Nat) (f : Nat → Sig.Fq) : cv (Sig.sumTo n f) = ∑ i : Fin n, cv (f i) := by
  rw [← Finset.sum_range (fun i => cv (f i))]
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    have : (Sig.sumTo 0 f).val = 0 := Sig.ZP.val_zero
    unfold cv; rw [this]; exact Int.cast_zero
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; exact cv_add _ _
theorem cv_nega (a : Rq) (i j : Fin 256) : cv (a.f ((i.val : Int) - (j.val : Int))) = nega (fun k => cv (a.coeff k)) i j := by
  have e : (i - j).val = ((256 - j.val) + i.val) % 256 := Fin.val_sub i j
  have hi := i.2
  have hj := j.2
  unfold nega Sig.NP.coeff
  split
  · next h =>
    have h' : j.val ≤ i.val := h
    rw [show (i.val : Int) - j.val = ((i - j).val : Nat) by omega]
  · next h =>
    have h' : ¬ j.val ≤ i.val := h
    rw [show (i.val : Int) - j.val = ((i - j).val : Nat) - 256 by omega, Sig.NP.anti', cv_neg]
theorem mul_comm' (a b : Rq) : a * b = b * a := by grind
theorem cv_matVec (A : Mat) (p : Nat → Rq) (r : Nat) (i : Fin 256) : cv ((matVec A p r).coeff i) =
    ∑ l : Fin 5, ∑ j : Fin 256, nega (fun k => cv ((A r l).coeff k)) i j * cv ((p l).coeff j) := by
  have e : (matVec A p r).coeff i = Sig.sumTo 5 fun l => (A r l * p l).f i := Sig.NP.sumTo_f 5 (fun l => A r l * p l) i
  rw [e, cv_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm', Sig.NP.mul_f, cv_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cv_mul, cv_nega, mul_comm]; rfl

theorem matVec_mul (A : Mat) (c : Rq) (p : Nat → Rq) (i : Nat) : matVec A (fun l => c * p l) i = c * matVec A p i := by
  unfold matVec
  simp only [Sig.sumTo]
  grind
theorem mul_tOf (A : Mat) (c : Rq) (s : Nat → Int) {i : Nat} (hi : i < 6) :
    c * polys (tOf A s) i = matVec A (fun l => c * polysQ s l) i + c * polysQ s (5 + i) := by
  unfold polys
  rw [Problems.PF.polyQ_tOf A s hi, matVec_mul]
  unfold Problems.abar
  grind
theorem toq_mul (c : Sig.NP Int) (f : Nat → Int) : toq c * ofInts f = toq (c * .ofCoeffs f) := by
  have e : ofInts f = toq (.ofCoeffs f) := Sig.NP.ext_coeff fun j hj => by
    unfold toq ofInts
    rw [Sig.NP.map_coeff, Sig.NP.coeff_ofCoeffs _ hj, Sig.NP.coeff_ofCoeffs _ hj]
  rw [e]
  exact ((Sig.NP.isHom_map Sig.NP.isHom_intCast).map_mul _ _).symm
theorem size_mul {c : Sig.NP Int} {s : Nat → Int} (hs : Problems.Short s) (hc : ∃ n : Nat, n ≤ 49 ∧ Sig.IsChallenge n c) {l : Nat}
    (hl : l < 11) (j : Nat) : size ((coef (toq c * polysQ s l) j : Int) : Zq) ≤ 196 := by
  obtain ⟨n, hn, hc⟩ := hc
  have b := Sig.challenge_mul_abs_le (b := 4) (s := .ofCoeffs fun j => s (256 * l + j)) hc (fun j hj => by
    rw [Sig.NP.coeff_ofCoeffs _ hj]; exact hs _ (by omega)) j
  unfold polysQ
  rw [toq_mul, Sig.Polys.coef_toq]
  generalize (c * Sig.NP.ofCoeffs fun j => s (256 * l + j)).coeff j = x at b
  refine (Rejected.Fips.size_le (y := x) (cast_congr (by omega))).trans (abs_le.2 ⟨by omega, by omega⟩)

theorem val_int {x : Int} (h : 0 ≤ x ∧ x < 8380417) : (((x : Zq).val : Nat) : Int) = x := by rw [val_cast]; omega
theorem high_range (x : Int) : 0 ≤ Rounding.highBits 261888 x ∧ Rounding.highBits 261888 x < 16 := by
  have := Rounding.decompose_spec Sig.Polys.valid x
  omega
theorem high_cast {x : Int} (h : 0 ≤ x ∧ x < 8380417) :
    (((Rejected.highBits 261888 (x : Zq)).val : Nat) : Int) = Rounding.highBits 261888 x := by
  have := high_range x
  unfold Rejected.highBits
  rw [val_int h, val_cast, show ((261888 : Nat) : Int) = 261888 from rfl]
  omega
theorem low_cast {x : Int} (h : 0 ≤ x ∧ x < 8380417) : Rejected.lowBits 261888 (x : Zq) = Rounding.lowBits 261888 x := by
  unfold Rejected.lowBits
  rw [val_int h]; rfl
theorem high_val (w : Zq) : (((Rejected.highBits 261888 w).val : Nat) : Int) < 16 := by
  have l := Rejected.Fips.val_lt w
  rw [← Rejected.Fips.cast_val w, high_cast ⟨by omega, l⟩]
  exact (high_range _).2
theorem min_cast (x : Int) : (x : Zq).valMinAbs = Sig.cmod x 8380417 := by
  rw [ZMod.valMinAbs_def_pos, val_cast, hq]
  have := val_cast x
  have e : Rejected.q = 8380417 := rfl
  unfold Sig.cmod
  split <;> split <;> omega
theorem min_small {x : Int} (h : x.natAbs ≤ 524288) : (x : Zq).valMinAbs = x := by
  rw [min_cast]; unfold Sig.cmod; split <;> omega
end
end MlDsa.Signer.Lat

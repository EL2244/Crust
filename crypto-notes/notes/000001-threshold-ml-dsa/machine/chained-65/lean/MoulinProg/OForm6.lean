import MoulinProg.OForm0
/-! The share of v as one sum. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Ring.intCast
/-- The weights of u and of Gamma. -/
def vW (c : Sig.NP Int) (j : Nat) : Int := if j < 256 then c.coeff j else if j = 256 then (c * c.conj).coeff 0 else 2 * (c * c.conj).coeff (j - 256)
noncomputable def vX (P : SP) (a j : Nat) : FP := if j < 256 then (uOf P a).coeff j else P.share.sec.p (2816 + (j - 256))
theorem lsum_sumP (n : Nat) (f : Nat → FP) : lsum (List.range n) f = Sig.sumTo n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lsum_range_succ, ih, Sig.sumTo_succ]
theorem alg_v {R : Type} [Lean.Grind.CommRing R] (a b c d : R) : d - (a + b + 2 * c) = d - (a + (b + 2 * c)) := by grind
theorem vShare_eq (P : SP) (a u : Nat) (c : Sig.NP Int) : vShare P.out P.share.sec.p (P.st.getD · 0) a u c =
    P.out.p (side u) - lsum (List.range 384) fun j => (vW c j : FP) * vX P a (0 + 1 * j) := by
  have e0 : ∀ (a : Sig.NP Int) j, j < 256 → (toL a).coeff j = ((a.coeff j : Int) : FP) := fun a j hj => by rw [toL, Sig.NP.coeff_ofCoeffs _ hj]
  have e1 : Sig.sumTo 256 (fun j => (vW c j : FP) * vX P a (0 + 1 * j)) = Sig.sumTo 256 fun j => (toL c).coeff j * (uOf P a).coeff j :=
    Sig.sumTo_congr fun j hj => by rw [vW, vX, if_pos hj, if_pos (by omega), show 0 + 1 * j = j by omega, e0 _ _ hj]
  have g : ∀ j, j < 128 → vX P a (0 + 1 * (256 + j)) = (polyP P.share.sec.p 2816 0).coeff j := fun j hj => by
    rw [vX, if_neg (by omega), polyP, Sig.NP.coeff_ofCoeffs _ (by omega),
      show 2816 + (0 + 1 * (256 + j) - 256) = 2816 + 256 * 0 + j by omega]
  have g0 : vX P a (0 + 1 * (256 + 0)) = P.share.sec.p 2816 := by rw [vX, if_neg (by omega)]
  have e2 : Sig.sumTo 127 (fun j => (vW c (256 + (j + 1)) : FP) * vX P a (0 + 1 * (256 + (j + 1)))) =
      2 * Sig.sum127 (toL (c * c.conj)) (polyP P.share.sec.p 2816 0) := by
    rw [Sig.sum127, ← Sig.sumTo_mul_left]
    refine Sig.sumTo_congr fun j hj => ?_
    rw [g _ (by omega), vW, if_neg (by omega), if_neg (by omega), e0 _ _ (by omega), show 256 + (j + 1) - 256 = j + 1 by omega, Lean.Grind.Ring.intCast_mul,
      show ((2 : Int) : FP) = 2 from Lean.Grind.Ring.intCast_ofNat 2, Lean.Grind.Semiring.mul_assoc]
  rw [lsum_sumP, show 384 = 256 + (127 + 1) from rfl, Sig.sumTo_split, e1, Sig.sumTo_succ' 127, e2, g0, vW, if_neg (by omega),
    if_pos rfl, ← e0 _ 0 (by decide), vShare, ← uOf]
  exact alg_v ..
theorem chal_byte {s : Vec} {y j : Nat} {c : Sig.NP Int} (h : (slice s y 256).toList = encChal c) (hj : j < 256) :
    rd s (y + j) = (c.coeff j % 256).toNat := by
  rw [← rd_slice_lt (n := 256) hj, rd_of_toList h]; simp [encChal, tab, hj]
theorem vW_low {c : Sig.NP Int} {j b : Nat} (hj : j < 256) (ht : (c.coeff j).natAbs ≤ 1) (h : b = (c.coeff j % 256).toNat) :
    b % 2 ^ 1 + b / 2 ^ 7 * 16291530647 = ((vW c j : Int) : FP).val := by
  rw [val_int, vW, if_pos hj, h, show ((Fields.P : Nat) : Int) = 16291530649 from rfl]
  have : c.coeff j = -1 ∨ c.coeff j = 0 ∨ c.coeff j = 1 := by clear h; omega
  rcases this with z | z | z <;> rw [z] <;> decide +kernel
theorem tab_map {α : Type} (F : α → FP) (l : List α) : (tab l.length fun t => (l[t]?.map F).getD 0) = l.map F := by
  apply List.ext_getElem (by simp [tab])
  intro t t1 t2
  have lt : t < l.length := by simpa using t2
  simp only [tab, List.getElem_map, List.getElem_range, List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some]
theorem map_at {α : Type} (F : α → FP) {l : List α} {t : Nat} (h : t < l.length) : (l[t]?.map F).getD 0 = F l[t] := by
  rw [List.getElem?_eq_getElem h]; rfl
end Threshold.JPf

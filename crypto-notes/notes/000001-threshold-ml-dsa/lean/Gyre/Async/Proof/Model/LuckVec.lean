import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Model.HidingLuck
import Gyre.Async.Proof.Model.WholeProofGood

set_option linter.unusedSectionVars false

namespace Gyre.Async.Luck.Vec

open Gyre.Async.Whole Gyre.Async.Whole.Chain Gyre.Async.Hiding

open scoped Classical

section Events

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

variable (c : Ctx K A P) (B : BoxP A P)

theorem mul_sum_any (c : Ctx K A P) (B : BoxP A P) (s : Sid P A) (ys : List Shape) (pub : Pub P A) (k j : ℕ)
    (x : Wire → A) (hm : c.circ.mode s (.first ys) k = .mul) (hs : List (List A × ℕ)) (n : ℕ)
    (hn : (c.circ.prods s (.first ys) pub.vals k).length ≤ n) (ts U : List A)
    (hU : U = tsOf s.f (c.weight s pub.deals (.pre k) j hs)
      (c.mulCols s ys (.pre k) j (c.preVals s (.first ys) pub.vals k x) x) (c.mulMasks s ys (.pre k) j x)) :
    evL x (mulSum c B s ys pub (.pre k) j hs ts) =
      ∑ t ∈ Finset.range n, evL x (mulW c B s ys pub (.pre k) j hs ts t •
          (tripleAt (listOf c s (.first ys) pub.vals (.pre k)) t).1) *
          evL x (tripleAt (listOf c s (.first ys) pub.vals (.pre k)) t).2.1 +
        ∑ g ∈ Finset.range (s.f + 1), omegaAt B s ys pub (.pre k) j hs ts g * (ts.getD g 0 - U.getD g 0) := by
  let B' : BoxP A P := { B with mulTheta := fun s ys pub st j hs _ => B.mulTheta s ys pub st j hs ts }
  have hω : omegaAt B' s ys pub (.pre k) j hs U = omegaAt B s ys pub (.pre k) j hs ts := rfl
  have hW : mulW c B' s ys pub (.pre k) j hs U = mulW c B s ys pub (.pre k) j hs ts := rfl
  have h := mul_sum c B' s ys pub k j x hm hs n hn U hU
  rw [hW] at h
  rw [h]
  simp only [mulSum, hω, hW, map_add, map_sub, map_sum, map_smul, evL_const, evL_proj, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib]
  ring

theorem king_sum {f : ℕ} (k : ℕ) (w : ℕ → A) (cols : List (List A)) (hcols : ∀ col ∈ cols, col.length = f + 1)
    (ms : List A) (hms : ms.length = f + 1) (xs : List A) (hlen : xs.length = (Ctx.vecFor cols ms k).length)
    (ht : weighted w xs.dropLast + xs.getLastD 0 = evalCol (tsOf f w cols ms) k) :
    ∑ q ∈ Finset.range cols.length, w q * (xs.getD q 0 - (Ctx.vecFor cols ms k).getD q 0) +
      (xs.getD cols.length 0 - (Ctx.vecFor cols ms k).getD cols.length 0) = 0 := by
  have hl : xs.length = cols.length + 1 := by simpa [Ctx.vecFor] using hlen
  have hlast := lastEntry_eq (f := f) k w cols hcols ms hms
  have e1 : weighted w xs.dropLast = ∑ q ∈ Finset.range cols.length, w q * xs.getD q 0 := by
    rw [weighted_eq, List.length_dropLast, hl, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq := Finset.mem_range.1 hq
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_dropLast]
    simp [hl, hq]
  have e2 : xs.getLastD 0 = xs.getD cols.length 0 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hl, Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
  have e3 : weighted w (cols.map fun col => evalCol col k) =
      ∑ q ∈ Finset.range cols.length, w q * (Ctx.vecFor cols ms k).getD q 0 := by
    rw [weighted_eq, List.length_map]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq := Finset.mem_range.1 hq
    rw [Ctx.vecFor, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simpa using hq)]
  have e4 : (Ctx.vecFor cols ms k).getD cols.length 0 = evalCol ms k := by
    simp [Ctx.vecFor, List.getD_eq_getElem?_getD]
  rw [e1, e2] at ht
  rw [e3] at hlast
  rw [e4]
  simp only [mul_sub, Finset.sum_sub_distrib]
  linear_combination ht - hlast

theorem exists_getD_ne {xs ys : List A} (hl : xs.length = ys.length) (hne : xs ≠ ys) :
    ∃ i < xs.length, xs.getD i 0 - ys.getD i 0 ≠ 0 := by
  by_contra hall
  push Not at hall
  refine hne (List.ext_getElem hl fun i hi hi' => ?_)
  have := sub_eq_zero.1 (hall i hi)
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hi', Option.getD_some, Option.getD_some] at this

theorem bitProd_fin {f L g : ℕ} (hg : g ≤ f) (hL : f + 1 ≤ 2 ^ L) (θ : ℕ → A) :
    bitProd (f + 1) θ g = ∏ b : Fin L, if g.testBit b then θ b else 1 := by
  have hf : ∀ b, f + 1 ≤ b → g.testBit b = false := fun b hb =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hb : ∀ b, L ≤ b → g.testBit b = false := fun b hb =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by norm_num) hb))
  rw [bitProd, Fin.prod_univ_eq_prod_range (fun b => if g.testBit b then θ b else 1) L,
    Finset.prod_subset (Finset.range_subset_range.2 (Nat.le_add_right (f + 1) L))
      fun b _ h => by rw [hf b (by simpa using h)]; rfl,
    Finset.prod_subset (Finset.range_subset_range.2 (Nat.le_add_left L (f + 1)))
      fun b _ h => by rw [hb b (by simpa using h)]; rfl]

end Events

section Calls

variable {K L A P : Type} [CommRing K] [Field L] [Fintype L] [DecidableEq L] [CommRing A] [Algebra K A]
  [Algebra L A] [DecidableEq A]
  [DecidableEq P]

variable (c : Ctx K A P)

section Same

attribute [local semireducible] Ctx.wire

def setMul (c : Ctx K A P) (w : Sid P A → List (Stmts P A) → Step → ℕ → List (List A × ℕ) → ℕ → A) (l : Later K A P) :
    Ctx K A P := { c with weight := w, mulMasked := l.1, mulForms := l.2 }

variable (w : Sid P A → List (Stmts P A) → Step → ℕ → List (List A × ℕ) → ℕ → A) (l : Later K A P)

theorem truePt_set : (setMul c w l).truePt = c.truePt := rfl
theorem wires_set : (setMul c w l).wires = c.wires := rfl
theorem colsOn_set : (setMul c w l).colsOn = c.colsOn := rfl
theorem masksOn_set : (setMul c w l).masksOn = c.masksOn := rfl
theorem mulVals_set : (setMul c w l).mulVals = c.mulVals := rfl

end Same

end Calls

end Gyre.Async.Luck.Vec

import Gyre.Async.Proof.Model.HidingMul
import Gyre.Async.Statement.Model.Knowledge
import Gyre.Async.Statement.Sumcheck.Boxes

set_option linter.unusedSectionVars false

namespace Gyre.Async.Luck

open Gyre.Async.Whole Gyre.Async.Whole.Chain Gyre.Async.Hiding

open scoped Classical

variable {K L A P : Type} [CommRing K] [Field L] [Fintype L] [DecidableEq L] [CommRing A] [Algebra K A]
  [Algebra L A] [DecidableEq A]
  [DecidableEq P]

abbrev listMap (ps : List (Form K A Wire × Form K A Wire × Form K A Wire)) : List (Triple K A Wire) :=
  ps.map fun p => (firstF p.1, firstF p.2.1, firstF p.2.2)

theorem tripleAt_in (ps : List (Form K A Wire × Form K A Wire × Form K A Wire)) {t : ℕ} (ht : t < ps.length) :
    tripleAt (listMap ps) t = (firstF ps[t].1, firstF ps[t].2.1, firstF ps[t].2.2) := by
  simp [tripleAt, listMap, List.getD_eq_getElem?_getD, ht]

theorem tripleAt_out (T : List (Triple K A Wire)) {t : ℕ} (ht : T.length ≤ t) : tripleAt T t = (0, 0, 0) := by
  simp [tripleAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none ht]

theorem xs_getD (x : Wire → A) (ps : List (Form K A Wire × Form K A Wire × Form K A Wire)) {t : ℕ}
    (ht : t < ps.length) :
    (ps.map fun p => p.1.ev (onFirst x) * p.2.1.ev (onFirst x) - p.2.2.ev (onFirst x)).getD t 0 =
      evL x (tripleAt (listMap ps) t).1 * evL x (tripleAt (listMap ps) t).2.1 - evL x (tripleAt (listMap ps) t).2.2 := by
  rw [tripleAt_in ps ht, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht]
  rfl

theorem nu_sum (f : ℕ) (a : ℕ → A) :
    ((List.range' 1 f).map a).sum = ∑ i ∈ Finset.range f, a (1 + i) := by
  induction f with
  | zero => simp
  | succ f ih => rw [List.range'_concat, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp [add_comm]

theorem chkSum_diff (c : Ctx K A P) (s : Sid P A) (η : Shape) (pub : Pub P A) (k j : ℕ) (dg : Digest P A) (u : A)
    (x : Wire → A) {m : ℕ} (hmode : c.circ.mode s η k = .mul) (hlen : (c.circ.prods s η pub.vals k).length ≤ 2 ^ m) :
    evL x (chkSum c s η pub (.pre k) j (some dg) u) -
        ∑ t ∈ Finset.range (2 ^ m), evL x (digestWeights c (some dg) t • (tripleAt (listOf c s η pub.vals (.pre k)) t).1) *
          evL x (tripleAt (listOf c s η pub.vals (.pre k)) t).2.1 =
      u - c.chkPoint s η (.pre k) j dg (c.preVals s η pub.vals k x) x := by
  set ps := c.circ.prods s η pub.vals k with hps
  have hL : listOf c s η pub.vals (.pre k) = listMap ps := rfl
  rw [hL]
  set X := fun t => evL x (tripleAt (listMap ps) t).1
  set Y := fun t => evL x (tripleAt (listMap ps) t).2.1
  set Z := fun t => evL x (tripleAt (listMap ps) t).2.2
  have hlenL : (listMap ps).length = ps.length := by simp [listMap]
  have hT : ∑ t ∈ Finset.range (2 ^ m), evL x (digestWeights c (some dg) t • (tripleAt (listMap ps) t).1) *
      evL x (tripleAt (listMap ps) t).2.1 = ∑ t ∈ Finset.range ps.length, c.digestW dg t * X t * Y t := by
    rw [← Finset.sum_range_add_sum_Ico _ hlen, Finset.sum_eq_zero (s := Finset.Ico _ _) fun t ht => by
      rw [tripleAt_out _ (by rw [hlenL]; exact (Finset.mem_Ico.1 ht).1)]; simp, add_zero]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [map_smul, smul_eq_mul, digestWeights, Option.map_some, Option.getD_some, X, Y]
  have hS : evL x (chkSum c s η pub (.pre k) j (some dg) u) =
      u + ∑ t ∈ Finset.range ps.length, c.digestW dg t * Z t -
        ∑ i ∈ Finset.range s.f, (j : A) ^ (1 + i) * x (c.circ.nu s η (.pre k) (1 + i)) := by
    simp only [chkSum, thirdSum, map_add, map_sub, map_sum, map_smul, smul_eq_mul, evL_const, evL_proj,
      digestWeights, Option.map_some, Option.getD_some, Z]
    rw [hL, hlenL]
  have hP : c.chkPoint s η (.pre k) j dg (c.preVals s η pub.vals k x) x =
      ∑ t ∈ Finset.range ps.length, c.digestW dg t * (X t * Y t - Z t) +
        ∑ i ∈ Finset.range s.f, (j : A) ^ (1 + i) * x (c.circ.nu s η (.pre k) (1 + i)) := by
    simp only [Ctx.chkPoint, Ctx.preVals, hmode, if_true, weighted_eq, List.length_map]
    rw [nu_sum s.f (fun i => (j : A) ^ i * x (c.circ.nu s η (.pre k) i))]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [xs_getD x ps (Finset.mem_range.1 ht)]
  rw [hT, hS, hP]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]
  ring

section Same

attribute [local semireducible] Ctx.wire

abbrev chkSwap (c0 : Ctx K A P) (cm : Sid P A → Shape → Pub P A → Step → ℕ → Digest P A → A → (Wire → A) → List A)
    (cf : Sid P A → Shape → Pub P A → Step → ℕ → Proof P A → ℕ → Form K A Wire) : Ctx K A P :=
  { c0 with chkMasked := cm, chkForms := cf }

theorem serves_swap (c0 : Ctx K A P) cm cf : (chkSwap c0 cm cf).serves = c0.serves := by
  funext F s η msgOf Ls V k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Ctx.serves, ih]
    rfl

theorem needsOn_swap (c0 : Ctx K A P) cm cf : (chkSwap c0 cm cf).needsOn = c0.needsOn := by
  funext F s D ms vals st
  simp only [Ctx.needsOn, Ctx.needs, Ctx.servedBy, serves_swap]
  rfl

theorem stepVals_swap (c0 : Ctx K A P) cm cf : (chkSwap c0 cm cf).stepVals = c0.stepVals := rfl
theorem truePt_swap (c0 : Ctx K A P) cm cf : (chkSwap c0 cm cf).truePt = c0.truePt := rfl
theorem mode_swap (c0 : Ctx K A P) cm cf : (chkSwap c0 cm cf).mode = c0.mode := rfl
theorem shape_swap (c0 : Ctx K A P) cm cf : (chkSwap c0 cm cf).shape = c0.shape := rfl
theorem chkOn_swap (c0 : Ctx K A P) cm cf : (chkSwap c0 cm cf).chkOn = c0.chkOn := rfl
theorem wires_swap (c0 : Ctx K A P) cm cf : (chkSwap c0 cm cf).wires = c0.wires := rfl

end Same
theorem endsMeet_range (f : ℕ → A) : Ctx.endsMeet ((List.range 3).map f) ↔ f 0 * f 1 = f 2 := Iff.rfl

theorem shapeOn_one (c : Ctx K A P) (s : Sid P A) (D : Stmts P A) (vals : List (Step × List A)) :
    c.shapeOn Faults.none s ⟨[D], [], none, vals⟩ = c.shape Faults.none s 1 D := by
  simp [Ctx.shapeOn, Ctx.shapes, Shape.first]

namespace Chk

variable (c : Ctx K A P) (s : Sid P A) (dg : Digest P A)
  (vals : List (Step × List A))

def pub : Pub P A := ⟨[dg.deal], [], none, vals⟩

def η : Shape := c.shape Faults.none s 1 dg.deal

end Chk

end Gyre.Async.Luck

import Gyre.Async.Proof.Model.HidingMul
import Gyre.Async.Proof.Model.WholeProofHides

set_option linter.unusedSectionVars false

namespace Gyre.Async.Whole

open Gyre.Async.Whole.Chain

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

theorem sum_tripleAt {ι : Type} (L : List (Triple K A ι)) (g : ℕ → Triple K A ι → A) (hg : ∀ t, g t (0, 0, 0) = 0)
    {n : ℕ} (hn : L.length ≤ n) :
    ∑ t ∈ Finset.range n, g t (tripleAt L t) = ∑ t ∈ Finset.range L.length, g t (tripleAt L t) := by
  refine (Finset.sum_subset (Finset.range_subset_range.2 hn) fun t _ ht => ?_).symm
  rw [tripleAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using ht), Option.getD_none, hg]

theorem evL_firstF' (φ : Form K A Wire) (x : Wire → A) : evL x (firstF φ) = φ.ev (onFirst x) := rfl

theorem tripleAt_listOf (c : Ctx K A P) (s : Sid P A) (η : Shape) (vals : List (Step × List A)) (k : ℕ) {t : ℕ}
    (ht : t < (c.circ.prods s η vals k).length) :
    tripleAt (listOf c s η vals (.pre k)) t =
      (firstF (c.circ.prods s η vals k)[t].1, firstF (c.circ.prods s η vals k)[t].2.1,
        firstF (c.circ.prods s η vals k)[t].2.2) := by
  simp [tripleAt, listOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]

theorem listOf_length (c : Ctx K A P) (s : Sid P A) (η : Shape) (vals : List (Step × List A)) (k : ℕ) :
    (listOf c s η vals (.pre k)).length = (c.circ.prods s η vals k).length := by
  simp [listOf]

theorem preVals_getD (c : Ctx K A P) (s : Sid P A) (η : Shape) (vals : List (Step × List A)) (k : ℕ) (x : Wire → A)
    (hm : c.circ.mode s η k = .mul) {t : ℕ} (ht : t < (c.circ.prods s η vals k).length) :
    (c.preVals s η vals k x).getD t 0 = (c.circ.prods s η vals k)[t].1.ev (onFirst x) *
      (c.circ.prods s η vals k)[t].2.1.ev (onFirst x) - (c.circ.prods s η vals k)[t].2.2.ev (onFirst x) := by
  simp [Ctx.preVals, hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]

theorem preVals_length (c : Ctx K A P) (s : Sid P A) (η : Shape) (vals : List (Step × List A)) (k : ℕ) (x : Wire → A)
    (hm : c.circ.mode s η k = .mul) : (c.preVals s η vals k x).length = (c.circ.prods s η vals k).length := by
  simp [Ctx.preVals, hm]

variable (c : Ctx K A P) (B : BoxP A P)

theorem chk_sum (s : Sid P A) (η : Shape) (pub : Pub P A) (k j : ℕ) (dg : Digest P A) (x : Wire → A)
    (hm : c.circ.mode s η k = .mul) (n : ℕ) (hn : (c.circ.prods s η pub.vals k).length ≤ n) :
    ∑ t ∈ Finset.range n, evL x (digestWeights c (some dg) t • (tripleAt (listOf c s η pub.vals (.pre k)) t).1) *
        evL x (tripleAt (listOf c s η pub.vals (.pre k)) t).2.1 =
      evL x (chkSum c s η pub (.pre k) j (some dg)
        (c.chkPoint s η (.pre k) j dg (c.preVals s η pub.vals k x) x)) := by
  set L := listOf c s η pub.vals (.pre k) with hL
  set len := (c.circ.prods s η pub.vals k).length
  have hlen : L.length = len := listOf_length c s η pub.vals k
  rw [sum_tripleAt L (fun t p => evL x (digestWeights c (some dg) t • p.1) * evL x p.2.1) (fun t => by simp)
    (by rwa [hlen]), hlen]
  have hw : digestWeights c (some dg) = c.digestW dg := rfl
  have hxs : ∀ t ∈ Finset.range len, c.digestW dg t * (c.preVals s η pub.vals k x).getD t 0 =
      evL x (digestWeights c (some dg) t • (tripleAt L t).1) * evL x (tripleAt L t).2.1 -
        c.digestW dg t * evL x (tripleAt L t).2.2 := by
    intro t ht
    rw [preVals_getD c s η pub.vals k x hm (Finset.mem_range.1 ht), hL, tripleAt_listOf c s η pub.vals k
      (Finset.mem_range.1 ht), map_smul, hw]
    simp only [evL_firstF', smul_eq_mul]
    ring
  have hu : c.chkPoint s η (.pre k) j dg (c.preVals s η pub.vals k x) x =
      ∑ t ∈ Finset.range len, c.digestW dg t * (c.preVals s η pub.vals k x).getD t 0 +
        ∑ i ∈ Finset.range s.f, (j : A) ^ (1 + i) * x (c.circ.nu s η (.pre k) (1 + i)) := by
    rw [Ctx.chkPoint, Hiding.weighted_eq, preVals_length c s η pub.vals k x hm, Hiding.sum_range']
  have hS : evL x (chkSum c s η pub (.pre k) j (some dg) (c.chkPoint s η (.pre k) j dg (c.preVals s η pub.vals k x) x))
      = c.chkPoint s η (.pre k) j dg (c.preVals s η pub.vals k x) x +
        ∑ t ∈ Finset.range len, c.digestW dg t * evL x (tripleAt L t).2.2 -
        ∑ i ∈ Finset.range s.f, (j : A) ^ (1 + i) * x (c.circ.nu s η (.pre k) (1 + i)) := by
    simp only [chkSum, thirdSum, map_sub, map_add, map_sum, map_smul, evL_const, evL_proj, smul_eq_mul, hw]
    rw [← hL, hlen]
  rw [hS, hu, Finset.sum_congr rfl hxs, Finset.sum_sub_distrib]
  ring

theorem chkComplete_boxP (hI : 2 ≤ c.I.N) (hF : B.Fits c) : ∀ s η (pub : Pub P A) k j dg x,
    (c.withBoxP B).circ.mode s η k = .mul → η.proved = true →
    Ctx.endsMeet ((c.withBoxP B).chkEnds s η pub (.pre k) j ((c.withBoxP B).mkCheck s η pub (.pre k) j dg
      ((c.withBoxP B).chkPoint s η (.pre k) j dg ((c.withBoxP B).preVals s η pub.vals k x) x) x) x) := by
  intro s η pub k j dg x hm hp
  have e : ((c.withBoxP B).mkCheck s η pub (.pre k) j dg
      ((c.withBoxP B).chkPoint s η (.pre k) j dg ((c.withBoxP B).preVals s η pub.vals k x) x) x) =
      ⟨some dg, [], [c.chkPoint s η (.pre k) j dg (c.preVals s η pub.vals k x) x],
        chkMaskedP c B s η pub (.pre k) j dg (c.chkPoint s η (.pre k) j dg (c.preVals s η pub.vals k x) x) x⟩ := by
    simp only [Ctx.mkCheck, hp, if_true]
    rfl
  rw [e]
  exact chain_meets (half c) _ _ _ _ _ _ _ (two_half c hI) x
    (chk_sum c s η pub k j dg x hm _ (hF.chk s η pub.vals k hm))

theorem sum_range_mul {M : Type} [AddCommMonoid M] (F : ℕ → M) (a b : ℕ) :
    ∑ t ∈ Finset.range (a * b), F t = ∑ q ∈ Finset.range a, ∑ g ∈ Finset.range b, F (q * b + g) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem place_div {f q g : ℕ} (hg : g < f + 1) : (q * (f + 1) + g) / (f + 1) = q ∧ (q * (f + 1) + g) % (f + 1) = g := by
  rw [mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hg, Nat.mod_eq_of_lt hg, add_zero]
  exact ⟨rfl, rfl⟩

theorem cols_cover (L f : ℕ) : L ≤ (L + f) / (f + 1) * (f + 1) := by
  have := Nat.div_add_mod (L + f) (f + 1)
  have := Nat.mod_lt (L + f) (Nat.succ_pos f)
  nlinarith [Nat.mul_comm (f + 1) ((L + f) / (f + 1))]

theorem sum_places (f : ℕ) (xs : List A) (F : ℕ → A) :
    ∑ t ∈ Finset.range xs.length, F t * xs.getD t 0 =
      ∑ q ∈ Finset.range ((xs.length + f) / (f + 1)), ∑ g ∈ Finset.range (f + 1),
        F (q * (f + 1) + g) * xs.getD (q * (f + 1) + g) 0 := by
  rw [← sum_range_mul (fun t => F t * xs.getD t 0)]
  refine Finset.sum_subset (Finset.range_subset_range.2 (cols_cover xs.length f)) fun t _ ht => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using ht), Option.getD_none, mul_zero]

theorem mulW_place (s : Sid P A) (ys : List Shape) (pub : Pub P A) (st : Step) (j : ℕ) (hs : List (List A × ℕ))
    (ts : List A) {q g : ℕ} (hg : g < s.f + 1) :
    mulW c B s ys pub st j hs ts (q * (s.f + 1) + g) =
      c.weight s pub.deals st j hs q * omegaAt B s ys pub st j hs ts g := by
  rw [mulW, (place_div hg).1, (place_div hg).2]

theorem mulCols_getD (s : Sid P A) (ys : List Shape) (st : Step) (j : ℕ) (xs : List A) (x : Wire → A) {q g : ℕ}
    (hq : q < (xs.length + s.f) / (s.f + 1)) (hg : g < s.f + 1) :
    ((c.mulCols s ys st j xs x).getD q []).getD g 0 = xs.getD (q * (s.f + 1) + g) 0 +
      if g = 0 then 0 else ∑ i ∈ Finset.range s.f, (j : A) ^ (1 + i) * x (c.circ.zero s ys st q g (1 + i)) := by
  simp only [Hiding.mulCols_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq,
    List.getElem?_range hg, Option.map_some, Option.getD_some, Hiding.sum_range', Hiding.zeroWire]

theorem mulCols_len (s : Sid P A) (ys : List Shape) (st : Step) (j : ℕ) (xs : List A) (x : Wire → A) :
    (c.mulCols s ys st j xs x).length = (xs.length + s.f) / (s.f + 1) := by
  simp [Ctx.mulCols, colsOf]

theorem ts_getD (s : Sid P A) (ys : List Shape) (st : Step) (j : ℕ) (xs : List A) (x : Wire → A) (w : ℕ → A) {g : ℕ}
    (hg : g < s.f + 1) :
    ((List.range (s.f + 1)).map fun g => (c.mulMasks s ys st j x).getD g 0 +
        weighted w ((c.mulCols s ys st j xs x).map fun col => col.getD g 0)).getD g 0 =
      x (c.circ.mu s ys st j g) + ∑ q ∈ Finset.range ((xs.length + s.f) / (s.f + 1)),
        w q * ((c.mulCols s ys st j xs x).getD q []).getD g 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg, Option.map_some,
    Option.getD_some, Ctx.mulMasks, Hiding.weighted_eq, List.length_map, mulCols_len]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases (c.mulCols s ys st j xs x)[q]? with _ | col <;> simp

theorem regroup (N f : ℕ) (ω wt : ℕ → A) (X : ℕ → ℕ → A) (Z : ℕ → ℕ → ℕ → A) :
    ∑ g ∈ Finset.range (f + 1), ω g * ∑ q ∈ Finset.range N, wt q * (X q g + if g = 0 then 0 else
      ∑ i ∈ Finset.range f, Z q g i) =
    ∑ q ∈ Finset.range N, ∑ g ∈ Finset.range (f + 1), wt q * ω g * X q g +
      ∑ q ∈ Finset.range N, ∑ g ∈ Finset.range f, ∑ i ∈ Finset.range f, wt q * ω (g + 1) * Z q (g + 1) i := by
  have e1 : ∑ g ∈ Finset.range (f + 1), ω g * ∑ q ∈ Finset.range N, wt q * (X q g + if g = 0 then 0 else
      ∑ i ∈ Finset.range f, Z q g i) = ∑ g ∈ Finset.range (f + 1), ∑ q ∈ Finset.range N, wt q * ω g * X q g +
      ∑ g ∈ Finset.range (f + 1), ∑ q ∈ Finset.range N, ω g * (wt q * if g = 0 then 0 else
        ∑ i ∈ Finset.range f, Z q g i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have e2 : ∑ g ∈ Finset.range (f + 1), ∑ q ∈ Finset.range N, ω g * (wt q * if g = 0 then 0 else
      ∑ i ∈ Finset.range f, Z q g i) =
      ∑ g ∈ Finset.range f, ∑ q ∈ Finset.range N, ∑ i ∈ Finset.range f, wt q * ω (g + 1) * Z q (g + 1) i := by
    rw [Finset.sum_range_succ']
    simp only [Nat.add_one_ne_zero, if_false, if_true, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, Finset.sum_comm, Finset.sum_comm (f := fun g q => ∑ i ∈ Finset.range f, wt q * ω (g + 1) * Z q (g + 1) i)]

theorem mul_sum (s : Sid P A) (ys : List Shape) (pub : Pub P A) (k j : ℕ) (x : Wire → A)
    (hm : c.circ.mode s (.first ys) k = .mul) (hs : List (List A × ℕ)) (n : ℕ)
    (hn : (c.circ.prods s (.first ys) pub.vals k).length ≤ n) (ts : List A)
    (hts : ts = (List.range (s.f + 1)).map fun g => (c.mulMasks s ys (.pre k) j x).getD g 0 +
      weighted (c.weight s pub.deals (.pre k) j hs) ((c.mulCols s ys (.pre k) j
        (c.preVals s (.first ys) pub.vals k x) x).map fun col => col.getD g 0)) :
    ∑ t ∈ Finset.range n, evL x (mulW c B s ys pub (.pre k) j hs ts t •
        (tripleAt (listOf c s (.first ys) pub.vals (.pre k)) t).1) *
        evL x (tripleAt (listOf c s (.first ys) pub.vals (.pre k)) t).2.1 =
      evL x (mulSum c B s ys pub (.pre k) j hs ts) := by
  have hxsl := preVals_length c s (.first ys) pub.vals k x hm
  have hlen := listOf_length c s (.first ys) pub.vals k
  generalize hxs : c.preVals s (.first ys) pub.vals k x = xs at hxsl hts
  generalize hL : listOf c s (.first ys) pub.vals (.pre k) = L at hlen
  generalize hW : mulW c B s ys pub (.pre k) j hs ts = W
  have hLHS : ∑ t ∈ Finset.range n, evL x (W t • (tripleAt L t).1) * evL x (tripleAt L t).2.1 =
      ∑ t ∈ Finset.range xs.length, W t * xs.getD t 0 +
        ∑ t ∈ Finset.range xs.length, W t * evL x (tripleAt L t).2.2 := by
    rw [sum_tripleAt L (fun t p => evL x (W t • p.1) * evL x p.2.1) (fun t => by simp) (by rw [hlen]; exact hn),
      hlen, hxsl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [map_smul, smul_eq_mul, ← hxs, preVals_getD c s (.first ys) pub.vals k x hm (Finset.mem_range.1 ht), ← hL,
      tripleAt_listOf c s (.first ys) pub.vals k (Finset.mem_range.1 ht)]
    simp only [evL_firstF']
    ring
  have hRHS : evL x (mulSum c B s ys pub (.pre k) j hs ts) =
      ∑ g ∈ Finset.range (s.f + 1), omegaAt B s ys pub (.pre k) j hs ts g * (ts.getD g 0 -
          x (c.circ.mu s ys (.pre k) j g)) -
        ∑ q ∈ Finset.range ((xs.length + s.f) / (s.f + 1)), ∑ g ∈ Finset.range s.f, ∑ i ∈ Finset.range s.f,
          c.weight s pub.deals (.pre k) j hs q * omegaAt B s ys pub (.pre k) j hs ts (g + 1) *
            ((j : A) ^ (1 + i) * x (c.circ.zero s ys (.pre k) q (g + 1) (1 + i))) +
        ∑ t ∈ Finset.range xs.length, W t * evL x (tripleAt L t).2.2 := by
    simp only [mulSum, thirdSum, map_sub, map_add, map_sum, map_smul, evL_const, evL_proj, smul_eq_mul, hL, hlen,
      hxsl, hW, mul_assoc]
  have hA : ∀ g < s.f + 1, ts.getD g 0 - x (c.circ.mu s ys (.pre k) j g) =
      ∑ q ∈ Finset.range ((xs.length + s.f) / (s.f + 1)), c.weight s pub.deals (.pre k) j hs q *
        (xs.getD (q * (s.f + 1) + g) 0 + if g = 0 then 0 else
          ∑ i ∈ Finset.range s.f, (j : A) ^ (1 + i) * x (c.circ.zero s ys (.pre k) q g (1 + i))) := by
    intro g hg
    rw [hts, ts_getD c s ys (.pre k) j xs x _ hg, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun q hq => by rw [mulCols_getD c s ys (.pre k) j xs x (Finset.mem_range.1 hq) hg]
  have hB : ∑ t ∈ Finset.range xs.length, W t * xs.getD t 0 =
      ∑ q ∈ Finset.range ((xs.length + s.f) / (s.f + 1)), ∑ g ∈ Finset.range (s.f + 1),
        c.weight s pub.deals (.pre k) j hs q * omegaAt B s ys pub (.pre k) j hs ts g * xs.getD (q * (s.f + 1) + g) 0 := by
    rw [sum_places s.f xs W]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun g hg => by
      rw [← hW, mulW_place c B s ys pub (.pre k) j hs ts (Finset.mem_range.1 hg)]
  have hA' : ∑ g ∈ Finset.range (s.f + 1), omegaAt B s ys pub (.pre k) j hs ts g *
      (ts.getD g 0 - x (c.circ.mu s ys (.pre k) j g)) = ∑ g ∈ Finset.range (s.f + 1),
        omegaAt B s ys pub (.pre k) j hs ts g * ∑ q ∈ Finset.range ((xs.length + s.f) / (s.f + 1)),
          c.weight s pub.deals (.pre k) j hs q * (xs.getD (q * (s.f + 1) + g) 0 + if g = 0 then 0 else
            ∑ i ∈ Finset.range s.f, (j : A) ^ (1 + i) * x (c.circ.zero s ys (.pre k) q g (1 + i))) :=
    Finset.sum_congr rfl fun g hg => by rw [hA g (Finset.mem_range.1 hg)]
  rw [hLHS, hRHS, hA', regroup, hB]
  ring

theorem mulComplete_boxP (hI : 2 ≤ c.I.N) (hF : B.Fits c) : ∀ s ys (pub : Pub P A) k j x salts,
    (c.withBoxP B).circ.mode s (.first ys) k = .mul →
    Ctx.endsMeet ((c.withBoxP B).endVals s ys pub (.pre k) j ((c.withBoxP B).mkProof s ys pub (.pre k) j
      ((c.withBoxP B).mulCols s ys (.pre k) j ((c.withBoxP B).preVals s (.first ys) pub.vals k x) x)
      ((c.withBoxP B).mulMasks s ys (.pre k) j x) x salts) x) := by
  intro s ys pub k j x salts hm
  let cols := c.mulCols s ys (.pre k) j (c.preVals s (.first ys) pub.vals k x) x
  let ms := c.mulMasks s ys (.pre k) j x
  let hs := s.positions.map fun k' => (Ctx.vecFor cols ms k', salts.getD (k' - 1) 0)
  let ts := (List.range (s.f + 1)).map fun g =>
    ms.getD g 0 + weighted (c.weight s pub.deals (.pre k) j hs) (cols.map fun col => col.getD g 0)
  have e : (c.withBoxP B).mkProof s ys pub (.pre k) j
      ((c.withBoxP B).mulCols s ys (.pre k) j ((c.withBoxP B).preVals s (.first ys) pub.vals k x) x)
      ((c.withBoxP B).mulMasks s ys (.pre k) j x) x salts = ⟨none, hs, ts, mulMaskedP c B s ys pub (.pre k) j hs ts x⟩ :=
    rfl
  rw [e]
  exact chain_meets (half c) _ _ _ _ _ _ _ (two_half c hI) x
    (mul_sum c B s ys pub k j x hm hs _ (hF.mul s ys pub.vals k hm) ts rfl)

end Gyre.Async.Whole

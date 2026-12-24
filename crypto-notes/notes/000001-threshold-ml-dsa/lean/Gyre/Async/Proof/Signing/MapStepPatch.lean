import Gyre.Async.Proof.Model.WholeProofGood
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base.Gap
open Gyre.Async Gyre.Async.Whole Gyre.Async.Whole.Chain

variable {K A P ι : Type} [CommRing K] [CommRing A] [Algebra K A]

theorem throughThree_add {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (h : R) (a0 a1 a2 b0 b1 b2 : V)
    (Z : R) : throughThree h (a0 + b0) (a1 + b1) (a2 + b2) Z = throughThree h a0 a1 a2 Z + throughThree h b0 b1 b2 Z := by
  simp only [throughThree, smul_add]
  abel

theorem sumAfter_add {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (h : R) (m : ℕ) (r : Fin m → R)
    (S0 d : V) (g : ℕ → V) : ∀ k, sumAfter h m r (S0 + d) g k = sumAfter h m r S0 g k + sumAfter h m r d (fun _ => 0) k
  | 0 => rfl
  | k + 1 => by
    simp only [sumAfter]
    split_ifs with hk
    · rw [sumAfter_add h m r S0 d g k, ← throughThree_add]
      congr 1 <;> abel
    · simp

variable (h : A) (m : ℕ) (rnd zeta : List A → A) (xw yw : ℕ → AForm K A ι) (S0 : AForm K A ι) (mk : ℕ → ι)

theorem chainForm_addConst (d : A) (v : List A) (e : ℕ) :
    (chainForm h m rnd zeta xw yw (S0 + constF d) mk v e).lin = (chainForm h m rnd zeta xw yw S0 mk v e).lin ∧
    (chainForm h m rnd zeta xw yw (S0 + constF d) mk v e).cst = (chainForm h m rnd zeta xw yw S0 mk v e).cst +
      if e < 2 then 0 else throughThree h 0 (sumAfter h m (chal rnd v) d (fun _ => 0) m) 0 (zeta v) := by
  have hd : sumAfter h m (chal rnd v) (constF (K := K) (ι := ι) d) (fun _ => 0) m =
      constF (sumAfter h m (chal rnd v) d (fun _ => 0) m) := by
    have := sumAfter_map (R := A) (V := A) (W := AForm K A ι) ⟨⟨fun a => constF a, fun a b => by
      simp [constF]⟩, fun a b => by simp [constF]⟩ h m (chal rnd v) d (fun _ => 0) m
    simpa [constF, Prod.mk_zero_zero] using this.symm
  rcases e with _ | _ | e
  · simp [chainForm, ends]
  · simp [chainForm, ends]
  · have key : ∀ (g0 X g1 : AForm K A ι) (D ζ : A), throughThree h g0 (X + constF D) g1 ζ =
        throughThree h g0 X g1 ζ + constF (throughThree h 0 D 0 ζ) := by
      intro g0 X g1 D ζ
      have e1 := throughThree_add h g0 X g1 0 (constF D) 0 ζ
      simp only [add_zero] at e1
      rw [e1]
      congr 1
      simp [throughThree, constF]
    simp only [chainForm, ends, AForm.toForm, sumAfter_add, hd, key]
    simp [constF]

theorem ends_shift_gap (h2 : 2 * h = 1) (hζ : ∀ v, IsUnit (1 - zeta v)) (v : List A) (Δ : ι → A) (W : A)
    (hδ : ∀ n < 2 * m + 4, Δ (mk n) =
      endShift h m rnd zeta (fun t => linL Δ (xw t)) (fun t => linL Δ (yw t)) (linL Δ S0 - W) v n) :
    ∀ e < 3, (chainForm h m rnd zeta xw yw S0 mk v e).lin Δ =
      if e < 2 then 0 else throughThree h 0 (sumAfter h m (chal rnd v) W (fun _ => 0) m) 0 (zeta v) := by
  intro e he
  rw [chainForm_lin]
  interval_cases e
  · simp only [ends, smul_eq_mul, solve_mask (hζ v), if_pos (show 0 < 2 by omega)]
    rw [hδ _ (by omega), endShift, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  · simp only [ends, smul_eq_mul, solve_mask (hζ v), if_pos (show 1 < 2 by omega)]
    rw [hδ _ (by omega), endShift, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · simp only [ends, if_neg (show ¬ 2 < 2 by omega)]
    rw [sumAfter_congr h m _ _ (g' := fun _ => 0) (fun j hj => by rw [hδ j (by omega), endShift, if_pos hj]) m le_rfl]
    have e1 : linL Δ S0 = (linL Δ S0 - W) + W := by abel
    rw [e1, sumAfter_add]
    have e2 := throughThree_add h (Δ (mk (2 * m))) (sumAfter h m (chal rnd v) ((linL Δ) S0 - W) (fun _ => 0) m)
      (Δ (mk (2 * m + 1))) 0 (sumAfter h m (chal rnd v) W (fun _ => 0) m) 0 (zeta v)
    simp only [add_zero] at e2
    rw [e2, hδ (2 * m) (by omega), hδ (2 * m + 1) (by omega), endShift, endShift, if_neg (by omega), if_pos rfl,
      if_neg (by omega), if_neg (by omega), if_pos rfl, three_zero h2 (Ring.mul_inverse_cancel _ (hζ v)), zero_add]

variable {P : Type}

def shiftCirc (circ : Circ K A P) (a : K) (δ : Sid P A → Shape → List (Step × List A) → ℕ → ℕ → A) :
    Circ K A P :=
  { circ with prods := fun s η vals k => (circ.prods s η vals k).mapIdx fun v p =>
      (p.1, p.2.1, ⟨p.2.2.lin, p.2.2.cst - a • δ s η vals k v⟩) }

def shiftCtx (c : Ctx K A P) (a : K) (δ : Sid P A → Shape → List (Step × List A) → ℕ → ℕ → A) : Ctx K A P :=
  { c with circ := shiftCirc c.circ a δ }

variable (c : Ctx K A P) (B : BoxP A P) (a : K) (δ : Sid P A → Shape → List (Step × List A) → ℕ → ℕ → A)

theorem shift_preVals (s : Sid P A) (η : Shape) (vals : List (Step × List A)) (k : ℕ) (x : Wire → A)
    (hm : c.circ.mode s η k = .mul) :
    (shiftCtx c a δ).preVals s η vals k x = (c.preVals s η vals k x).mapIdx fun v y => y + a • δ s η vals k v := by
  have hm' : (shiftCtx c a δ).circ.mode s η k = .mul := hm
  simp only [Ctx.preVals, hm, hm', if_true]
  refine List.ext_getElem (by simp [shiftCtx, shiftCirc]) fun t h1 h2 => ?_
  simp [shiftCtx, shiftCirc, Form.ev, List.getElem_mapIdx]
  abel

theorem shift_listOf (s : Sid P A) (η : Shape) (vals : List (Step × List A)) (k : ℕ) :
    listOf (shiftCtx c a δ) s η vals (.pre k) =
      (listOf c s η vals (.pre k)).mapIdx fun t p => (p.1, p.2.1, p.2.2 + constF (-(a • δ s η vals k t))) := by
  refine List.ext_getElem (by simp [listOf, shiftCtx, shiftCirc]) fun t h1 h2 => ?_
  simp only [listOf, shiftCtx, shiftCirc, List.getElem_map, List.getElem_mapIdx, firstF, constF, Prod.mk_add_mk,
    add_zero, Prod.mk.injEq, true_and]
  exact sub_eq_add_neg _ _

def gapSum (s : Sid P A) (η : Shape) (vals : List (Step × List A)) (k : ℕ) (dg : Option (Digest P A)) : A :=
  ∑ t ∈ Finset.range (c.circ.prods s η vals k).length, digestWeights c dg t * δ s η vals k t

theorem shift_chkSum (s : Sid P A) (η : Shape) (pub : Pub P A) (k j : ℕ) (dg : Option (Digest P A)) (u : A) :
    chkSum (shiftCtx c a δ) s η pub (.pre k) j dg u = chkSum c s η pub (.pre k) j dg u + constF (-(a • gapSum c δ s η pub.vals k dg)) := by
  have hlen : (listOf c s η pub.vals (.pre k)).length = (c.circ.prods s η pub.vals k).length := by simp [listOf]
  have ht : ∀ t < (c.circ.prods s η pub.vals k).length, tripleAt (listOf (shiftCtx c a δ) s η pub.vals (.pre k)) t =
      ((tripleAt (listOf c s η pub.vals (.pre k)) t).1, (tripleAt (listOf c s η pub.vals (.pre k)) t).2.1,
        (tripleAt (listOf c s η pub.vals (.pre k)) t).2.2 + constF (-(a • δ s η pub.vals k t))) := by
    intro t htl
    rw [shift_listOf, tripleAt, tripleAt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_mapIdx, List.getElem?_eq_getElem (by rw [hlen]; exact htl)]
    rfl
  have hlen' : (listOf (shiftCtx c a δ) s η pub.vals (.pre k)).length = (c.circ.prods s η pub.vals k).length := by
    simp [listOf, shiftCtx, shiftCirc]
  simp only [chkSum, thirdSum, hlen, hlen', digestWeights]
  have hw : ∀ t ∈ Finset.range (c.circ.prods s η pub.vals k).length,
      (dg.map (shiftCtx c a δ).digestW).getD 0 t • (tripleAt (listOf (shiftCtx c a δ) s η pub.vals (.pre k)) t).2.2 =
        (dg.map c.digestW).getD 0 t • (tripleAt (listOf c s η pub.vals (.pre k)) t).2.2 +
          constF (-(a • ((dg.map c.digestW).getD 0 t * δ s η pub.vals k t))) := by
    intro t htl
    rw [ht t (Finset.mem_range.1 htl)]
    simp [shiftCtx, constF, smul_add, Prod.smul_mk, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hw, Finset.sum_add_distrib]
  have hc : ∑ t ∈ Finset.range (c.circ.prods s η pub.vals k).length,
      constF (K := K) (ι := Wire) (-(a • ((dg.map c.digestW).getD 0 t * δ s η pub.vals k t))) =
        constF (-(a • gapSum c δ s η pub.vals k dg)) := by
    refine Prod.ext ?_ ?_
    · simp [constF, Prod.fst_sum]
    · simp [constF, Prod.snd_sum, gapSum, digestWeights, Finset.smul_sum]
  rw [hc]
  change _ = constF u + _ - ∑ i ∈ Finset.range s.f, (j : A) ^ (1 + i) • projF (c.circ.nu s η (.pre k) (1 + i)) + _
  abel

theorem shift_triple (s : Sid P A) (η : Shape) (vals : List (Step × List A)) (k t : ℕ) :
    (tripleAt (listOf (shiftCtx c a δ) s η vals (.pre k)) t).1 = (tripleAt (listOf c s η vals (.pre k)) t).1 ∧
    (tripleAt (listOf (shiftCtx c a δ) s η vals (.pre k)) t).2.1 = (tripleAt (listOf c s η vals (.pre k)) t).2.1 := by
  rw [shift_listOf, tripleAt, tripleAt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  rcases (listOf c s η vals (.pre k))[t]? with _ | p <;> exact ⟨rfl, rfl⟩

theorem shift_chkMasked (s : Sid P A) (η : Shape) (pub : Pub P A) (k j : ℕ) (dg : Digest P A) (u : A) :
    chkMaskedP (shiftCtx c a δ) B s η pub (.pre k) j dg u = chkMaskedP c B s η pub (.pre k) j dg u := by
  simp only [chkMaskedP, (shift_triple c a δ s η pub.vals k _).1, (shift_triple c a δ s η pub.vals k _).2]
  rfl

def endGap (s : Sid P A) (η : Shape) (pub : Pub P A) (k j : ℕ) (pf : Proof P A) (W : A) : A :=
  throughThree (half c) 0 (sumAfter (half c) (B.rounds s [η] (.pre k) 1)
    (chal (B.chkCalls s η pub (.pre k) j pf.dg pf.ts).rnd pf.masked) W (fun _ => 0) (B.rounds s [η] (.pre k) 1)) 0
    ((B.chkCalls s η pub (.pre k) j pf.dg pf.ts).zeta pf.masked)

theorem endGap_smul (s : Sid P A) (η : Shape) (pub : Pub P A) (k j : ℕ) (pf : Proof P A) (W : A) :
    endGap c B s η pub k j pf (-(a • W)) = -(a • endGap c B s η pub k j pf W) := by
  have e : ∀ y : A, -(a • y) = LinearMap.mulLeft A (-algebraMap K A a) y := fun y => by simp [Algebra.smul_def]
  simp only [endGap, e, throughThree_map, sumAfter_map, map_zero]

theorem shift_chkForms (s : Sid P A) (η : Shape) (pub : Pub P A) (k j : ℕ) (pf : Proof P A) (e : ℕ)
    (x : Wire → A) : (chkFormsP (shiftCtx c a δ) B s η pub (.pre k) j pf e).ev x =
      (chkFormsP c B s η pub (.pre k) j pf e).ev x +
        if e < 2 then 0 else a • -endGap c B s η pub k j pf (gapSum c δ s η pub.vals k pf.dg) := by
  have hh : half (shiftCtx c a δ) = half c := rfl
  have hw : digestWeights (shiftCtx c a δ) = digestWeights c := rfl
  simp only [chkFormsP, (shift_triple c a δ s η pub.vals k _).1, (shift_triple c a δ s η pub.vals k _).2, shift_chkSum,
    hh, hw, Form.ev, (chainForm_addConst _ _ _ _ _ _ _ _ _ _ _).1, (chainForm_addConst _ _ _ _ _ _ _ _ _ _ _).2,
    add_assoc]
  congr 2
  split_ifs
  · rfl
  · rw [smul_neg]
    exact endGap_smul c B a s η pub k j pf _

variable [DecidableEq A] [DecidableEq P]

omit [DecidableEq A] [DecidableEq P] in
theorem shift_fits (hF : B.Fits c) : B.Fits (shiftCtx c a δ) :=
  ⟨hF.deal, hF.masks, fun s η vals k hm => by simpa [shiftCtx, shiftCirc] using hF.chk s η vals k hm,
    fun s ys vals k hm => by simpa [shiftCtx, shiftCirc] using hF.mul s ys vals k hm⟩

omit [DecidableEq A] [DecidableEq P] in
theorem chain_keep {ι : Type} (h : A) (m : ℕ) (rnd zeta : List A → A) (xw yw : ℕ → AForm K A ι) (S0 : AForm K A ι)
    (mk : ℕ → ι) (hζ : ∀ v, IsUnit (1 - zeta v)) (x x' : ι → A) {v : List A} {F0 G0 : A}
    (hv : chainMasked m rnd xw yw mk x = v) (hF : (chainForm h m rnd zeta xw yw S0 mk v 0).ev x = F0)
    (hG : (chainForm h m rnd zeta xw yw S0 mk v 1).ev x = G0)
    (hd : ∀ n < 2 * m + 4, x' (mk n) = x (mk n) +
      (masksFor m rnd zeta (fun t => evL x' (xw t)) (fun t => evL x' (yw t)) v F0 G0 n -
        masksFor m rnd zeta (fun t => evL x (xw t)) (fun t => evL x (yw t)) v F0 G0 n)) :
    chainMasked m rnd xw yw mk x' = v ∧ (chainForm h m rnd zeta xw yw S0 mk v 0).ev x' = F0 ∧
      (chainForm h m rnd zeta xw yw S0 mk v 1).ev x' = G0 := by
  obtain ⟨hl, hm⟩ := (shows_iff h m rnd zeta xw yw S0 mk hζ x v F0 G0).1 ⟨hv, hF, hG⟩
  exact (shows_iff h m rnd zeta xw yw S0 mk hζ x' v F0 G0).2 ⟨hl, fun n hn => by rw [hd n hn, hm n hn]; abel⟩

omit [DecidableEq A] [DecidableEq P] in
theorem ends_of_lin (s : Sid P A) (η : Shape) (pub : Pub P A) (k j : ℕ) (pf : Proof P A) (Δ : Wire → A) {e : ℕ}
    (hl : (chkFormsP c B s η pub (.pre k) j pf e).lin Δ =
      if e < 2 then 0 else endGap c B s η pub k j pf (gapSum c δ s η pub.vals k pf.dg)) (x : Wire → A) :
    (chkFormsP (shiftCtx c a δ) B s η pub (.pre k) j pf e).ev (x + a • Δ) =
      (chkFormsP c B s η pub (.pre k) j pf e).ev x := by
  rw [shift_chkForms, Form.ev, Form.ev, map_add, map_smul, hl]
  split_ifs
  · simp
  · rw [smul_neg]
    abel

theorem honest_lin (hI : 2 ≤ c.I.N) (hF : B.Fits c) {s : Sid P A} {η : Shape} {pub : Pub P A} {k j : ℕ}
    (hm : c.circ.mode s η k = .mul) (hp : η.proved = true) {a' : K} (ha : a' * a = 1) (x Δ : Wire → A) (dg : Digest P A)
    {u : A} {pf : Proof P A} (hu : c.chkPoint s η (.pre k) j dg (c.preVals s η pub.vals k x) x = u)
    (hu' : (shiftCtx c a δ).chkPoint s η (.pre k) j dg ((shiftCtx c a δ).preVals s η pub.vals k (x + a • Δ)) (x + a • Δ) = u)
    (hpf : pf = ⟨some dg, [], [u], chkMaskedP c B s η pub (.pre k) j dg u x⟩)
    (hv : chkMaskedP c B s η pub (.pre k) j dg u (x + a • Δ) = chkMaskedP c B s η pub (.pre k) j dg u x)
    (he : ∀ e < 2, (chkFormsP c B s η pub (.pre k) j pf e).ev (x + a • Δ) = (chkFormsP c B s η pub (.pre k) j pf e).ev x) :
    ∀ e < 3, (chkFormsP c B s η pub (.pre k) j pf e).lin Δ =
      if e < 2 then 0 else endGap c B s η pub k j pf (gapSum c δ s η pub.vals k pf.dg) := by
  have cancel : ∀ y : A, a • y = 0 → y = 0 := fun y hy => by rw [← one_smul K y, ← ha, mul_smul, hy, smul_zero]
  have h1 := chkComplete_boxP c B hI hF s η pub k j dg x hm hp
  have h2 := chkComplete_boxP (shiftCtx c a δ) B hI (shift_fits c B a δ hF) s η pub k j dg (x + a • Δ) hm hp
  have e1 : (c.withBoxP B).mkCheck s η pub (.pre k) j dg
      ((c.withBoxP B).chkPoint s η (.pre k) j dg ((c.withBoxP B).preVals s η pub.vals k x) x) x = pf := by
    rw [hpf, ← hu]; simp only [Ctx.mkCheck, hp, if_true]; rfl
  have e2 : ((shiftCtx c a δ).withBoxP B).mkCheck s η pub (.pre k) j dg (((shiftCtx c a δ).withBoxP B).chkPoint s η
      (.pre k) j dg (((shiftCtx c a δ).withBoxP B).preVals s η pub.vals k (x + a • Δ)) (x + a • Δ)) (x + a • Δ) = pf := by
    have e : ((shiftCtx c a δ).withBoxP B).chkPoint s η (.pre k) j dg
      (((shiftCtx c a δ).withBoxP B).preVals s η pub.vals k (x + a • Δ)) (x + a • Δ) = u := hu'
    rw [e, hpf, ← hv, ← shift_chkMasked c B a δ]; simp only [Ctx.mkCheck, hp, if_true]; rfl
  rw [e1] at h1
  rw [e2] at h2
  have g1 : (chkFormsP c B s η pub (.pre k) j pf 0).ev x * (chkFormsP c B s η pub (.pre k) j pf 1).ev x =
      (chkFormsP c B s η pub (.pre k) j pf 2).ev x := h1
  have g2 : (chkFormsP (shiftCtx c a δ) B s η pub (.pre k) j pf 0).ev (x + a • Δ) *
      (chkFormsP (shiftCtx c a δ) B s η pub (.pre k) j pf 1).ev (x + a • Δ) =
      (chkFormsP (shiftCtx c a δ) B s η pub (.pre k) j pf 2).ev (x + a • Δ) := h2
  rw [shift_chkForms, shift_chkForms, shift_chkForms, if_pos (by omega), if_pos (by omega), if_neg (by omega), add_zero,
    add_zero, he 0 (by omega), he 1 (by omega), g1] at g2
  intro e he3
  split_ifs with h2e
  · have := he e h2e
    simp only [Form.ev, map_add, map_smul] at this
    exact cancel _ (by linear_combination (exp := 1) this)
  · obtain rfl : e = 2 := by omega
    simp only [Form.ev, map_add, map_smul] at g2
    refine sub_eq_zero.1 (cancel _ ?_)
    rw [smul_sub]
    rw [smul_neg] at g2
    linear_combination (exp := 1) -g2

omit [DecidableEq A] [DecidableEq P] in
theorem chkMaskedP_congr {c c' : Ctx K A P} {B B' : BoxP A P} {s : Sid P A} {η : Shape} {pub : Pub P A} {st : Step}
    {j : ℕ} (h1 : B'.rounds s [η] st 1 = B.rounds s [η] st 1)
    (h2 : ∀ dg ts, B'.chkCalls s η pub st j dg ts = B.chkCalls s η pub st j dg ts)
    (h3 : B'.mask s [η] st 1 j = B.mask s [η] st 1 j) (h4 : c'.digestW = c.digestW)
    (h5 : listOf c' s η pub.vals st = listOf c s η pub.vals st) (dg : Digest P A) (u : A) :
    chkMaskedP c' B' s η pub st j dg u = chkMaskedP c B s η pub st j dg u := by
  simp only [chkMaskedP, digestWeights, h1, h2, h3, h4, h5]

omit [DecidableEq A] [DecidableEq P] in
theorem chkFormsP_congr {c c' : Ctx K A P} {B B' : BoxP A P} {s : Sid P A} {η : Shape} {pub : Pub P A} {st : Step}
    {j : ℕ} (h1 : B'.rounds s [η] st 1 = B.rounds s [η] st 1)
    (h2 : ∀ dg ts, B'.chkCalls s η pub st j dg ts = B.chkCalls s η pub st j dg ts)
    (h3 : B'.mask s [η] st 1 j = B.mask s [η] st 1 j) (h4 : c'.digestW = c.digestW)
    (h5 : listOf c' s η pub.vals st = listOf c s η pub.vals st) (h6 : c'.I = c.I) (h7 : c'.circ.nu = c.circ.nu)
    (pf : Proof P A) : chkFormsP c' B' s η pub st j pf = chkFormsP c B s η pub st j pf := by
  simp only [chkFormsP, chkSum, half, digestWeights, h1, h2, h3, h4, h5, h6, h7]

end Gyre.Async.Base.Gap

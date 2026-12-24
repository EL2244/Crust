import Aggregate.Unregistered.Proof.Fidelity.BoolClosed

open Finset

namespace Aggregate.Iop.Fidelity.BoolHalf.Any

open Aggregate.Iop.Inner

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {σ : ℕ → K}
  {lb : R → ℕ → R} {C : Cn R} {B : Bool8 K R}

theorem spec_tsum (hi r : List (Lc R)) : Spec X σ (tsum X.O hi r) fun c => ∀ a q : ℕ → R,
    Tab σ hi 6 a → Tab σ r 7 q → ev σ c = ∑ t ∈ range 64, eqv 6 a t * eqv 7 q t :=
  (spec_prodLoop _).mono fun c h1 h a q ha hq => by
    have e : ∀ t ∈ range 64, eqv 6 a t * eqv 7 q t = eqv 6 a t * eqv 6 q t * (1 + q 6) :=
      fun t ht => by
        have ht := mem_range.1 ht
        rw [eqv_low (k := 6) q (by omega)]; ring
    rw [sum_congr rfl e, ← sum_mul, show (64 : ℕ) = 2 ^ 6 from rfl, sum_eqv_mul X.two, h,
      List.map_append, List.prod_append, prod_eq1 h1 _ _ ha.1 (by rw [hq.1]; norm_num), prod_evs,
      List.length_map, List.length_drop, ha.1, hq.1]
    congr 1
    · exact prod_congr rfl fun k hk => by
        have := mem_range.1 hk
        rw [ha.2 k this, hq.2 k (by omega)]
    · have g : ∀ k < 1, evs σ ((r.drop 6).map fun x => add X.O x (one X.O)) k = 1 + q (6 + k) :=
        fun k hk => by
          rw [evs_getElem (by simp [hq.1]; omega), List.getElem_map, ev_add, ev_one h1,
            ← evs_getElem, evs_drop, hq.2 _ (by omega), add_comm]
      simp only [show 7 - 6 = 1 from rfl, prod_range_succ, prod_range_zero, one_mul, g 0 (by norm_num)]

def genW (B : Bool8 K R) (D : Drawn R) (q : ℕ → R) (x : Fin 2) : R :=
  let sel := eqv 3 (drop 7 q)
  let yb := eqv 4 (drop 3 (drop 7 q))
  if x = 0 then D.al 4 * (sel 2 + B.g 1 * sel 5) * ∑ y ∈ range 16, yb y * B.zk (16 + y)
  else (D.al 0 * sel 0 + D.al 1 * sel 1 + B.g 1 * D.al 2 * sel 3 + D.al 3 * sel 4) *
    ∑ y ∈ range 16, yb y * eqv 5 D.zy (16 + y)

def qSum (tl : ℕ) (q r : ℕ → R) : R := ∑ t ∈ range 64, eqv 6 (drop 7 (drop 7 q)) t * eqv tl r t

theorem spec_generic (L : Laws X lb) (F : FitsR X C B) (rw : Rows R) (zc : List (Lc R)) :
    Spec X σ (generic X.O C rw zc) fun g => ∀ (D : Drawn R) (q : ℕ → R), Agree σ B 7 rw D → Tab σ zc 20 q →
      ev σ g.1 = genW B D q 0 * qSum 7 q D.rt ∧ ev σ g.2.1 = genW B D q 1 * qSum 7 q D.zt ∧ Corr σ g.2.2 D q := by
  refine (spec_eqWires _).bind fun e8 => (spec_mul _ _).bind fun w0 => (spec_dot _ _).bind fun w1 =>
    (spec_eqWires _).bind fun y4 => (spec_prodLoop _).bind fun ys => (spec_tsum _ _).bind fun t0 =>
    (spec_tsum _ _).bind fun t1 => (spec_corr _ _).bind fun cr => (spec_prod _).bind fun g0 =>
    (spec_prod _).bind fun g1 => .pure fun h1 hg1 hg0 hcr ht1 ht0 hys hy4 hw1 hw0 he8 D q A Z => ?_
  have I := Tab.rest Z 7 13 rfl
  have he8 := Tab.eqs (Tab.head I 3 (by norm_num)) he8
  have Y := Tab.cut I 3 4 (by norm_num)
  have hy4 := Tab.eqs Y hy4
  have ht0 := ht0 _ _ (Tab.rest I 7 6 rfl) A.rt
  have ht1 := ht1 _ _ (Tab.rest I 7 6 rfl) A.zt
  have hys : ev σ ys = ∑ y ∈ range 16, eqv 4 (drop 3 (drop 7 q)) y * eqv 5 D.zy (16 + y) := by
    rw [sum_congr rfl fun y hy => by
        rw [show 16 + y = 2 ^ 4 + y from rfl, eqv_high _ (mem_range.1 hy), ← mul_assoc],
      ← sum_mul, show (16 : ℕ) = 2 ^ 4 from rfl, sum_eqv_mul X.two, hys, List.map_append,
      List.prod_append, prod_eq1 h1 _ _ Y.1 (by rw [A.zy.1]; norm_num),
      prod_congr rfl fun k hk => by
        rw [Y.2 k (mem_range.1 hk), A.zy.2 k (by have := mem_range.1 hk; omega)]]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ev_nth,
      A.zy.2 4 (by norm_num)]
  have hz : ev σ (scaled X.O y4 16 fun b => zk X.O C (16 + b)) =
      ∑ y ∈ range 16, eqv 4 (drop 3 (drop 7 q)) y * B.zk (16 + y) := by
    rw [ev_scaled]
    exact sum_congr rfl fun y hy => by rw [hy4.2 y (mem_range.1 hy), zk_eq L.wdXor F]
  have al : ∀ i < 6, ev σ (nth rw.al i) = D.al i := A.al.2
  have e8' : ∀ i < 8, ev σ (nth e8 i) = eqv 3 (drop 7 q) i := he8.2
  have hw1 := hw1.2
  simp only [List.length_cons, List.length_nil, sum_range_succ, sum_range_zero, evs, List.getD_cons_zero,
    List.getD_cons_succ, zero_add, ev_scale, Nat.reduceAdd] at hw1
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hg0 hg1
  refine ⟨?_, ?_, hcr D q A.lag (Tab.head Z 6 (by norm_num)).2⟩
  · show ev σ g0 = _
    rw [hg0, hw0, ev_add, ev_scale, hz, ht0, g_eq F, al 4 (by norm_num), e8' 2 (by norm_num), e8' 5 (by norm_num)]
    simp only [genW, qSum, if_true]
    ring
  · show ev σ g1 = _
    rw [hg1, hw1, hys, ht1, g_eq F, al 0 (by norm_num), al 1 (by norm_num), al 2 (by norm_num), al 3 (by norm_num),
      e8' 0 (by norm_num), e8' 1 (by norm_num), e8' 3 (by norm_num), e8' 4 (by norm_num)]
    simp only [genW, qSum, one_ne_zero, if_false]
    ring

def uSum (a : ℕ) (q r : ℕ → R) : R := ∑ u ∈ range 5, eqv 4 (drop 5 (drop 7 q)) (a + u) * eqv 7 r (24 * u)

theorem spec_wideSide (eu : List (Lc R)) (onGen onUnit : Lc R) (tk : List (Lc R)) (a gen r7 : Lc R) :
    Spec X σ (wideSide X.O eu onGen onUnit tk a gen r7) fun s => ∀ q r : ℕ → R,
      Tab σ eu 16 (eqv 4 (drop 5 (drop 7 q))) → Tab σ tk 128 (eqv 7 r) →
      ev σ s.1 = ev σ onGen * ev σ gen + ev σ onUnit * ev σ a * uSum 0 q r ∧
      ev σ s.2 = ev σ s.1 + ev σ r7 * (ev σ s.1 + ev σ onUnit * ev σ a * uSum 5 q r) := by
  refine (spec_dot _ _).bind fun first => (spec_dot _ _).bind fun second => (spec_mul _ _).bind fun lane =>
    (spec_mul _ _).bind fun rows => (spec_mul _ _).bind fun u0 => (spec_mul _ _).bind fun u1 =>
    (spec_lerp _ _ _).bind fun w => .pure fun _ hw h1 h0 hr hl hs hf q r he ht => ?_
  have st : ∀ i < 5, evs σ ((List.range 5).map fun i => nth tk (24 * i)) i = eqv 7 r (24 * i) := fun i hi => by
    rw [evs_range _ hi, ev_nth, ht.2 _ (by omega)]
  have a0 := Tab.head he 5 (by norm_num)
  have a1 := Tab.cut he 5 5 (by norm_num)
  have f : ev σ first = uSum 0 q r := by
    rw [hf.2, a0.1]
    exact sum_congr rfl fun i hi => by rw [a0.2 i (mem_range.1 hi), st i (mem_range.1 hi), zero_add]
  have s : ev σ second = uSum 5 q r := by
    rw [hs.2, a1.1]
    exact sum_congr rfl fun i hi => by rw [a1.2 i (mem_range.1 hi), st i (mem_range.1 hi), drop]
  exact ⟨by rw [ev_add, hr, h0, hl, f], by rw [hw, h1, hl, s]⟩

def hiW (q : ℕ → R) : R := ∏ k ∈ range 4, (1 + drop 9 (drop 7 q) k)

theorem eqv_units (q : ℕ → R) {u : ℕ} (hu : u < 16) :
    eqv 8 (drop 5 (drop 7 q)) u = eqv 4 (drop 5 (drop 7 q)) u * hiW q := by
  rw [eqv_low (k := 7) _ (by omega), eqv_low (k := 6) _ (by omega), eqv_low (k := 5) _ (by omega),
    eqv_low (k := 4) _ (by omega), hiW]
  simp only [prod_range_succ, prod_range_zero, drop]
  ring

theorem units_block (q r : ℕ → R) :
    ∑ u ∈ range 5, eqv 8 (drop 5 (drop 7 q)) u * eqv 7 r (24 * u) = hiW q * uSum 0 q r := by
  rw [uSum, mul_sum]
  exact sum_congr rfl fun u hu => by
    rw [eqv_units q (by have := mem_range.1 hu; omega), zero_add]; ring

theorem units_sig (q r : ℕ → R) :
    ∑ u ∈ range 10, eqv 8 (drop 5 (drop 7 q)) u * eqv 8 r (128 * (u / 5) + 24 * (u % 5)) =
      hiW q * (uSum 0 q r * (1 + r 7) + uSum 5 q r * r 7) := by
  rw [show 10 = 5 + 5 from rfl, sum_range_add, uSum, uSum, sum_mul, sum_mul, mul_add, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun u hu => ?_) (sum_congr rfl fun u hu => ?_)
  · have := mem_range.1 hu
    rw [eqv_units q (by omega), show 128 * (u / 5) + 24 * (u % 5) = 24 * u by omega, eqv_low (k := 7) r (by omega),
      zero_add]
    ring
  · have := mem_range.1 hu
    rw [eqv_units q (by omega), show 128 * ((5 + u) / 5) + 24 * ((5 + u) % 5) = 2 ^ 7 + 24 * u by omega,
      eqv_high (k := 7) r (by omega)]
    ring

theorem q_sig (q r : ℕ → R) : qSum 8 q r = qSum 7 q r * (1 + r 7) := by
  rw [qSum, qSum, sum_mul]
  exact sum_congr rfl fun t ht => by
    rw [eqv_low (k := 7) r (by have := mem_range.1 ht; omega), mul_assoc]

def laneW (B : Bool8 K R) (D : Drawn R) (q : ℕ → R) (x : Fin 2) : R :=
  if x = 0 then D.al 4 * Bool8.pulled D B.wb0 q (eqv 5 (drop 7 q)) else Bool8.pulled D (B.wb1 D) q (eqv 5 (drop 7 q))

theorem wb_eq (D : Drawn R) (q : ℕ → R) (x : Fin 2) : let r := if x = 0 then D.rt else D.zt
    Any.wb B D x q = (q 6 + 1) * Bool8.cr D q 0 * (genW B D q x * qSum 7 q r) +
      hiW q * q 6 * laneW B D q x * uSum 0 q r := by
  fin_cases x <;> simp only [Any.wb, Any.wrow, units_block, genW, laneW, qSum, Fin.zero_eta, Fin.mk_one,
    if_true, one_ne_zero, if_false] <;> ring

theorem ws_eq (D : Drawn R) (q : ℕ → R) (x : Fin 2) : let r := if x = 0 then D.rt else D.zt
    Any.ws B D x q = Any.wb B D x q +
      r 7 * (Any.wb B D x q + hiW q * q 6 * laneW B D q x * uSum 5 q r) := by
  have e := wb_eq (B := B) D q x
  have s := q_sig q
  simp only [qSum] at s
  simp only at e ⊢
  rw [e]
  fin_cases x <;> simp only [Any.ws, Any.wrow, units_sig, s, genW, laneW, qSum, Fin.zero_eta, Fin.mk_one,
    if_true, one_ne_zero, if_false] <;> ring

theorem spec_wRowWide (L : Laws X lb) (F : FitsR X C B) (rw : Rows R)
    (tk : List (Lc R) × List (Lc R)) (zc : List (Lc R)) :
    Spec X σ (wRowWide X.O C rw tk zc) fun w => ∀ (D : Drawn R) (q : ℕ → R), Agree σ B 12 rw D →
      Slots σ tk D → Tab σ zc 20 q → w.1.length = 2 ∧ w.2.length = 2 ∧
        ∀ x : Fin 2, evs σ w.1 x = Any.wb B D x q ∧ evs σ w.2 x = Any.ws B D x q := by
  refine (spec_generic L F _ _).bind fun gen => (spec_eqWires _).bind fun elo => (spec_eqWires _).bind fun eu =>
    (spec_pulled _ _).bind fun u => (spec_bySide L F _ _).bind fun a => (spec_mul _ _).bind fun a0 =>
    (spec_mul _ _).bind fun onGen => (spec_prod _).bind fun onUnit =>
    (spec_each _ _ _ fun x _ => spec_wideSide eu onGen onUnit x.1 x.2.1 x.2.2.1 x.2.2.2).bind fun s =>
    .pure fun h1 hs hU hG ha0 ha hu heu helo hgen D q A S Z => ?_
  have I := Tab.rest Z 7 13 rfl
  obtain ⟨g0, g1, hcr⟩ := hgen D q A.block Z
  have helo := Tab.eqs (Tab.head I 5 (by norm_num)) helo
  have heu := Tab.eqs (Tab.cut I 5 4 (by norm_num)) heu
  obtain ⟨b0, b1⟩ := ha D q _ A.wb1 (hu D q _ hcr (Tab.head helo 25 (by norm_num)))
  have c6 : ev σ (nth zc 6) = q 6 := Z.2 6 (by norm_num)
  have J := Tab.rest I 9 4 rfl
  rw [ev_add, ev_one h1, c6, ev_nth, hcr.zero] at hG
  have hU' : ev σ onUnit = hiW q * q 6 := by
    rw [hU, List.map_append, List.prod_append, prod_evs, List.length_map, J.1, hiW]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, c6]
    refine congrArg (· * _) (prod_congr rfl fun k hk => ?_)
    have hk := mem_range.1 hk
    rw [evs_getElem (by rw [List.length_map, J.1]; exact hk), List.getElem_map, ev_add, ev_one h1, ← evs_getElem,
      J.2 k hk, add_comm]
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hs
  obtain ⟨s0, _, k0, ⟨s1, _, k1, rfl, rfl⟩, rfl⟩ := hs
  obtain ⟨x0, y0⟩ := k0 q _ heu S.1
  obtain ⟨x1, y1⟩ := k1 q _ heu S.2
  have l0 : ev σ a0 = laneW B D q 0 := by rw [ha0, b0, ev_nth, A.al.2 4 (by norm_num)]; rfl
  have l1 : ev σ a.2 = laneW B D q 1 := b1
  simp only [hG, hU', l0, l1, g0, g1, ev_nth, A.rt.2 7 (by norm_num), A.zt.2 7 (by norm_num)] at x0 y0 x1 y1
  have w0 : ev σ s0.1 = Any.wb B D 0 q := x0.trans (wb_eq D q 0).symm
  have w1 : ev σ s1.1 = Any.wb B D 1 q := x1.trans (wb_eq D q 1).symm
  rw [w0] at y0
  rw [w1] at y1
  refine ⟨rfl, rfl, fun x => ?_⟩
  fin_cases x
  · exact ⟨w0, y0.trans (ws_eq D q 0).symm⟩
  · exact ⟨w1, y1.trans (ws_eq D q 1).symm⟩

theorem spec_bindWeight (L : Laws X lb) (F : FitsR X C B) (p1w : List (Lc R)) (al5 : Lc R)
    (ps pj : List (Lc R)) : Spec X σ (bindWeight X.O p1w al5 ps pj) fun c => ∀ p q : ℕ → R,
      Tab σ pj 17 p → Tab σ ps 6 (drop 17 p) → Tab σ p1w 17 q →
      ev σ c = ev σ al5 * Any.sampleWeight B q p :=
  (spec_prodLoop _).mono fun c h1 h p q hj hs hq => by
    rw [h, List.map_append, List.map_append, List.prod_append, List.prod_append, prod_zipIdx,
      prod_eq1 h1 _ _ hq.1 hj.1.ge, hs.1, Any.sampleWeight, eqPt,
      prod_congr (s₁ := range 17) rfl fun k hk => show 1 + evs σ p1w k + evs σ pj k = 1 + q k + p k by
        rw [hq.2 k (mem_range.1 hk), hj.2 k (mem_range.1 hk)],
      prod_congr (s₁ := range 6) rfl fun k hk => show ev σ (add X.O (one X.O) (scale X.O (nth ps k)
        (X.O.ck (1 ^^^ 2 ^ 2 ^ k)))) = 1 + p (17 + k) * (1 + algebraMap K R B.x ^ 2 ^ k) by
          have hk := mem_range.1 hk
          have e : 2 ^ k < 64 := (Nat.pow_lt_pow_right (by norm_num) hk : 2 ^ k < 2 ^ 6)
          rw [ev_add, ev_one h1, ev_scale, ev_nth, hs.2 k hk, X.ck, L.wdXor 1 (by norm_num) _
            (Nat.pow_lt_pow_right (by norm_num) e), X.one, F.x _ e, map_add, map_one, map_pow, drop]]
    simp [mul_comm]

theorem spec_linkWeight (eval : List (Lc R) → List (Lc R) → M R (Lc R)) (l : Link R) (lw : Lc R)
    (ps pj : List (Lc R)) (Φ : Lc R → Prop) (he : Spec X σ (eval ps (pj.take l.logLen)) Φ) :
    Spec X σ (linkWeight X.O eval l lw ps pj) fun c => ∃ e, Φ e ∧ ∀ p : ℕ → R,
      l.logLen ≤ 17 → Tab σ pj 17 p → ev σ c = ev σ lw * (ev σ e *
        ∏ k ∈ Ico l.logLen 17, if l.base.testBit k then p k else 1 + p k) :=
  he.bind fun e => (spec_prod _).mono fun c h1 h hΦ => ⟨e, hΦ, fun p hl hj => by
    rw [h, List.map_append, List.prod_append, prod_evs, List.length_map, List.length_range',
      prod_Ico_eq_prod_range,
      prod_congr rfl fun k hk => show evs σ ((List.range' l.logLen (17 - l.logLen)).map fun k =>
        if l.base.testBit k then nth pj k else add X.O (nth pj k) (one X.O)) k =
        if l.base.testBit (l.logLen + k) then p (l.logLen + k) else 1 + p (l.logLen + k) by
          have hk := mem_range.1 hk
          rw [evs_getElem (by simpa using hk), List.getElem_map, List.getElem_range', one_mul]
          have e := hj.2 _ (show l.logLen + k < 17 by omega)
          split_ifs
          exacts [e, by rw [ev_add, ev_one h1, ev_nth, e, add_comm]]]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring⟩

end Aggregate.Iop.Fidelity.BoolHalf.Any

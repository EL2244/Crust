import Aggregate.Circuit.Proof.Fidelity.BoolClosing

open Finset

namespace Aggregate.Iop.Fidelity.BoolHalf

open Aggregate.Iop.Inner

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {σ : ℕ → K}
  {lb : R → ℕ → R} {C : Cn R} {B : Bool8 K R}

theorem sum_eqv_mul (two : (2 : R) = 0) (a b : ℕ → R) (n : ℕ) :
    ∑ t ∈ range (2 ^ n), eqv n a t * eqv n b t = ∏ k ∈ range n, (1 + a k + b k) := by
  induction n with
  | zero => simp [eqv]
  | succ n ih =>
    rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by ring, sum_range_add, prod_range_succ, ← ih, sum_mul,
      ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have ht := mem_range.1 ht
    rw [eqv_low a ht, eqv_low b ht, eqv_high a ht, eqv_high b ht]
    linear_combination eqv n a t * eqv n b t * a n * b n * two

theorem spec_tsum (hi r : List (Lc R)) : Spec X σ (tsum X.O hi r) fun c => ∀ a q : ℕ → R,
    Tab σ hi 6 a → Tab σ r 8 q → ev σ c = ∑ t ∈ range 64, eqv 6 a t * eqv 8 q t :=
  (spec_prodLoop _).mono fun c h1 h a q ha hq => by
    have e : ∀ t ∈ range 64, eqv 6 a t * eqv 8 q t = eqv 6 a t * eqv 6 q t * ((1 + q 6) * (1 + q 7)) :=
      fun t ht => by
        have ht := mem_range.1 ht
        rw [eqv_low (k := 7) q (by omega), eqv_low (k := 6) q (by omega)]; ring
    rw [sum_congr rfl e, ← sum_mul, show (64 : ℕ) = 2 ^ 6 from rfl, sum_eqv_mul X.two, h,
      List.map_append, List.prod_append, prod_eq1 h1 _ _ ha.1 (by rw [hq.1]; norm_num), prod_evs,
      List.length_map, List.length_drop, ha.1, hq.1]
    congr 1
    · exact prod_congr rfl fun k hk => by
        have := mem_range.1 hk
        rw [ha.2 k this, hq.2 k (by omega)]
    · have g : ∀ k < 2, evs σ ((r.drop 6).map fun x => add X.O x (one X.O)) k = 1 + q (6 + k) :=
        fun k hk => by
          rw [evs_getElem (by simp [hq.1]; omega), List.getElem_map, ev_add, ev_one h1,
            ← evs_getElem, evs_drop, hq.2 _ (by omega), add_comm]
      simp only [show 8 - 6 = 2 from rfl, prod_range_succ, prod_range_zero, one_mul,
        g 0 (by norm_num), g 1 (by norm_num)]

theorem Tab.cut {l : List (Lc R)} {n : ℕ} {q : ℕ → R} (h : Tab σ l n q) (a b : ℕ) (hab : a + b ≤ n) :
    Tab σ ((l.drop a).take b) b (drop a q) :=
  ⟨by simp [h.1]; omega, fun i hi => by rw [evs_take hi, evs_drop, h.2 _ (by omega), drop]⟩

theorem Tab.rest {l : List (Lc R)} {n : ℕ} {q : ℕ → R} (h : Tab σ l n q) (a b : ℕ) (hab : a + b = n) :
    Tab σ (l.drop a) b (drop a q) :=
  ⟨by simp [h.1]; omega, fun i hi => by rw [evs_drop, h.2 _ (by omega), drop]⟩

theorem Tab.head {l : List (Lc R)} {n : ℕ} {q : ℕ → R} (h : Tab σ l n q) (b : ℕ) (hb : b ≤ n) :
    Tab σ (l.take b) b q :=
  ⟨by simp [h.1]; omega, fun i hi => by rw [evs_take hi, h.2 _ (by omega)]⟩

theorem Tab.eqs {l t : List (Lc R)} {n : ℕ} {q : ℕ → R} (h : Tab σ l n q)
    (ht : Tab σ t (2 ^ l.length) (eqv l.length (evs σ l))) : Tab σ t (2 ^ n) (eqv n q) := by
  rw [h.1] at ht
  exact ht.congr fun i _ => eqv_congr h.2 i

theorem spec_wRow (L : Laws X lb) (F : FitsR X C B) (rw : Rows R)
    (tk : List (Lc R) × List (Lc R)) (zc : List (Lc R)) :
    Spec X σ (wRow X.O C rw tk zc) fun c => ∀ (D : Drawn R) (q : ℕ → R), Agree σ B rw D →
      Slots σ tk D → Tab σ zc 20 q → ev σ c = B.wrow D q := by
  refine (spec_eqWires _).bind fun e8 => (spec_mul _ _).bind fun w0 => (spec_dot _ _).bind fun w1 =>
    (spec_eqWires _).bind fun y4 => (spec_prodLoop _).bind fun ys => (spec_tsum _ _).bind fun t0 =>
    (spec_tsum _ _).bind fun t1 => (spec_corr _ _).bind fun cr => (spec_prod _).bind fun g0 =>
    (spec_prod _).bind fun g1 => (spec_mul _ _).bind fun gen => (spec_eqWires _).bind fun elo =>
    (spec_eqWires _).bind fun eu => (spec_pulled _ _).bind fun u => (spec_bySide L F _ _).bind fun a =>
    (spec_dot _ _).bind fun b0 => (spec_dot _ _).bind fun b1 => (spec_prod _).bind fun s0 =>
    (spec_dot _ _).bind fun un => (spec_mul _ _).bind fun x => (spec_mul _ _).bind fun y =>
    .pure fun h1 hy hx hun hs0 hb1 hb0 ha hu heu helo hgen hg1 hg0 hcr ht1 ht0 hys hy4 hw1 hw0 he8
      D q A S Z => ?_
  have I := Tab.rest Z 7 13 rfl
  have he8 := Tab.eqs (Tab.head I 3 (by norm_num)) he8
  have Y := Tab.cut I 3 4 (by norm_num)
  have hy4 := Tab.eqs Y hy4
  have helo := Tab.eqs (Tab.head I 5 (by norm_num)) helo
  have heu := Tab.head (Tab.eqs (Tab.rest I 5 8 rfl) heu) 10 (by norm_num)
  have hcr := hcr D q A.lag (Tab.head Z 6 (by norm_num)).2
  obtain ⟨ha0, ha1⟩ := ha D q _ A (hu D q _ hcr (Tab.head helo 25 (by norm_num)))
  have ht0 := ht0 _ _ (Tab.rest I 7 6 rfl) A.rt
  have ht1 := ht1 _ _ (Tab.rest I 7 6 rfl) A.zt
  have ub : ∀ (t : List (Lc R)) (p : ℕ → R), Tab σ t 256 (eqv 8 p) →
      ∑ i ∈ range (eu.take 10).length, evs σ (eu.take 10) i *
        evs σ ((List.range 10).map fun u => nth t (24 * u)) i =
      ∑ u ∈ range 10, eqv 8 (drop 5 (drop 7 q)) u * eqv 8 p (24 * u) := fun t p ht => by
    rw [heu.1]
    exact sum_congr rfl fun i hi => by
      have hi := mem_range.1 hi
      rw [heu.2 i hi, evs_range _ hi, ev_nth, ht.2 _ (by omega)]
  have hb0 := hb0.2.trans (ub _ _ S.1)
  have hb1 := hb1.2.trans (ub _ _ S.2)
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
  have hun := hun.2
  simp only [List.length_cons, List.length_nil, sum_range_succ, sum_range_zero, evs, List.getD_cons_zero,
    List.getD_cons_succ, zero_add, ev_scale, ev_one h1, mul_one, Nat.reduceAdd] at hw1 hun
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hg0 hg1 hs0
  have c6 : ev σ (nth zc 6) = q 6 := Z.2 6 (by norm_num)
  have c0 : ev σ (nth cr 0) = Bool8.cr D q 0 := hcr.zero
  rw [ev_add, hx, hy, hgen, hun, hs0, ev_add, ev_add, hg0, hg1, hw0, hw1, ev_add, ev_scale, hz, hys,
    ht0, ht1, hb0, hb1, ha0, ha1, ev_one h1, c6, c0, g_eq F, al 0 (by norm_num), al 1 (by norm_num),
    al 2 (by norm_num), al 3 (by norm_num), al 4 (by norm_num), e8' 0 (by norm_num),
    e8' 1 (by norm_num), e8' 2 (by norm_num), e8' 3 (by norm_num), e8' 4 (by norm_num),
    e8' 5 (by norm_num)]
  simp only [Bool8.wrow]
  ring

end Aggregate.Iop.Fidelity.BoolHalf

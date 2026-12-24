import Aggregate.Circuit.Proof.Fidelity.BoolClosed
import Aggregate.Circuit.Proof.Fidelity.BoolWrow
import Aggregate.Unregistered.Statement.Fidelity.BoolDefs
import Aggregate.Unregistered.Statement.Inner.Bool

open Finset

namespace Aggregate.Iop.Fidelity.BoolHalf.Any

open Aggregate.Iop.Inner
open Aggregate.Iop.Inner.Any (top bs)

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {lb : R → ℕ → R} {σ : ℕ → K}
  {C : Cn R} {B : Bool8 K R}

structure Agree (σ : ℕ → K) (B : Bool8 K R) (tl : ℕ) (rw : Rows R) (D : Drawn R) : Prop where
  lag : Tab σ rw.lag 64 D.lag
  al : Tab σ rw.al 6 D.al
  rt : Tab σ rw.rt tl D.rt
  zt : Tab σ rw.zt tl D.zt
  zy : Tab σ rw.zy 5 D.zy
  wb1 : Tab σ rw.wb1 25 (B.wb1 D)

theorem Agree.block {rw : Rows R} {D : Drawn R} (A : Agree σ B 12 rw D) : Agree σ B 7 (inBlock rw) D :=
  ⟨A.lag, A.al, Tab.head A.rt 7 (by norm_num), Tab.head A.zt 7 (by norm_num), A.zy, A.wb1⟩

def Slots (σ : ℕ → K) (tk : List (Lc R) × List (Lc R)) (D : Drawn R) : Prop :=
  Tab σ tk.1 128 (eqv 7 D.rt) ∧ Tab σ tk.2 128 (eqv 7 D.zt)

theorem spec_rowsNew (F : FitsR X C B) (lag al rt zt zy : List (Lc R)) :
    Spec X σ (rowsNew X.O C lag al rt zt zy) fun rw =>
      (rw.lag = lag ∧ rw.al = al ∧ rw.rt = rt ∧ rw.zt = zt ∧ rw.zy = zy) ∧
      ∀ D : Drawn R, Tab σ lag 64 D.lag → Tab σ al 6 D.al → Tab σ rt 12 D.rt → Tab σ zt 12 D.zt →
        Tab σ zy 5 D.zy → Agree σ B 12 rw D := by
  refine (spec_eqWires zy).bind fun yt => (spec_each_tab 25 _ _ fun i _ => spec_mul _ _).bind
    fun wb => .pure fun _ hw hy => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun D h1 h2 h3 h4 h5 =>
      ⟨h1, h2, h3, h4, h5, hw.congr fun i hi => ?_⟩⟩
  have hq : i / 5 < 2 ^ zy.length := by rw [h5.1]; omega
  rw [ev_scale, ev_nth, hy.2 _ hq, h5.1, eqv_congr h5.2, F.d _ (Nat.mod_lt _ (by norm_num)),
    Bool8.wb1, mul_assoc]
  congr 2
  have a0 := h2.2 0 (by norm_num)
  have a1 := h2.2 1 (by norm_num)
  have a2 := h2.2 2 (by norm_num)
  have a3 := h2.2 3 (by norm_num)
  have : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize i % 5 = k at this
  interval_cases k <;>
    simp only [nth, List.getD_cons_zero, List.getD_cons_succ, ev_add, ← a0, ← a1, ← a2, ← a3] <;> rfl

theorem spec_slotTables (rw : Rows R) :
    Spec X σ (slotTables X.O rw) fun tk => ∀ D, Agree σ B 7 rw D → Slots σ tk D :=
  (spec_scope (spec_eqWires _)).bind fun _ => (spec_scope (spec_eqWires _)).bind fun _ =>
    .pure fun _ hb ha D A => by
      rw [A.rt.1] at ha; rw [A.zt.1] at hb
      exact ⟨ha.congr fun i _ => eqv_congr A.rt.2 i, hb.congr fun i _ => eqv_congr A.zt.2 i⟩

theorem spec_bySide (L : Laws X lb) (F : FitsR X C B) (rw : Rows R) (u : List (Lc R)) :
    Spec X σ (bySide X.O C rw u) fun s => ∀ (D : Drawn R) (a wv : ℕ → R), Tab σ rw.wb1 25 (B.wb1 D) →
      Tab σ u 25 (pulledV D a wv) →
      ev σ s.1 = Bool8.pulled D B.wb0 a wv ∧ ev σ s.2 = Bool8.pulled D (B.wb1 D) a wv := by
  refine (spec_dot _ _).bind fun _ => .pure fun _ h D a wv A hu => ⟨?_, ?_⟩
  · rw [ev_scaled]
    exact sum_congr rfl fun i hi => by
      rw [hu.2 i (mem_range.1 hi), wb0_eq L.wdXor F]; rfl
  · rw [h.2, List.length_map, List.length_range]
    exact sum_congr rfl fun i hi => by
      have hi := mem_range.1 hi
      rw [evs_range _ hi, ev_nth, A.2 _ (dst_lt i hi), hu.2 i hi, mul_comm]; rfl

theorem prod_top {r : List (Lc R)} {n : ℕ} {q : ℕ → R} (h : Tab σ r n q) (hn : 12 ≤ n) :
    (((r.drop 8).take 4).map (ev σ)).prod = top q := by
  have c := Tab.cut h 8 4 hn
  rw [prod_evs, c.1, top, prod_Ico_eq_prod_range]
  exact prod_congr rfl fun k hk => c.2 k (mem_range.1 hk)

theorem spec_blockSide (f : Lc R) (pj r : List (Lc R)) : Spec X σ (blockSide X.O f pj r) fun s =>
    ∀ q p : ℕ → R, Tab σ r 12 q → Tab σ pj 17 p → ev σ f = top p →
      ev σ s.1 = top q ∧ ev σ s.2.1 = Any.eh q p ∧ ev σ s.2.2 = bs q p := by
  refine (spec_prod _).bind fun pi => (spec_eqEval _ _).bind fun high => (spec_mul _ _).bind fun e =>
    (spec_prod _).bind fun sig => .pure fun h1 hs he hh hp q p hr hj hf => ?_
  have a := Tab.cut hr 8 4 le_rfl
  have b := Tab.cut hj 8 4 (by norm_num)
  have low : ev σ (eq1 X.O (nth r 7) (nth pj 7)) = 1 + q 7 + p 7 := by
    rw [ev_eq1 h1, ev_nth, ev_nth, hr.2 7 (by norm_num), hj.2 7 (by norm_num)]; ring
  have e' : ev σ e = Any.eh q p := by
    rw [he, low, hh.2, a.1, Any.eh, prod_eq_prod_Ico_succ_bot (by norm_num), prod_Ico_eq_prod_range]
    exact congrArg _ (prod_congr rfl fun k hk => by
      rw [a.2 k (mem_range.1 hk), b.2 k (mem_range.1 hk), drop, drop]; ring)
  rw [prod_top hr le_rfl] at hp
  refine ⟨hp, e', ?_⟩
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hs
  show ev σ (add X.O e sig) = _
  rw [ev_add, e', hs, hp, hf, low, bs, mul_assoc]

structure Factors (σ : ℕ → K) (b : Blocks R) (D : Drawn R) (p : ℕ → R) : Prop where
  f : ev σ b.f = top p
  pi : Tab σ b.pi 2 fun x => top (if x = 0 then D.rt else D.zt)
  eh : Tab σ b.eh 2 fun x => Any.eh (if x = 0 then D.rt else D.zt) p
  sigma : Tab σ b.sigma 2 fun x => bs (if x = 0 then D.rt else D.zt) p

theorem tab_two {a b : Lc R} {f : ℕ → R} (h0 : ev σ a = f 0) (h1 : ev σ b = f 1) : Tab σ [a, b] 2 f :=
  ⟨rfl, fun i hi => by interval_cases i; exacts [h0, h1]⟩

theorem spec_blocks (rw : Rows R) (pj : List (Lc R)) : Spec X σ (blocks X.O rw pj) fun b =>
    ∀ (D : Drawn R) (p : ℕ → R), Agree σ B 12 rw D → Tab σ pj 17 p → Factors σ b D p := by
  refine (spec_prod _).bind fun f => (spec_each _ _ _ fun r _ => spec_blockSide f pj r).bind fun s =>
    .pure fun _ hs hf D p A hj => ?_
  rw [prod_top hj (by norm_num)] at hf
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hs
  obtain ⟨s0, _, h0, ⟨s1, _, h1, rfl, rfl⟩, rfl⟩ := hs
  obtain ⟨a0, b0, c0⟩ := h0 _ _ A.rt hj hf
  obtain ⟨a1, b1, c1⟩ := h1 _ _ A.zt hj hf
  exact ⟨hf, tab_two a0 a1, tab_two b0 b1, tab_two c0 c1⟩

theorem shift_split (two : (2 : R) = 0) (f : ℕ → R) :
    ∑ t ∈ range 127, f (t + 1) +
      ∑ t ∈ range 128, (if (1 ≤ t && (120 ≤ t || t % 24 == 0)) = true then f t else 0) =
      ∑ u ∈ range 5, ∑ j ∈ Ico 1 24, f (24 * u + j) := by
  have e : ∑ t ∈ range 127, f (t + 1) = ∑ t ∈ range (127 + 1), if 1 ≤ t then f t else 0 := by
    rw [sum_range_succ' _ 127, if_neg (by norm_num), add_zero]
    exact sum_congr rfl fun t _ => (if_pos (by omega)).symm
  have k : ∀ t, (if 1 ≤ t then f t else 0) +
      (if (1 ≤ t && (120 ≤ t || t % 24 == 0)) = true then f t else 0) =
      if t < 120 ∧ t % 24 ≠ 0 then f t else 0 := fun t => by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    split_ifs <;> first | omega | exact add_zero _ | simp | linear_combination f t * two
  rw [e, ← sum_add_distrib, sum_congr rfl fun t _ => k t,
    show 127 + 1 = 24 * 5 + 8 from rfl, sum_range_add, sum_blocks,
    sum_eq_zero (s := range 8) fun t _ => if_neg (by omega), add_zero]
  refine sum_congr rfl fun u hu => ?_
  have := mem_range.1 hu
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by norm_num), if_neg (by omega), zero_add]
  exact sum_congr rfl fun j hj => if_pos (by have := mem_Ico.1 hj; omega)

theorem same_split (two : (2 : R) = 0) (f : ℕ → R) :
    ∑ t ∈ range 128, f t + ∑ t ∈ range 128, (if decide (120 ≤ t) = true then f t else 0) =
      ∑ u ∈ range 5, ∑ j ∈ range 24, f (24 * u + j) := by
  have k : ∀ t, f t + (if decide (120 ≤ t) = true then f t else 0) =
      if t < 120 then f t else 0 := fun t => by
    simp only [decide_eq_true_eq]
    split_ifs <;> first | omega | exact add_zero _ | linear_combination f t * two
  rw [← sum_add_distrib, sum_congr rfl fun t _ => k t,
    show 128 = 24 * 5 + 8 from rfl, sum_range_add, sum_blocks,
    sum_eq_zero (s := range 8) fun t _ => if_neg (by omega), add_zero]
  exact sum_congr rfl fun u hu => sum_congr rfl fun j hj => if_pos (by
    have := mem_range.1 hu; have := mem_range.1 hj; omega)

theorem spec_shifts (r tk pj et : List (Lc R)) : Spec X σ (shifts X.O r tk pj et) fun c =>
    ∀ q p : ℕ → R, Tab σ r 7 q → Tab σ tk 128 (eqv 7 q) → Tab σ pj 7 p → Tab σ et 128 (eqv 7 p) →
      ev σ c = ∑ u ∈ range 5, ∑ j ∈ Ico 1 24, eqv 7 q (24 * u + j) * eqv 7 p (24 * u + j - 1) := by
  refine (spec_shiftedPairs _ _).bind fun _ => (spec_dot _ _).bind fun _ =>
    .pure fun _ ho hf q p hr ht hp he => ?_
  rw [ev_add, hf.2.2, ho.2, noShift, dot_filter, hr.1,
    ← shift_split X.two fun t => eqv 7 q t * eqv 7 p (t - 1)]
  congr 1
  · exact sum_congr rfl fun t _ => by rw [eqv_congr hr.2, eqv_congr hp.2, Nat.add_sub_cancel]
  · refine sum_congr rfl fun t h => ?_
    have := mem_range.1 h
    rw [ev_nth, ev_nth, ht.2 t this, he.2 (t - 1) (by omega)]

theorem spec_closed (L : Laws X lb) (F : FitsR X C B) (rw : Rows R)
    (tk : List (Lc R) × List (Lc R)) (ps pj eh : List (Lc R)) :
    Spec X σ (closed X.O C rw tk ps pj eh) fun r => ∀ (D : Drawn R) (p : ℕ → R), Agree σ B 7 rw D →
      Slots σ tk D → Tab σ (pj.take 7) 7 p → Tab σ (pj.drop 7) 5 (drop 12 p) → Tab σ ps 6 (drop 17 p) →
      Tab σ eh 2 (fun x => Any.eh (if x = 0 then D.rt else D.zt) p) →
      ev σ r.1 = Any.rr B D p ∧ ev σ r.2 = Any.kr B D := by
  refine (spec_eqWires _).bind fun et => (spec_eqWires _).bind fun el =>
    (spec_corr _ _).bind fun r => (spec_pulled _ _).bind fun u => (spec_bySide L F _ _).bind fun rv =>
    (spec_shifts _ _ _ _).bind fun sh0 => (spec_shifts _ _ _ _).bind fun sh1 =>
    (spec_prodLoop _).bind fun full => (spec_dot _ _).bind fun off =>
    (spec_mul _ _).bind fun t0 => (spec_mul _ _).bind fun t1 => (spec_mul _ _).bind fun sm =>
    (spec_prod _).bind fun out =>
    (spec_mul _ _).bind fun s0 => (spec_mul _ _).bind fun s0' => (spec_mul _ _).bind fun s1 =>
    (spec_each_tab 24 _ (fun j => ∑ u ∈ range 5, evs σ tk.1 (24 * u + j)) fun j _ =>
      (spec_fix _).mono fun _ _ h => h.trans (ev_sum_range 5 _)).bind fun a =>
    (spec_dot _ _).bind fun v => (spec_mul _ _).bind fun crr =>
    .pure fun h1 hcrr hv ha hs1 hs0' hs0 hout hsm ht1 ht0 hoff hfull hsh1 hsh0 hrv hu hr hel het D p A S j7 j5 hs he => ?_
  have het := Tab.eqs j7 het
  have hel : Tab σ (el.take 25) 25 (eqv 5 (drop 12 p)) := Tab.head (Tab.eqs j5 hel) 25 (by norm_num)
  have hr := hr D (drop 17 p) A.lag hs.2
  have hrv := hrv D _ _ A.wb1 (hu D _ _ hr hel)
  have hsh0 := hsh0 _ _ A.rt S.1 j7 het
  have hsh1 := hsh1 _ _ A.zt S.2 j7 het
  have al4 : ev σ (nth rw.al 4) = D.al 4 := A.al.2 4 (by norm_num)
  have e0 : ev σ (nth eh 0) = Any.eh D.rt p := he.2 0 (by norm_num)
  have e1 : ev σ (nth eh 1) = Any.eh D.zt p := he.2 1 (by norm_num)
  constructor
  · have sm : ev σ full + ev σ off =
        ∑ u ∈ range 5, ∑ j ∈ range 24, eqv 7 D.rt (24 * u + j) * eqv 7 p (24 * u + j) := by
      rw [hfull, prod_eq1_range h1 _ _ (A.rt.1.trans j7.1.symm), hoff.2, noRound, dot_filter, A.rt.1,
        ← sum_eq_eq X.two, ← same_split X.two fun t => eqv 7 D.rt t * eqv 7 p t,
        show 2 ^ 7 = 128 by norm_num]
      refine congrArg₂ (· + ·) ?_ ?_
      · exact sum_congr rfl fun t _ => by rw [eqv_congr A.rt.2, eqv_congr j7.2]
      · refine sum_congr rfl fun t h => ?_
        have := mem_range.1 h
        rw [ev_nth, ev_nth, S.1.2 t this, het.2 t this]
    have ro : ev σ (scaled X.O (el.take 25) 25 (wo X.O C)) =
        ∑ l ∈ range 25, eqv 5 (drop 12 p) l * B.wo l := by
      rw [ev_scaled]
      exact sum_congr rfl fun l hl => by rw [hel.2 l (mem_range.1 hl), wo_eq L.wdXor F]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hout
    rw [hsm, ev_add, sm, ro, ev_nth, hr.zero, e0] at hout
    show ev σ (add X.O s0' s1) = _
    rw [ev_add, hs0', hs1, ev_add, hs0, hout, al4, hrv.1, hrv.2, ht0, ht1, hsh0, hsh1, e0, e1]
    simp only [Any.rr]
    ring
  · show ev σ crr = _
    rw [hcrr, ev_scale, hv.2, ha.1, al4, wo_eq L.wdXor F, Any.kr, mul_assoc, mul_comm (B.wo 0),
      sum_comm]
    congr 2
    refine sum_congr rfl fun j hj' => ?_
    have hj' := mem_range.1 hj'
    rw [ha.2 j hj', ← sum_mul]
    congr 1
    · exact sum_congr rfl fun u hu => S.1.2 _ (by have := mem_range.1 hu; omega)
    · have hl : j < rc.length := hj'
      rw [evs_getElem (by rwa [List.length_map]), List.getElem_map, ev_lincombK, comb_eq,
        List.length_map, List.length_range, ← List.getD_eq_getElem _ 0 hl, rc_eq j hj']
      refine sum_congr rfl fun b hb => ?_
      have hb := mem_range.1 hb
      rw [A.lag.2 b hb, List.getD_eq_getElem _ _ (by simpa using hb), List.getElem_map,
        List.getElem_range, BitVec.testBit_toNat]
      split_ifs
      · rw [X.one, map_one, mul_one]
      · rw [wd_zero L.wdXor, map_zero, mul_zero]

end Aggregate.Iop.Fidelity.BoolHalf.Any

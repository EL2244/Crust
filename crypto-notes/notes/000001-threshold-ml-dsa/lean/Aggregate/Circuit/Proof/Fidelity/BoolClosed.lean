import Aggregate.Circuit.Proof.Fidelity.BoolRows

open Finset

namespace Aggregate.Iop.Fidelity.BoolHalf

open Aggregate.Iop.Inner

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {lb : R → ℕ → R} {σ : ℕ → K}
  {C : Cn R} {B : Bool8 K R}

def shiftSum (n : ℕ) (a b : ℕ → R) : R := ∑ t ∈ range (2 ^ n - 1), eqv n a (t + 1) * eqv n b t

def corner (n : ℕ) (a b : ℕ → R) : R := eqv n a 0 * eqv n b (2 ^ n - 1)

theorem shiftSum_succ (two : (2 : R) = 0) (n : ℕ) (a b : ℕ → R) : shiftSum (n + 1) a b =
    shiftSum n a b * (a n + b n + 1) + corner n a b * (a n + a n * b n) := by
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  have e : 2 ^ (n + 1) - 1 = (2 ^ n - 1 + 1) + (2 ^ n - 1) := by rw [pow_succ]; omega
  have h1 : ∑ t ∈ range (2 ^ n - 1), eqv (n + 1) a (t + 1) * eqv (n + 1) b t =
      shiftSum n a b * ((1 + a n) * (1 + b n)) := by
    rw [shiftSum, sum_mul]
    refine sum_congr rfl fun t ht => ?_
    have := mem_range.1 ht
    rw [eqv_low a (by omega), eqv_low b (by omega)]; ring
  have h2 : eqv (n + 1) a (2 ^ n - 1 + 1) * eqv (n + 1) b (2 ^ n - 1) =
      corner n a b * (a n * (1 + b n)) := by
    rw [show 2 ^ n - 1 + 1 = 2 ^ n + 0 by omega, eqv_high a hp, eqv_low b (by omega), corner]; ring
  have h3 : ∑ t ∈ range (2 ^ n - 1), eqv (n + 1) a (2 ^ n - 1 + 1 + t + 1) *
      eqv (n + 1) b (2 ^ n - 1 + 1 + t) = shiftSum n a b * (a n * b n) := by
    rw [shiftSum, sum_mul]
    refine sum_congr rfl fun t ht => ?_
    have := mem_range.1 ht
    rw [show 2 ^ n - 1 + 1 + t + 1 = 2 ^ n + (t + 1) by omega,
      show 2 ^ n - 1 + 1 + t = 2 ^ n + t by omega, eqv_high a (by omega), eqv_high b (by omega)]
    ring
  conv_lhs => rw [shiftSum, e, sum_range_add, sum_range_succ, h1, h2, h3]
  linear_combination shiftSum n a b * (a n * b n) * two

theorem corner_succ (n : ℕ) (a b : ℕ → R) :
    corner (n + 1) a b = corner n a b * (b n + a n * b n) := by
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [corner, show 2 ^ (n + 1) - 1 = 2 ^ n + (2 ^ n - 1) by rw [pow_succ]; omega, eqv_low a hp,
    eqv_high b (by omega), corner]
  ring

theorem spec_shiftedPairs (a b : List (Lc R)) : Spec X σ (shiftedPairs X.O a b) fun c =>
    a.length = b.length ∧ 0 < a.length ∧ ev σ c = shiftSum a.length (evs σ a) (evs σ b) := by
  refine (spec_need _).bind fun _ => (spec_mul _ _).bind fun ab =>
    (spec_eachFold _ (fun done (s : Lc R × Lc R) =>
      ev σ s.1 = shiftSum (done.length + 1) (evs σ a) (evs σ b) ∧
      ev σ s.2 = corner (done.length + 1) (evs σ a) (evs σ b)) _ _ fun done j rest s hl => ?_).bind
    fun o => .pure fun _ ho hab hn => ?_
  · have hj : j = done.length := by
      have := congrArg (·[done.length]?) hl
      simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at this
      obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 this
      rw [← e, List.getElem_range]
    refine (spec_mul _ _).bind fun p => (spec_mul _ _).bind fun x => (spec_mul _ _).bind fun y =>
      (spec_mul _ _).bind fun w => .pure fun h1 hw hy hx hp hI => ?_
    rw [List.length_append, List.length_singleton, ← hj, shiftSum_succ X.two (j + 1),
      corner_succ (j + 1)]
    rw [← hj] at hI
    simp only [ev_add, ev_eq1 h1, ev_nth] at *
    rw [hx, hy, hw, hp, hI.1, hI.2]
    exact ⟨rfl, rfl⟩
  · have hn : a.length = b.length ∧ 0 < a.length := by
      simpa [List.length_pos_iff] using hn
    refine ⟨hn.1, hn.2, ?_⟩
    have := ho (by
      rw [List.length_nil, shiftSum_succ X.two 0, corner_succ 0]
      simp only [ev_add, hab, ev_nth]
      simp [shiftSum, corner, eqv])
    rw [this.1, List.length_range, Nat.sub_add_cancel hn.2]

theorem sum_blocks (f : ℕ → R) (k n : ℕ) :
    ∑ t ∈ range (k * n), f t = ∑ u ∈ range n, ∑ j ∈ range k, f (k * u + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem sum_getD (l : List ℕ) (f : ℕ → R) :
    ∑ i ∈ range l.length, f (l.getD i 0) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]; simp

theorem sum_range_filter (n : ℕ) (p : ℕ → Bool) (f : ℕ → R) :
    (((List.range n).filter p).map f).sum = ∑ t ∈ range n, if p t then f t else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih, sum_range_succ]
    cases h : p n <;> simp [h]

theorem dot_filter (n : ℕ) (p : ℕ → Bool) (f g : ℕ → Lc R) :
    ∑ i ∈ range (((List.range n).filter p).map f).length,
      evs σ (((List.range n).filter p).map f) i * evs σ (((List.range n).filter p).map g) i =
      ∑ t ∈ range n, if p t then ev σ (f t) * ev σ (g t) else 0 := by
  rw [← sum_range_filter, ← sum_getD, List.length_map]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  simp only [evs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem this,
    Option.map_some, Option.getD_some]

theorem shift_split (two : (2 : R) = 0) (f : ℕ → R) :
    ∑ t ∈ range 255, f (t + 1) +
      ∑ t ∈ range 256, (if (1 ≤ t && (240 ≤ t || t % 24 == 0)) = true then f t else 0) =
      ∑ u ∈ range 10, ∑ j ∈ Ico 1 24, f (24 * u + j) := by
  have e : ∑ t ∈ range 255, f (t + 1) = ∑ t ∈ range (255 + 1), if 1 ≤ t then f t else 0 := by
    rw [sum_range_succ' _ 255, if_neg (by norm_num), add_zero]
    exact sum_congr rfl fun t _ => (if_pos (by omega)).symm
  have k : ∀ t, (if 1 ≤ t then f t else 0) +
      (if (1 ≤ t && (240 ≤ t || t % 24 == 0)) = true then f t else 0) =
      if t < 240 ∧ t % 24 ≠ 0 then f t else 0 := fun t => by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    split_ifs <;> first | omega | exact add_zero _ | simp | linear_combination f t * two
  rw [e, ← sum_add_distrib, sum_congr rfl fun t _ => k t,
    show 255 + 1 = 24 * 10 + 16 from rfl, sum_range_add, sum_blocks,
    sum_eq_zero (s := range 16) fun t _ => if_neg (by omega), add_zero]
  refine sum_congr rfl fun u hu => ?_
  have := mem_range.1 hu
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by norm_num), if_neg (by omega), zero_add]
  exact sum_congr rfl fun j hj => if_pos (by have := mem_Ico.1 hj; omega)

theorem same_split (two : (2 : R) = 0) (f : ℕ → R) :
    ∑ t ∈ range 256, f t + ∑ t ∈ range 256, (if decide (240 ≤ t) = true then f t else 0) =
      ∑ u ∈ range 10, ∑ j ∈ range 24, f (24 * u + j) := by
  have k : ∀ t, f t + (if decide (240 ≤ t) = true then f t else 0) =
      if t < 240 then f t else 0 := fun t => by
    simp only [decide_eq_true_eq]
    split_ifs <;> first | omega | exact add_zero _ | linear_combination f t * two
  rw [← sum_add_distrib, sum_congr rfl fun t _ => k t,
    show 256 = 24 * 10 + 16 from rfl, sum_range_add, sum_blocks,
    sum_eq_zero (s := range 16) fun t _ => if_neg (by omega), add_zero]
  exact sum_congr rfl fun u hu => sum_congr rfl fun j hj => if_pos (by
    have := mem_range.1 hu; have := mem_range.1 hj; omega)

theorem spec_shifts (r tk pj et : List (Lc R)) : Spec X σ (shifts X.O r tk pj et) fun c =>
    ∀ q p : ℕ → R, Tab σ r 8 q → Tab σ tk 256 (eqv 8 q) → Tab σ pj 8 p → Tab σ et 256 (eqv 8 p) →
      ev σ c = ∑ u ∈ range 10, ∑ j ∈ Ico 1 24, eqv 8 q (24 * u + j) * eqv 8 p (24 * u + j - 1) := by
  refine (spec_shiftedPairs _ _).bind fun _ => (spec_dot _ _).bind fun _ =>
    .pure fun _ ho hf q p hr ht hp he => ?_
  rw [ev_add, hf.2.2, ho.2, noShift, dot_filter, hr.1,
    ← shift_split X.two fun t => eqv 8 q t * eqv 8 p (t - 1)]
  congr 1
  · exact sum_congr rfl fun t _ => by rw [eqv_congr hr.2, eqv_congr hp.2, Nat.add_sub_cancel]
  · refine sum_congr rfl fun t h => ?_
    have := mem_range.1 h
    rw [ev_nth, ev_nth, ht.2 t this, he.2 (t - 1) (by omega)]

theorem sum_eq_eq (two : (2 : R) = 0) (a b : ℕ → R) (n : ℕ) :
    ∑ t ∈ range (2 ^ n), eqv n a t * eqv n b t = ∏ k ∈ range n, (a k + b k + 1) := by
  induction n with
  | zero => simp [eqv]
  | succ n ih =>
    rw [pow_succ, mul_two, sum_range_add, prod_range_succ, ← ih, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have := mem_range.1 ht
    rw [eqv_low a this, eqv_low b this, eqv_high a this, eqv_high b this]
    linear_combination eqv n a t * eqv n b t * (a n * b n) * two

theorem prod_eq1_range (h1 : σ (stmt 0) = 1) (a b : List (Lc R)) (h : a.length = b.length) :
    ((List.zipWith (eq1 X.O) a b).map (ev σ)).prod =
      ∏ k ∈ range a.length, (evs σ a k + evs σ b k + 1) := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      rw [List.zipWith_cons_cons, List.map_cons, List.prod_cons, ih b (by simpa using h),
        List.length_cons, prod_range_succ', ev_eq1 h1, mul_comm]
      rfl

theorem comb_eq (xs : List (Lc R)) (ks : List ℕ) : comb X σ xs ks =
    ∑ i ∈ range ks.length, evs σ xs i * algebraMap K R (X.wd (ks.getD i 0)) := by
  unfold comb
  induction ks generalizing xs with
  | nil => simp
  | cons k ks ih =>
    cases xs with
    | nil => simp [evs]
    | cons x xs =>
      rw [List.zipWith_cons_cons, List.sum_cons, ih, List.length_cons, sum_range_succ', add_comm]
      rfl

theorem rc_eq : ∀ j < 24, rc.getD j 0 = (Circuit.Rounds.Zerocheck.RC.getD j 0).toNat := by decide

theorem Tab.take {t : List (Lc R)} {n k : ℕ} {f : ℕ → R} (h : Tab σ t n f) (hk : k ≤ n) :
    Tab σ (t.take k) k f :=
  ⟨by rw [List.length_take, h.1]; omega, fun i hi => by rw [evs_take hi, h.2 i (by omega)]⟩

theorem spec_closed (L : Laws X lb) (F : FitsR X C B) (rw : Rows R)
    (tk : List (Lc R) × List (Lc R)) (ps pj : List (Lc R)) :
    Spec X σ (closed X.O C rw tk ps pj) fun r => ∀ (D : Drawn R) (p : ℕ → R), Agree σ B rw D →
      Slots σ tk D → Tab σ pj 13 p → Tab σ ps 6 (drop 13 p) →
      ev σ r.1 = B.rr D p ∧ ev σ r.2 = B.kr D := by
  refine (spec_eqWires _).bind fun et => (spec_eqWires _).bind fun el =>
    (spec_corr _ _).bind fun r => (spec_pulled _ _).bind fun u => (spec_bySide L F _ _).bind fun rv =>
    (spec_shifts _ _ _ _).bind fun sh0 => (spec_shifts _ _ _ _).bind fun sh1 =>
    (spec_prodLoop _).bind fun full => (spec_dot _ _).bind fun off => (spec_prod _).bind fun out =>
    (spec_mul _ _).bind fun s0 => (spec_mul _ _).bind fun s0' => (spec_mul _ _).bind fun s1 =>
    (spec_each_tab 24 _ (fun j => ∑ u ∈ range 10, evs σ tk.1 (24 * u + j)) fun j _ =>
      (spec_fix _).mono fun _ _ h => h.trans (ev_sum_range 10 _)).bind fun a =>
    (spec_dot _ _).bind fun v => (spec_mul _ _).bind fun crr =>
    .pure fun h1 hcrr hv ha hs1 hs0' hs0 hout hoff hfull hsh1 hsh0 hrv hu hr hel het D p A S hj hs => ?_
  have j8 : Tab σ (pj.take 8) 8 p := Tab.take hj (by norm_num)
  have l5 : (pj.drop 8).length = 5 := by rw [List.length_drop, hj.1]
  rw [j8.1] at het
  rw [l5] at hel
  have het : Tab σ et 256 (eqv 8 p) := het.congr fun i _ => eqv_congr j8.2 i
  have hel : Tab σ (el.take 25) 25 (eqv 5 (drop 8 p)) := Tab.take
    (hel.congr fun i _ => eqv_congr (fun b hb => by rw [evs_drop, hj.2 _ (by omega)]; rfl) i)
    (by norm_num)
  have hr := hr D (drop 13 p) A.lag hs.2
  have hrv := hrv D _ _ A (hu D _ _ hr hel)
  have hsh0 := hsh0 _ _ A.rt S.1 j8 het
  have hsh1 := hsh1 _ _ A.zt S.2 j8 het
  have al4 : ev σ (nth rw.al 4) = D.al 4 := A.al.2 4 (by norm_num)
  constructor
  · have sm : ev σ full + ev σ off =
        ∑ u ∈ range 10, ∑ j ∈ range 24, eqv 8 D.rt (24 * u + j) * eqv 8 p (24 * u + j) := by
      rw [hfull, prod_eq1_range h1 _ _ (A.rt.1.trans j8.1.symm), hoff.2, noRound, dot_filter, A.rt.1,
        ← sum_eq_eq X.two, ← same_split X.two fun t => eqv 8 D.rt t * eqv 8 p t,
        show 2 ^ 8 = 256 by norm_num]
      refine congrArg₂ (· + ·) ?_ ?_
      · exact sum_congr rfl fun t _ => by rw [eqv_congr A.rt.2, eqv_congr j8.2]
      · refine sum_congr rfl fun t h => ?_
        have := mem_range.1 h
        rw [ev_nth, ev_nth, S.1.2 t this, het.2 t this]
    have ro : ev σ (scaled X.O (el.take 25) 25 (wo X.O C)) =
        ∑ l ∈ range 25, eqv 5 (drop 8 p) l * B.wo l := by
      rw [ev_scaled]
      exact sum_congr rfl fun l hl => by rw [hel.2 l (mem_range.1 hl), wo_eq L.wdXor F]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hout
    rw [ev_add, sm, ro, ev_nth, hr.zero, ← mul_assoc] at hout
    show ev σ (add X.O s0' s1) = _
    rw [ev_add, hs0', hs1, ev_add, hs0, hout, al4, hrv.1, hrv.2, hsh0, hsh1]
    rfl
  · show ev σ crr = _
    rw [hcrr, ev_scale, hv.2, ha.1, al4, wo_eq L.wdXor F, Bool8.kr, mul_assoc, mul_comm (B.wo 0),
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

end Aggregate.Iop.Fidelity.BoolHalf

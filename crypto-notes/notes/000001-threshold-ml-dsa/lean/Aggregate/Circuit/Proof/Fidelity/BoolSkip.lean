import Aggregate.Circuit.Proof.Fidelity.BoolFits
import Aggregate.Circuit.Proof.Fidelity.GadgetTab

open Finset Polynomial

namespace Aggregate.Iop.Fidelity.BoolHalf

open Aggregate.Iop.Inner

variable {K R : Type} [Field K] [Field R] [Algebra K R] {C : Cn R} {B : Bool8 K R}

theorem whatV_add (two : (2 : R) = 0) (a b : R) (k : ℕ) :
    whatV C (a + b) k = whatV C a k + whatV C b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [whatV, ih]
    linear_combination (whatV C a k * whatV C b k * C.step k) * two

theorem whatV_zero (k : ℕ) : whatV C 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [whatV, ih]

theorem f8_xor (two : (2 : R) = 0) (a b : ℕ) : B.f8 (a ^^^ b) = B.f8 a + B.f8 b := by
  simp only [Bool8.f8, ← sum_add_distrib, Nat.testBit_xor]
  refine sum_congr rfl fun i _ => ?_
  cases a.testBit i <;> cases b.testBit i <;> simp
  linear_combination (-algebraMap K R B.A ^ i) * two

theorem f8_split (k m : ℕ) {y : ℕ} (h : y < 2 ^ k) :
    B.f8 (2 ^ k * m + y) = B.f8 (2 ^ k * m) + B.f8 y := by
  have e := fun j => Nat.testBit_two_pow_mul_add m (Nat.two_pow_pos k) j
  simp only [add_zero] at e
  simp only [Bool8.f8, ← sum_add_distrib, Nat.testBit_two_pow_mul_add m h, e]
  refine sum_congr rfl fun i _ => ?_
  by_cases c : i < k
  · simp [c]
  · have : y.testBit i = false :=
      Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [c, this]

structure Dom (C : Cn R) (B : Bool8 K R) : Prop where
  two : (2 : R) = 0
  step : ∀ k < 6, whatV C (B.f8 (2 ^ (k + 1))) (k + 1) = 1

variable (H : Dom C B)
include H

theorem what_split (j k m : ℕ) {y : ℕ} (h : y < 2 ^ k) :
    whatV C (B.f8 (2 ^ k * m + y)) j = whatV C (B.f8 (2 ^ k * m)) j + whatV C (B.f8 y) j := by
  rw [f8_split k m h, whatV_add H.two]

theorem what_vals : ∀ k ≤ 6, (∀ x < 2 ^ k, whatV C (B.f8 x) k = 0) ∧
    ∀ x < 2 ^ k, whatV C (B.f8 (2 ^ k + x)) k = 1 := by
  have up : ∀ k, whatV C (B.f8 (2 ^ k)) k = 1 → (∀ x < 2 ^ k, whatV C (B.f8 x) k = 0) →
      ∀ x < 2 ^ k, whatV C (B.f8 (2 ^ k + x)) k = 1 := fun k h1 h0 x hx => by
    have := what_split H k k 1 hx
    rw [mul_one] at this
    rw [this, h1, h0 x hx, add_zero]
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : ∀ x < 2 ^ 0, whatV C (B.f8 x) 0 = 0 := fun x hx => by
      obtain rfl : x = 0 := by omega
      simp [whatV, Bool8.f8]
    exact ⟨h0, up 0 (by simp [whatV, Bool8.f8, sum_range_succ, Nat.testBit, Nat.shiftRight_eq_div_pow]) h0⟩
  | succ k ih =>
    intro hk
    obtain ⟨a, b⟩ := ih (by omega)
    have h0 : ∀ x < 2 ^ (k + 1), whatV C (B.f8 x) (k + 1) = 0 := fun x hx => by
      by_cases c : x < 2 ^ k
      · simp [whatV, a x c]
      · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
        rw [whatV, b y (by rw [pow_succ] at hx; omega)]
        linear_combination C.step k * H.two
    exact ⟨h0, up _ (H.step k (by omega)) h0⟩

theorem what_top {x : ℕ} (h0 : x ≠ 0) {n : ℕ} (hn : n ≤ 7) (hx : x < 2 ^ n) :
    ∃ k < n, whatV C (B.f8 x) k = 1 := by
  have l1 := Nat.pow_log_le_self 2 h0
  have l2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) x
  have l3 : Nat.log 2 x < n := Nat.log_lt_of_lt_pow h0 hx
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le l1
  refine ⟨_, l3, ?_⟩
  have := (what_vals H (Nat.log 2 x) (by omega)).2 y (by rw [Nat.succ_eq_add_one, pow_succ] at l2; omega)
  rwa [← hy] at this

theorem f8_inj {n : ℕ} (hn : n ≤ 128) : Set.InjOn B.f8 (range n : Finset ℕ) := by
  intro i hi j hj e
  by_contra c
  simp only [coe_range, Set.mem_Iio] at hi hj
  obtain ⟨k, _, hk⟩ := what_top H (x := i ^^^ j) (by simpa using c) le_rfl
    (Nat.xor_lt_two_pow (by omega) (by omega))
  have z : B.f8 (i ^^^ j) = 0 := by rw [f8_xor H.two, e]; linear_combination B.f8 j * H.two
  rw [z, whatV_zero] at hk
  exact zero_ne_one hk

omit H in
variable (C B) in
def fac (z : R) (k x : ℕ) : R := whatV C z k + (1 + whatV C (B.f8 x) k)

theorem delta (c : ℕ) {a b : ℕ} (ha : a < 64) (hb : b < 64) :
    ∏ k ∈ range 6, fac C B (B.f8 (2 ^ 6 * c + b)) k (2 ^ 6 * c + a) = if a = b then 1 else 0 := by
  have e : ∀ k, fac C B (B.f8 (2 ^ 6 * c + b)) k (2 ^ 6 * c + a) = 1 + whatV C (B.f8 (a ^^^ b)) k :=
    fun k => by
      rw [fac, what_split H k 6 c (y := a) ha, what_split H k 6 c (y := b) hb, f8_xor H.two, whatV_add H.two]
      linear_combination whatV C (B.f8 (2 ^ 6 * c)) k * H.two
  simp only [e]
  split_ifs with h
  · simp [h, Bool8.f8, whatV_zero]
  · obtain ⟨k, hk, h1⟩ := what_top H (x := a ^^^ b) (by simpa using h) (n := 6) (by norm_num)
      (Nat.xor_lt_two_pow ha hb)
    exact prod_eq_zero (mem_range.2 hk) (by rw [h1]; linear_combination H.two)

omit H

variable (C) in
noncomputable def whatP : ℕ → R[X]
  | 0 => Polynomial.X
  | k + 1 => (whatP k ^ 2 + whatP k) * Polynomial.C (C.step k)

theorem eval_whatP (z : R) (k : ℕ) : (whatP C k).eval z = whatV C z k := by
  induction k with
  | zero => simp [whatP, whatV]
  | succ k ih => simp [whatP, whatV, ih]

theorem deg_whatP (k : ℕ) : (whatP C k).natDegree ≤ 2 ^ k := by
  induction k with
  | zero => simp [whatP]
  | succ k ih =>
    refine (natDegree_mul_C_le _ _).trans (natDegree_add_le_of_degree_le ?_ ?_)
    · refine natDegree_pow_le.trans ?_; rw [pow_succ]; omega
    · rw [pow_succ]; omega

theorem prod_top (c : ℕ → R) (n : ℕ) :
    (∏ k ∈ range n, (whatP C k + Polynomial.C (c k))).natDegree ≤ 2 ^ n - 1 ∧
    (∏ k ∈ range n, (whatP C k + Polynomial.C (c k))).coeff (2 ^ n - 1) =
      ∏ k ∈ range n, (whatP C k).coeff (2 ^ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p := Nat.two_pow_pos n
    have d : (whatP C n + Polynomial.C (c n)).natDegree ≤ 2 ^ n := by
      rw [natDegree_add_C]; exact deg_whatP n
    have e : 2 ^ (n + 1) - 1 = 2 ^ n - 1 + 2 ^ n := by rw [pow_succ]; omega
    rw [prod_range_succ, prod_range_succ, e]
    refine ⟨natDegree_mul_le.trans (add_le_add ih.1 d), ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le ih.1 d, ih.2, coeff_add, coeff_C_of_ne_zero p.ne', add_zero]

variable (C B) in
noncomputable def lagP (x : ℕ) : R[X] :=
  ∏ k ∈ range 6, (whatP C k + Polynomial.C (1 + whatV C (B.f8 x) k))

theorem eval_lagP (z : R) (x : ℕ) : (lagP C B x).eval z = ∏ k ∈ range 6, fac C B z k x := by
  simp only [lagP, eval_prod, eval_add, eval_C, eval_whatP, fac]

include H

theorem lag_eq (z : R) {i : ℕ} (hi : i < 64) : B.lag z i = ∏ k ∈ range 6, fac C B z k i := by
  have inj := f8_inj H (n := 64) (by norm_num)
  have m := mem_range.2 hi
  rw [Bool8.lag, ← eval_lagP]
  congr 1
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (range 64) inj ?_ ?_ fun j hj => ?_
  · rw [Lagrange.degree_basis inj m, card_range]; norm_num
  · refine (degree_le_of_natDegree_le (prod_top _ 6).1).trans_lt ?_
    rw [card_range]; norm_num
  · have := delta H 0 hi (mem_range.1 hj)
    simp only [mul_zero, zero_add] at this
    rw [eval_lagP, this]
    split_ifs with c
    · subst c; exact Lagrange.eval_basis_self inj m
    · exact Lagrange.eval_basis_of_ne c hj

omit H in
variable (C B) in
noncomputable def sumP (v : ℕ → R) : R[X] := ∑ h ∈ range 64, Polynomial.C (v h) * lagP C B (64 + h)

omit H in
theorem eval_sumP (v : ℕ → R) (y : R) : (sumP C B v).eval y =
    ∑ h ∈ range 64, v h * ∏ k ∈ range 6, fac C B y k (64 + h) := by
  rw [sumP, eval_finsetSum]
  exact sum_congr rfl fun h _ => by rw [eval_mul, eval_C, eval_lagP]

theorem deg_sumP (v : ℕ → R) (hs : v 63 = ∑ i ∈ range 63, v i) : (sumP C B v).natDegree ≤ 62 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [sumP, finsetSum_coeff]
  by_cases c : N = 63
  · have t : ∀ x ∈ range 64, (Polynomial.C (v x) * lagP C B (64 + x)).coeff N =
        v x * ∏ k ∈ range 6, (whatP C k).coeff (2 ^ k) := fun x _ => by
      rw [coeff_C_mul, c]; exact congrArg _ (prod_top _ 6).2
    rw [sum_congr rfl t, ← sum_mul, sum_range_succ, hs, ← two_mul, H.two, zero_mul, zero_mul]
  · refine sum_eq_zero fun x _ => ?_
    have t : (lagP C B (64 + x)).natDegree ≤ 63 := (prod_top _ 6).1
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

theorem sumP_at (v : ℕ → R) {b : ℕ} (hb : b < 64) : (sumP C B v).eval (B.f8 (64 + b)) = v b := by
  have t : ∀ a ∈ range 64, v a * ∏ k ∈ range 6, fac C B (B.f8 (64 + b)) k (64 + a) =
      if a = b then v a else 0 := fun a ha => by
    have : ∏ k ∈ range 6, fac C B (B.f8 (64 + b)) k (64 + a) = _ := delta H 1 (mem_range.1 ha) hb
    rw [this]; split_ifs <;> simp
  rw [eval_sumP, sum_congr rfl t, sum_ite_eq', if_pos (mem_range.2 hb)]

theorem skip_eq (gs : Fin 63 → R) (v : ℕ → R) (hv : ∀ i : Fin 63, v i = gs i)
    (hs : v 63 = ∑ i ∈ range 63, v i) (z : R) :
    B.skip gs z = (∑ h ∈ range 64, v h * ∏ k ∈ range 6, fac C B z k (64 + h)) * whatV C z 6 := by
  have d : (sumP C B v * whatP C 6).natDegree ≤ 62 + 2 ^ 6 :=
    natDegree_mul_le.trans (add_le_add (deg_sumP H v hs) (deg_whatP 6))
  have key := Lagrange.eq_interpolate_of_eval_eq (s := range 127) (v := B.f8) (f := sumP C B v * whatP C 6)
    (fun i => if i < 64 then 0 else point gs (i - 64)) (f8_inj H (n := 127) (by norm_num))
    ((degree_le_of_natDegree_le d).trans_lt (by rw [card_range]; norm_num)) fun i hi => by
      rw [eval_mul, eval_whatP]
      split_ifs with c
      · rw [(what_vals H 6 le_rfl).1 i c, mul_zero]
      · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
        have hb : b < 63 := by have := mem_range.1 hi; omega
        have u : whatV C (B.f8 (64 + b)) 6 = 1 := (what_vals H 6 le_rfl).2 b (by omega)
        rw [sumP_at H v (by omega), u, mul_one, Nat.add_sub_cancel_left, point, dif_pos hb]
        exact hv ⟨b, hb⟩
  rw [Bool8.skip, ← key, eval_mul, eval_sumP, eval_whatP]

theorem fac_low (z : R) (j k m : ℕ) (hj : j ≤ 6) {y : ℕ} (h : y < 2 ^ k) (h' : y < 2 ^ j) :
    fac C B z j (2 ^ k * m + y) = fac C B z j (2 ^ k * m) := by
  rw [fac, fac, what_split H j k m h, (what_vals H j hj).1 y h', add_zero]

theorem fac_high (z : R) (k m : ℕ) (hk : k ≤ 6) {y : ℕ} (h : y < 2 ^ k) :
    fac C B z k (2 ^ (k + 1) * m + (2 ^ k + y)) = fac C B z k (2 ^ (k + 1) * m) + 1 := by
  rw [fac, fac, what_split H k (k + 1) m (by rw [pow_succ]; omega), (what_vals H k hk).2 y h]; ring

omit H

def part (v : ℕ → R) (φ : ℕ → ℕ → R) (k h : ℕ) : R :=
  ∑ i ∈ range (2 ^ k), v (2 ^ k * h + i) * ∏ j ∈ range k, φ j (2 ^ k * h + i)

theorem part_succ (v : ℕ → R) (φ : ℕ → ℕ → R) (k h : ℕ) {a b : R}
    (ha : ∀ i < 2 ^ k, φ k (2 ^ (k + 1) * h + i) = a)
    (hb : ∀ i < 2 ^ k, φ k (2 ^ (k + 1) * h + (2 ^ k + i)) = b) :
    part v φ (k + 1) h = a * part v φ k (2 * h) + b * part v φ k (2 * h + 1) := by
  have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
  have e1 : 2 ^ k * (2 * h) = 2 ^ (k + 1) * h := by ring
  have e2 : ∀ i, 2 ^ k * (2 * h + 1) + i = 2 ^ (k + 1) * h + (2 ^ k + i) := fun i => by ring
  simp only [part, e1, e2, mul_sum]
  rw [show range (2 ^ (k + 1)) = range (2 ^ k + 2 ^ k) by rw [e], sum_range_add]
  congr 1 <;> refine sum_congr rfl fun i hi => ?_
  · rw [prod_range_succ, ha i (mem_range.1 hi)]; ring
  · rw [prod_range_succ, hb i (mem_range.1 hi)]; ring

variable {X : Model K R} {σ : ℕ → K} {lb : R → ℕ → R}

theorem dom_of (L : Laws X lb) (F : FitsR X C B) : Dom C B :=
  ⟨X.two, fun k hk => by rw [← whatC_eq L.wdXor F]; exact F.step k hk⟩

theorem spec_whatFrom (n k : ℕ) (w : Lc R) : Spec X σ (whatFrom X.O C w (List.range' k n)) fun r =>
    ∀ z, ev σ w = whatV C z k → Tab σ r (n + 1) fun i => whatV C z (k + i) := by
  induction n generalizing k w with
  | zero => exact .pure fun _ z h => ⟨rfl, fun i hi => by
      obtain rfl : i = 0 := by omega
      exact h⟩
  | succ n ih =>
    refine (spec_sq w).bind fun s => (ih _ _).bind fun r => .pure fun _ hr hs z h => ?_
    have := hr z (by rw [ev_scale, ev_add, hs, h, whatV])
    refine ⟨by simp [this.1], fun i hi => ?_⟩
    rcases i with _ | i
    · exact h
    · exact (this.2 i (by omega)).trans (congrArg _ (by omega))

theorem spec_whatAt (z : Lc R) :
    Spec X σ (whatAt X.O C z) fun w => Tab σ w 7 (whatV C (ev σ z)) := by
  rw [whatAt, List.range_eq_range']
  exact (spec_whatFrom 6 0 z).mono fun _ _ h => (h _ rfl).congr fun i _ => congrArg _ (zero_add i)

theorem ev_side (L : Laws X lb) (F : FitsR X C B) (h1 : σ (stmt 0) = 1) {w : List (Lc R)} {z : R}
    (hw : Tab σ w 7 (whatV C z)) {k : ℕ} (hk : k < 7) (x : ℕ) :
    ev σ (side X.O C w k x) = fac C B z k x := by
  rw [side, ev_add, ev_cst h1, ck_one, whatC_eq L.wdXor F, fac, ← hw.2 k hk]; rfl

theorem range_split {n i : ℕ} {done rest : List ℕ} (e : List.range n = done ++ i :: rest) :
    i = done.length ∧ i < n := by
  have m : i ∈ List.range n := by simp [e]
  have l : done.length < n := by have := congrArg List.length e; simp at this; omega
  have := congrArg (·[done.length]?) e
  simp [l] at this
  exact ⟨this.symm, by simpa using m⟩

theorem spec_skipEval (L : Laws X lb) (F : FitsR X C B) (gs w : List (Lc R)) :
    Spec X σ (skipEval X.O C gs w) fun c => gs.length = 63 ∧ ∀ z, Tab σ w 7 (whatV C z) →
      ev σ c = B.skip (fun i : Fin 63 => evs σ gs i) z := by
  have H := dom_of L F
  refine (spec_dot _ _).bind fun s => (spec_need _).bind fun _ =>
    (spec_turns _ (fun d p => ∀ z, Tab σ w 7 (whatV C z) → Tab σ p (2 ^ (6 - d.length))
      (part (evs σ (gs ++ [s])) (fun k x => fac C B z k (64 + x)) d.length)) _
      (fun d k _ p e => ?_) _ [] _ rfl).bind fun v =>
    (spec_mul _ _).mono fun c h1 hc hv hl hs => ?_
  · obtain ⟨rfl, hk⟩ := range_split e
    refine (spec_each_tab _ _ (fun h => evs σ p (2 * h + 1) +
      ev σ (side X.O C w d.length (64 + h * 2 ^ (d.length + 1))) * (evs σ p (2 * h) + evs σ p (2 * h + 1)))
      fun h _ => (spec_mul _ _).bind fun t => .pure fun _ ht => by
        rw [ev_add, ht, ev_add]; rfl).mono fun t h1 ht hp z hw => ?_
    have hp := hp z hw
    have e6 : 2 ^ (6 - d.length) = 2 * 2 ^ (6 - (d.length + 1)) := by
      rw [← pow_succ']; congr 1; omega
    rw [hp.1, e6, Nat.mul_div_cancel_left _ two_pos] at ht
    simp only [List.length_append, List.length_singleton]
    refine ht.congr fun h hh => ?_
    have e64 : ∀ y, 64 + (2 ^ (d.length + 1) * h + y) =
        2 ^ (d.length + 1) * (2 ^ (5 - d.length) + h) + y := fun y => by
      rw [mul_add, ← pow_add, show d.length + 1 + (5 - d.length) = 6 by omega]; ring
    have e65 : 64 + h * 2 ^ (d.length + 1) = 2 ^ (d.length + 1) * (2 ^ (5 - d.length) + h) := by
      simpa [mul_comm] using e64 0
    rw [ev_side L F h1 hw (by omega), hp.2 _ (by omega), hp.2 _ (by omega), e65,
      part_succ _ _ _ _ (fun i hi => by
        rw [e64]; exact fac_low H z _ _ _ (by omega) (by rw [pow_succ]; omega) hi)
        (fun i hi => by rw [e64]; exact fac_high H z _ _ (by omega) hi)]
    ring
  · have hl : gs.length = 63 := by simpa using hl
    refine ⟨hl, fun z hw => ?_⟩
    have hv := (hv (fun z _ => ⟨by simp [hl], fun i _ => by simp [part]⟩) z hw).2 0 (by simp)
    rw [skip_eq H _ (evs σ (gs ++ [s])) (fun i => evs_append_left (by rw [hl]; exact i.2)) ?_ z, hc]
    · exact congrArg₂ _ (by simpa [part] using (show ev σ (nth v 0) = _ from hv)) (hw.2 6 (by norm_num))
    · have := evs_append_right (σ := σ) gs [s] 0
      rw [hl] at this
      rw [this]
      refine hs.2.trans ?_
      rw [hl]
      refine sum_congr rfl fun i hi => ?_
      have hi : i < gs.length := by rw [hl]; exact mem_range.1 hi
      rw [evs_append_left hi, evs_getElem (l := gs.map _) (by simpa using hi)]
      simp [ev_one h1]

theorem evs_pairs (lo q : List (Lc R)) (h : lo.length = q.length) :
    ((List.zipWith (fun l x => [l, add X.O l x]) lo q).flatten).length = 2 * q.length ∧ ∀ i,
    evs σ ((List.zipWith (fun l x => [l, add X.O l x]) lo q).flatten) i =
      if i % 2 = 0 then evs σ lo (i / 2) else evs σ lo (i / 2) + evs σ q (i / 2) := by
  induction lo generalizing q with
  | nil =>
    obtain rfl : q = [] := List.length_eq_zero_iff.1 h.symm
    simp [evs]
  | cons a lo ih =>
    rcases q with _ | ⟨b, q⟩
    · simp at h
    have := ih q (by simpa using h)
    refine ⟨by simp only [List.zipWith_cons_cons, List.flatten_cons, List.length_append, this.1]; simp; omega,
      fun i => ?_⟩
    rcases i with _ | _ | i
    · simp [evs]
    · simp [evs, ev_add]
    · have t := this.2 i
      rw [show (i + 1 + 1) % 2 = i % 2 by omega, show (i + 1 + 1) / 2 = i / 2 + 1 by omega]
      simpa [evs] using t

theorem lag_step (L : Laws X lb) (F : FitsR X C B) (w q : List (Lc R)) {k : ℕ} (hk : k < 5) :
    Spec X σ (do
      let lo ← each X.O (List.range q.length) fun h =>
        mul X.O (nth q h) (side X.O C w k (h * 2 ^ (k + 1)))
      pure ((List.zipWith (fun l x => [l, add X.O l x]) lo q).flatten)) fun t =>
      ∀ z, Tab σ w 7 (whatV C z) →
      (Tab σ q (2 ^ (5 - k)) fun h => ∏ j ∈ Ico (k + 1) 6, fac C B z j (2 ^ (k + 1) * h)) →
      Tab σ t (2 ^ (6 - k)) fun h => ∏ j ∈ Ico k 6, fac C B z j (2 ^ k * h) := by
  have H := dom_of L F
  refine (spec_each_tab _ _ (fun h => evs σ q h * ev σ (side X.O C w k (h * 2 ^ (k + 1))))
    fun h _ => spec_mul _ _).bind fun lo => .pure fun h1 hlo z hw hq => ?_
  have p := evs_pairs (X := X) (σ := σ) lo q hlo.1
  have e6 : 2 ^ (6 - k) = 2 * 2 ^ (5 - k) := by rw [← pow_succ']; congr 1; omega
  refine ⟨by rw [p.1, hq.1, e6], fun i hi => ?_⟩
  have hh : i / 2 < 2 ^ (5 - k) := by omega
  have pk := Nat.two_pow_pos k
  have e : 2 ^ k * i = 2 ^ (k + 1) * (i / 2) + 2 ^ k * (i % 2) := by
    conv_lhs => rw [← Nat.div_add_mod i 2]
    ring
  have lt : 2 ^ k * (i % 2) < 2 ^ (k + 1) := by
    rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ two_pos) pk
  have up : ∏ j ∈ Ico (k + 1) 6, fac C B z j (2 ^ k * i) =
      ∏ j ∈ Ico (k + 1) 6, fac C B z j (2 ^ (k + 1) * (i / 2)) := prod_congr rfl fun j hj => by
    have := mem_Ico.1 hj
    rw [e]
    exact fac_low H z _ _ _ (by omega) lt (lt.trans_le (Nat.pow_le_pow_right two_pos this.1))
  rw [p.2, hlo.2 _ (by rw [hq.1]; exact hh)]
  beta_reduce
  rw [hq.2 _ hh]
  beta_reduce
  rw [ev_side L F h1 hw (by omega),
    prod_eq_prod_Ico_succ_bot (show k < 6 by omega), up, mul_comm (i / 2)]
  split_ifs with c
  · rw [e, c, mul_zero, add_zero]; ring
  · have := fac_high H z k (i / 2) (by omega) pk
    rw [e, show i % 2 = 1 by omega, mul_one, ← add_zero (2 ^ k), this]; ring

theorem spec_lagrangeFrom (L : Laws X lb) (F : FitsR X C B) (w : List (Lc R)) :
    Spec X σ (lagrangeFrom X.O C w) fun t => ∀ z, Tab σ w 7 (whatV C z) → Tab σ t 64 (B.lag z) := by
  refine (lag_step L F w _ (k := 4) (by norm_num)).bind fun a =>
    (lag_step L F w a (k := 3) (by norm_num)).bind fun b =>
    (lag_step L F w b (k := 2) (by norm_num)).bind fun c =>
    (lag_step L F w c (k := 1) (by norm_num)).bind fun d =>
    (lag_step L F w d (k := 0) (by norm_num)).bind fun e =>
    .pure fun h1 he hd hc hb ha z hw => ?_
  refine (he z hw (hd z hw (hc z hw (hb z hw (ha z hw ⟨rfl, fun i hi => ?_⟩))))).congr fun i hi => ?_
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;>
      simpa [evs] using ev_side L F h1 hw (k := 5) (by norm_num) _
  · rw [lag_eq (dom_of L F) z hi, range_eq_Ico]; simp

theorem spec_lagFixed (L : Laws X lb) (F : FitsR X C B) (w : List (Lc R)) :
    Spec X σ (lagFixed X.O C w) fun t => ∀ z, Tab σ w 7 (whatV C z) → Tab σ t 64 (B.lag z) := by
  refine (spec_lagrangeFrom L F w).bind fun lag =>
    (spec_each_tab _ _ (fun h => evs σ lag (2 * h + 1)) fun h _ => spec_fix _).bind fun fx =>
    .pure fun _ hf hl z hw => ?_
  have hl := hl z hw
  refine ⟨by simp [hl.1], fun i hi => ?_⟩
  rw [evs_getElem (by simpa [hl.1] using hi), List.getElem_map, List.getElem_range]
  split_ifs with c
  · exact hl.2 i hi
  · refine (hf.2 _ (by rw [hl.1]; omega)).trans ?_
    beta_reduce
    rw [show 2 * (i / 2) + 1 = i by omega]; exact hl.2 i hi

theorem bit_step (v p : ℕ → R) (k h : ℕ) :
    part v (fun j y => if y.testBit j then p j else 1 + p j) (k + 1) h =
      (1 + p k) * part v (fun j y => if y.testBit j then p j else 1 + p j) k (2 * h) +
      p k * part v (fun j y => if y.testBit j then p j else 1 + p j) k (2 * h + 1) := by
  refine part_succ _ _ _ _ (fun i hi => ?_) fun i hi => ?_
  · simp [Nat.testBit_two_pow_mul_add h (show i < 2 ^ (k + 1) by rw [pow_succ]; omega),
      Nat.testBit_lt_two_pow hi]
  · simp [Nat.testBit_two_pow_mul_add h (show 2 ^ k + i < 2 ^ (k + 1) by rw [pow_succ]; omega),
      Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi]

theorem spec_zkAt (L : Laws X lb) (F : FitsR X C B) (zy : List (Lc R)) :
    Spec X σ (zkAt X.O C zy) fun c => zy.length = 5 →
      ev σ c = ∑ y ∈ range 32, eqv 5 (evs σ zy) y * B.zk y := by
  refine (spec_turns _ (fun d p => zy.length = 5 → Tab σ p (2 ^ (4 - d.length))
      (part B.zk (fun j y => if y.testBit j then evs σ zy j else 1 + evs σ zy j) (d.length + 1))) _
      (fun d r _ p e => ?_) _ [] _ rfl).bind fun t => .pure fun h1 ht hl => ?_
  · refine (spec_each_tab _ _ (fun h => evs σ p (2 * h) + ev σ r * (evs σ p (2 * h) + evs σ p (2 * h + 1)))
      fun h _ => spec_lerp _ _ _).mono fun t _ ht hp hl => ?_
    have hp := hp hl
    have hd : d.length < 4 := by have := congrArg List.length e; simp [hl] at this; omega
    have hr : ev σ r = evs σ zy (d.length + 1) := by
      have := congrArg (fun l => l.getD d.length []) e
      simp only [List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_tail] at this
      rw [evs, List.getD_eq_getElem?_getD, this]; simp
    have e6 : 2 ^ (4 - d.length) = 2 * 2 ^ (4 - (d.length + 1)) := by
      rw [← pow_succ']; congr 1; omega
    rw [hp.1, e6, Nat.mul_div_cancel_left _ two_pos] at ht
    simp only [List.length_append, List.length_singleton]
    refine ht.congr fun h hh => ?_
    rw [hp.2 _ (by omega), hp.2 _ (by omega), bit_step _ _ (d.length + 1), hr]; ring
  · have := (ht (fun _ => ⟨by simp, fun i hi => ?_⟩) hl).2 0 (by positivity)
    · refine this.trans ?_
      simp only [List.nil_append, List.length_tail, hl, part, eqv, mul_zero, zero_add]
      exact sum_congr rfl fun y _ => mul_comm _ _
    · rw [evs_getElem (by simpa using hi), List.getElem_map, List.getElem_range, ev_add, ev_cst h1,
        ev_scale, zk_eq L.wdXor F, zk_eq L.wdXor F, List.length_nil, bit_step]
      simp only [part, pow_zero, range_one, sum_singleton, range_zero, prod_empty, one_mul, add_zero,
        mul_one]
      rw [show ev σ (nth zy 0) = evs σ zy 0 from rfl]; ring

end Aggregate.Iop.Fidelity.BoolHalf
